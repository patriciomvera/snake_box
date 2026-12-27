import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s18951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1125974681821200392) (lf 57349) (lf 57349)) (node (lf 4228243487) (lf 1126034055449444390) (lf 4228243487) (lf 4228243487)) (lf 16175194289) (lf 7527055302971760164908)) (node (node (lf 936845490254913672) (lf 1098960780235292686) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 181425459019851) (lf 1098987168515063878) (lf 181425459019851) (lf 181425459019851)) (lf 69827243663455) (lf 738678858701897736)) (node (node (lf 12080971941) (lf 738672809508896790) (lf 12080971941) (lf 12080971941)) (lf 134705007206597) (lf 3277107) (lf 90164919828513)) (node (node (lf 32439284441139) (lf 7748515306650433257508) (lf 32439284441139) (lf 32439284441139)) (lf 8523603999) (lf 3359103) (lf 141304022384748))) (node (node (node (lf 4764852231) (lf 882795691481792524) (lf 4764852231) (lf 4764852231)) (node (lf 1515697) (lf 115454224449586) (lf 1515697) (lf 1515697)) (lf 1135043461982863572) (lf 9297996778346138517550)) (node (node (lf 47830836371475) (lf 115454224154638) (lf 47830836371475) (lf 47830836371475)) (node (lf 43435743043599) (lf 1099009158747635786) (lf 43435743043599) (lf 43435743043599)) (lf 2105585) (lf 10804936716)) (node (node (lf 828759099802157192) (lf 1107967979624480790) (lf 828759099802157192) (lf 828759099802157192)) (lf 135804653068439) (lf 3293511) (lf 17247862822)) (node (node (lf 65424767508519) (lf 1098968476817113124) (lf 65424767508519) (lf 65424767508519)) (lf 1810593) (lf 7526983229984559317008) (lf 74771756859400))) (node (node (node (lf 110512261243017) (lf 4966465548) (lf 110512261243017) (lf 110512261243017)) (node (lf 117111747322053) (lf 9002902928456405270596) (lf 117111747322053) (lf 117111747322053)) (lf 1144050111280234678) (lf 9371900852629469298742)) (node (node (lf 7969822190145161576584) (lf 1071964470836232206) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 14027448521) (lf 3178765) (lf 107756703195150)) (node (node (lf 11812577444) (lf 1098960780235718678) (lf 11812577444) (lf 11812577444)) (lf 16711885013) (lf 3539291) (lf 107762944933956)) (node (node (lf 3825639465) (lf 9224480012531250675748) (lf 3825639465) (lf 3825639465)) (lf 16644964552) (lf 9372026932528314974224) (lf 7748371176069194350600))) (node (node (node (lf 25840603766799) (lf 130849266286604) (lf 25840603766799) (lf 25840603766799)) (node (lf 1646665) (lf 1126007667170312260) (lf 1646665) (lf 1646665)) (lf 140204713140459) (lf 9372062994310682837068)) (node (node (lf 1319071) (lf 1108000964973576206) (lf 1319071) (lf 1319071)) (lf 119861130461395) (lf 3490079) (lf 88520753250326)) (node (node (lf 130854635831471) (lf 90167201546276) (lf 130854635831471) (lf 130854635831471)) (lf 8389369941) (lf 3252619) (lf 115459526115402)) (node (node (lf 16845889723) (lf 108858899480614) (lf 16845889723) (lf 16845889723)) (lf 69826572574767) (lf 7527055294175667142684) (lf 74774038855688)))) (node (node (node (node (lf 872488965) (lf 1107960283043561480) (lf 872488965) (lf 872488965)) (node (lf 12819292335) (lf 107759387836466) (lf 12819292335) (lf 12819292335)) (lf 16443662547) (lf 9371729710346070769708)) (node (node (lf 14295474329) (lf 891802890870751246) (lf 14295474329) (lf 14295474329)) (node (lf 42336231399437) (lf 9224444002425929318470) (lf 42336231399437) (lf 42336231399437)) (lf 140204578889967) (lf 891801246032773128)) (node (node (lf 1324087980348211239) (lf 9224110709665224228886) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1761367) (lf 3359035) (lf 90170758889508)) (node (node (lf 1378133375436873746) (lf 9076680879959936892964) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 17114587351) (lf 3539327) (lf 74769340923912))) (node (node (node (lf 1122313) (lf 90167201529868) (lf 1122313) (lf 1122313)) (node (lf 2105521) (lf 137447141359666) (lf 2105521) (lf 2105521)) (lf 1135043461982617780) (lf 9150512897748741242926)) (node (node (lf 118208171548823) (lf 135247849373710) (lf 118208171548823) (lf 118208171548823)) (node (lf 131405666967751) (lf 1071972167417954386) (lf 131405666967751) (lf 131405666967751)) (lf 3227907) (lf 108862456250380)) (node (node (lf 19998916652) (lf 7748515298953851863062) (lf 19998916652) (lf 19998916652)) (lf 9076798002144061571222) (lf 3244363) (lf 141300398063666)) (node (node (lf 65424633258023) (lf 8781596025174830497828) (lf 65424633258023) (lf 65424633258023)) (lf 2105553) (lf 7527046280379342618640) (lf 1107960283042791432))) (node (node (node (lf 109962438312073) (lf 945863679390810124) (lf 109962438312073) (lf 109962438312073)) (node (lf 14228750533) (lf 107759387885636) (lf 14228750533) (lf 14228750533)) (lf 13872528070710125068344) (lf 9372026953419035902006)) (node (node (lf 119859250970780) (lf 108856617779214) (lf 119859250970780) (lf 119859250970780)) (lf 16174948557) (lf 3244303) (lf 108862456250382)) (node (node (lf 1433647) (lf 1071939182069121046) (lf 1433647) (lf 1433647)) (lf 52232909905995) (lf 3211631) (lf 1107993268392067105)) (node (node (lf 12416639145) (lf 7248166950) (lf 12416639145) (lf 12416639145)) (lf 136355549610152) (lf 7895909108658213191704) (lf 9076536749378697986056))) (node (node (node (lf 9961448981879765196806) (lf 135247849947148) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 13490512069) (lf 9076897070334237114436) (lf 13490512069) (lf 13490512069)) (lf 9372081034555501134010) (lf 9371927890719907987540)) (node (node (lf 1351717) (lf 137447141638158) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 3227943) (lf 90162503909409)) (node (node (lf 3288670225) (lf 1125990074983694372) (lf 3288670225) (lf 3288670225)) (lf 16980353243) (lf 3408249) (lf 141303753916490)) (node (node (lf 8389107741) (lf 134148203823142) (lf 8389107741) (lf 8389107741)) (lf 1648379043718479918) (lf 9371864809538799108124) (lf 7748515291257270468616)))) (node (node (node (node (lf 4630618117) (lf 7247872012) (lf 4630618117) (lf 4630618117)) (node (lf 96718788214909369626001440) (lf 1126007667169984562) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2007157) (lf 9371864818334892130348)) (node (node (lf 14228357272) (lf 1071946878649925646) (lf 14228357272) (lf 14228357272)) (node (lf 120960239378628) (lf 115455969345610) (lf 120960239378628) (lf 120960239378628)) (lf 2105473) (lf 1157559253780561928)) (node (node (lf 1384489) (lf 1071939182068547606) (lf 1384489) (lf 1384489)) (lf 119311441748167) (lf 3375425) (lf 107756703236129)) (node (node (lf 12416622757) (lf 891802893421166628) (lf 12416622757) (lf 12416622757)) (lf 106390194915959185433296928) (lf 7895891089861657165840) (lf 1098953083653816328))) (node (node (node (lf 22541666230281) (lf 1125990074983677964) (lf 22541666230281) (lf 22541666230281)) (node (lf 5167980613) (lf 134148204101682) (lf 5167980613) (lf 5167980613)) (lf 66528440148023) (lf 9372080992216517935150)) (node (node (lf 117659959230615) (lf 4966465550) (lf 117659959230615) (lf 117659959230615)) (node (lf 130856783577295) (lf 9224471030620763357266) (lf 130856783577295) (lf 130856783577295)) (lf 3326211) (lf 17247862796)) (node (node (lf 4094009381) (lf 9076680872263355498518) (lf 4094009381) (lf 4094009381)) (lf 5973385289) (lf 3195219) (lf 115459526115378)) (node (node (lf 135802505322647) (lf 1071946878650515492) (lf 135802505322647) (lf 135802505322647)) (lf 1982698) (lf 7527055287578597376016) (lf 7231799291609604079624))) (node (node (node (lf 42332338626565) (lf 1107993268392067084) (lf 42332338626565) (lf 42332338626565)) (node (lf 1468216364308684806) (lf 1126007667170033732) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 69827377979483) (lf 9298077849736501100602)) (node (node (lf 10551960982613844549654) (lf 1098987168514752526) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 1728595) (lf 3408153) (lf 115459526115342)) (node (node (lf 3154436111) (lf 9076897045045469675542) (lf 3154436111) (lf 3154436111)) (lf 14832853203) (lf 3309935) (lf 141300532330566)) (node (node (lf 16711622825) (lf 891820483057057830) (lf 16711622825) (lf 16711622825)) (lf 7584194605) (lf 9372080980121890029592) (lf 891787497707978760))) (node (node (node (lf 9346855575561) (lf 1126034055449444364) (lf 9346855575561) (lf 9346855575561)) (node (lf 13490512009) (lf 108858899513414) (lf 13490512009) (lf 13490512009)) (lf 68727732084845) (lf 9372063014101892137072)) (node (node (lf 2751766533) (lf 1108019656671526926) (lf 2751766533) (lf 2751766533)) (lf 121510330785989) (lf 3424553) (lf 90170758414372)) (node (node (lf 11879702697) (lf 945846087204618276) (lf 11879702697) (lf 11879702697)) (lf 14832738461) (lf 3219847) (lf 1071972170840522834)) (node (node (lf 16980091061) (lf 130849266565158) (lf 16980091061) (lf 16980091061)) (lf 1144046262788374734) (lf 7600833264370896437278) (lf 9224254817156718952456)))) (node (node (node (node (lf 2617319431) (lf 882787994900283404) (lf 2617319431) (lf 2617319431)) (node (lf 2105535) (lf 1071965570347876402) (lf 2105535) (lf 2105535)) (lf 8389566517) (lf 9372080991117006307372)) (node (node (lf 17044108140563) (lf 3355754510) (lf 17044108140563) (lf 17044108140563)) (node (lf 1695823) (lf 130849266565194) (lf 1695823) (lf 1695823)) (lf 1056881) (lf 141297310679052)) (node (node (lf 10920724719606218129416) (lf 82468338548758) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 135804116164807) (lf 3506497) (lf 141300532297766)) (node (node (lf 1098981675520925860) (lf 9224263839749136498724) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1826977) (lf 7600761199080276983824) (lf 738665108095483912))) (node (node (node (lf 79791760605864921497911300) (lf 130849265991692) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 5704884293) (lf 1108016358136594482) (lf 5704884293) (lf 5704884293)) (lf 1684415537855774774) (lf 8043618185729653817398)) (node (node (lf 10330573028833030774806) (lf 891820483057057806) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 5436465225) (lf 1126034055449444460) (lf 5436465225) (lf 5436465225)) (lf 3514795) (lf 90170758299662)) (node (node (lf 7315365933) (lf 9002902903167637831702) (lf 7315365933) (lf 7315365933)) (lf 14564384981) (lf 3342675) (lf 134151224066098)) (node (node (lf 135252279746710) (lf 9003083054849314373668) (lf 135252279746710) (lf 135252279746710)) (lf 958533) (lf 7600959357463881646096) (lf 738665108229881864))) (node (node (node (lf 42334217674757) (lf 1098987168514752524) (lf 42334217674757) (lf 42334217674757)) (node (lf 117661570236615) (lf 9224317900536851087428) (lf 117661570236615) (lf 117661570236615)) (lf 1702429936701104186) (lf 9372026963314640552008)) (node (node (lf 1318945) (lf 135247849668622) (lf 1318945) (lf 1318945)) (lf 1522263958689046546) (lf 3440925) (lf 137447611514894)) (node (node (lf 12752126127) (lf 882795691481808932) (lf 12752126127) (lf 12752126127)) (lf 1126021967399051474) (lf 3457393) (lf 1098987168514752545)) (node (node (lf 4228341811) (lf 1071964470836232230) (lf 4228341811) (lf 4228341811)) (lf 7315497005) (lf 7895918118056491204636) (lf 1107960283042988040))) (node (node (node (lf 44531361898505) (lf 82468338319374) (lf 44531361898505) (lf 44531361898505)) (node (lf 7969930299079227113608) (lf 9002956972751445442630) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1153060609606779068) (lf 17247862817)) (node (node (lf 10773132750418941878276) (lf 7231862349700968775702) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 14295916741) (lf 3309867) (lf 891802890870751265)) (node (node (lf 16174686381) (lf 1107975676205875236) (lf 16174686381) (lf 16174686381)) (lf 6376054863) (lf 3342715) (lf 141303216980076)) (node (node (lf 4228341791) (lf 1099009158747635750) (lf 4228341791) (lf 4228341791)) (lf 1974385) (lf 9372026940224896368670) (lf 9224263824355973709832))))) (node (node (node (node (node (lf 155653) (lf 945830695786921992) (lf 155653) (lf 155653)) (node (lf 12819325111) (lf 891820483057057842) (lf 12819325111) (lf 12819325111)) (lf 1153054011731607728) (lf 7600842279266732589100)) (node (node (lf 3422740499) (lf 90162503909390) (lf 3422740499) (lf 3422740499)) (node (lf 1679437) (lf 1107994367904022598) (lf 1679437) (lf 1679437)) (lf 69827243663423) (lf 88519813251080)) (node (node (lf 12081004709) (lf 8781388851895389683734) (lf 12081004709) (lf 12081004709)) (lf 16443482325) (lf 3309875) (lf 90168611127332)) (node (node (lf 32439284424723) (lf 882795694166409252) (lf 32439284424723) (lf 32439284424723)) (lf 14967070935) (lf 3383707) (lf 74767730311176))) (node (node (node (lf 2617434119) (lf 891802890870751244) (lf 2617434119) (lf 2617434119)) (node (lf 1515681) (lf 7248363570) (lf 1515681) (lf 1515681)) (lf 1135043461982863540) (lf 7600959373956556062766)) (node (node (lf 47832447049751) (lf 7248068622) (lf 47832447049751) (lf 47832447049751)) (node (lf 52232104534031) (lf 1108016358136594506) (lf 52232104534031) (lf 52232104534031)) (lf 3162371) (lf 17247387660)) (node (node (lf 3959808045) (lf 1125982378402398230) (lf 3959808045) (lf 3959808045)) (lf 135804116066455) (lf 3342663) (lf 141303216980006)) (node (node (lf 34638307680295) (lf 1107975676206071844) (lf 34638307680295) (lf 34638307680295)) (lf 1777873) (lf 7895918111459421437968) (lf 945830694041534472))) (node (node (node (lf 92369178460297) (lf 134148203626508) (lf 92369178460297) (lf 92369178460297)) (node (lf 116561924391109) (lf 9076689904751377694788) (lf 116561924391109) (lf 116561924391109)) (lf 2039929) (lf 9371909859828724056118)) (node (node (lf 1302685) (lf 1098986069003108366) (lf 1302685) (lf 1302685)) (lf 16174948559) (lf 3244301) (lf 107762944606222)) (node (node (lf 12617908397) (lf 1107967979624677398) (lf 12617908397) (lf 12617908397)) (lf 16711884953) (lf 3318163) (lf 141300398391364)) (node (node (lf 8120639541) (lf 107756703334438) (lf 8120639541) (lf 8120639541)) (lf 16644964520) (lf 9372080975723843518480) (lf 738665112927502344))) (node (node (node (lf 43432789811215) (lf 134148203823116) (lf 43432789811215) (lf 43432789811215)) (node (lf 40136939708425) (lf 9003083072441500418116) (lf 40136939708425) (lf 40136939708425)) (lf 139105067163867) (lf 9372081008709192351820)) (node (node (lf 1319069) (lf 130849266565134) (lf 1319069) (lf 1319069)) (lf 133055269994707) (lf 3522847) (lf 1098966829831716886)) (node (node (lf 15973466287) (lf 1071946878649942052) (lf 15973466287) (lf 15973466287)) (lf 8389369885) (lf 3277175) (lf 141301337702474)) (node (node (lf 137451705696443) (lf 1071965570347876390) (lf 137451705696443) (lf 137451705696443)) (lf 62129856700463) (lf 7600842270470639566876) (lf 1098953083654127624)))) (node (node (node (node (lf 2483101701) (lf 90162369511436) (lf 2483101701) (lf 2483101701)) (node (lf 17114325175) (lf 1071964470836232242) (lf 17114325175) (lf 17114325175)) (lf 16846348531) (lf 9371765739143089799212)) (node (node (lf 14295670937) (lf 90164919828494) (lf 14295670937) (lf 14295670937)) (node (lf 51132458688525) (lf 9076897071433748742214) (lf 51132458688525) (lf 51132458688525)) (lf 140204578889919) (lf 945844441561317384)) (node (node (lf 1324083581899038726) (lf 882787994900414486) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 65426781003847) (lf 3391803) (lf 141298250907684)) (node (node (lf 1482805) (lf 9224254832549881741348) (lf 1482805) (lf 1482805)) (lf 17114587343) (lf 5756068777307456864272) (lf 74770146230280))) (node (node (node (lf 22541129293829) (lf 1071946878649925644) (lf 22541129293829) (lf 22541129293829)) (node (lf 2105505) (lf 115455969345586) (lf 2105505) (lf 2105505)) (lf 2023543) (lf 9298086850338686091310)) (node (node (lf 118209782161559) (lf 137447141064718) (lf 118209782161559) (lf 118209782161559)) (node (lf 131406606491847) (lf 1098993765584830546) (lf 131406606491847) (lf 131406606491847)) (lf 3260675) (lf 10805133324)) (node (node (lf 19998916654) (lf 882787997585014806) (lf 19998916654) (lf 19998916654)) (lf 9076798002144061472918) (lf 3260747) (lf 108862456250418)) (node (node (lf 65424633258007) (lf 9002956954059747770404) (lf 65424633258007) (lf 65424633258007)) (lf 1712289) (lf 7600833256674315042832) (lf 1125974681820708872))) (node (node (node (lf 900812294652559497) (lf 107759387836428) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1630279) (lf 1071964470836281412) (lf 1630279) (lf 1630279)) (lf 16712130805) (lf 9372062982216054931510)) (node (node (lf 1279072875734892573) (lf 945864778902454286) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 14027432081) (lf 3293455) (lf 141300532297742)) (node (node (lf 3288719399) (lf 1098960780235997206) (lf 3288719399) (lf 3288719399)) (lf 67626072694859) (lf 3244399) (lf 1157560357318737988)) (node (node (lf 12416639129) (lf 130849266090022) (lf 12416639129) (lf 12416639129)) (lf 16846282987) (lf 7527046284777389129752) (lf 9224110701968642834440))) (node (node (node (lf 9961593097067841052678) (lf 1099009158747635724) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 110514274869385) (lf 9224471022924181962820) (lf 110514274869385) (lf 110514274869385)) (lf 9298289549712696230074) (lf 9372026969911710318676)) (node (node (lf 24741763391493) (lf 1099009158747635726) (lf 24741763391493) (lf 24741763391493)) (lf 64327135158341) (lf 3260711) (lf 90170758316068)) (node (node (lf 7583703081) (lf 882795691481907236) (lf 7583703081) (lf 7583703081)) (lf 14832804045) (lf 3424633) (lf 141304022384714)) (node (node (lf 12685107381) (lf 115455969345574) (lf 12685107381) (lf 12685107381)) (lf 1648386740299874350) (lf 9372026939125384740892) (lf 8781532959386884407304)))) (node (node (node (node (lf 4630814725) (lf 134148203331596) (lf 4630814725) (lf 4630814725)) (node (lf 1564857) (lf 108856617779250) (lf 1564857) (lf 1564857)) (lf 68727597867093) (lf 8855364991469339918380)) (node (node (lf 14228553880) (lf 1098968476816801806) (lf 14228553880) (lf 14228553880)) (node (lf 120960239378628) (lf 1098993765584617546) (lf 120960239378628) (lf 120960239378628)) (lf 1056895) (lf 10804641804)) (node (node (lf 31338833174565) (lf 1098960780235423766) (lf 31338833174565) (lf 31338833174565)) (lf 135804250415303) (lf 3408193) (lf 107762944606246)) (node (node (lf 134702591025317) (lf 8781541981979301953572) (lf 134702591025317) (lf 134702591025317)) (lf 1827037) (lf 5829873768000938803216) (lf 1107960283042775048))) (node (node (node (lf 40134926082057) (lf 107756703236108) (lf 40134926082057) (lf 40134926082057)) (node (lf 42336097181701) (lf 135247849947186) (lf 42336097181701) (lf 42336097181701)) (lf 69826975031351) (lf 9371765743541136310324)) (node (node (lf 963870386419859607) (lf 7248166926) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1071978771065200838) (lf 1099009158747635820) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 3350935) (lf 141303216979980)) (node (node (lf 3020201997) (lf 9224254824853300346902) (lf 3020201997) (lf 3020201997)) (lf 8120901717) (lf 3227987) (lf 141301337702450)) (node (node (lf 104465954168982) (lf 1098968476817391652) (lf 104465954168982) (lf 104465954168982)) (lf 958573) (lf 7600842263873569800208) (lf 7305586267904576503816))) (node (node (node (lf 24740957921293) (lf 1126007667169984524) (lf 24740957921293) (lf 24740957921293)) (node (lf 1468220762355195910) (lf 945863681135755332) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 69827377979451) (lf 8043735281518988918842)) (node (node (lf 10551960982613844549646) (lf 115454224449550) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 50033618214931) (lf 3424537) (lf 10805411854)) (node (node (lf 7449468967) (lf 9224470997635414523926) (lf 7449468967) (lf 7449468967)) (lf 138003676356819) (lf 3342703) (lf 945864784204152902)) (node (node (lf 16711622809) (lf 107757106135078) (lf 16711622809) (lf 16711622809)) (lf 68727060930637) (lf 6346391615862070296604) (lf 74774038757384))) (node (node (node (lf 26939175854093) (lf 738672804676943886) (lf 26939175854093) (lf 26939175854093)) (node (lf 14027399365) (lf 1098987168514785350) (lf 14027399365) (lf 14027399365)) (lf 114852675792886373586534460) (lf 9372081028500401651824)) (node (node (lf 3557138469) (lf 1126034055449444366) (lf 3557138469) (lf 3557138469)) (lf 134705007206611) (lf 3195179) (lf 90168610930724)) (node (node (lf 16174686383) (lf 90167201644580) (lf 16174686383) (lf 16174686383)) (lf 6376087631) (lf 3244411) (lf 1098993768604794962)) (node (node (lf 12684992669) (lf 134148204101670) (lf 12684992669) (lf 12684992669)) (lf 1144046262788374702) (lf 7379481342685233922078) (lf 891787497976676360)))) (node (node (node (node (lf 4764803079) (lf 1107967979624251404) (lf 4764803079) (lf 4764803079)) (node (lf 1548465) (lf 1098987168514752562) (lf 1548465) (lf 1548465)) (lf 68727329169461) (lf 7600878309163263246382)) (node (node (lf 30238650343447) (lf 107756703236110) (lf 30238650343447) (lf 30238650343447)) (node (lf 44535523139599) (lf 134148204101706) (lf 44535523139599) (lf 44535523139599)) (lf 2105599) (lf 90170758299660)) (node (node (lf 11879653541) (lf 82470620250134) (lf 11879653541) (lf 11879653541)) (lf 118211661586583) (lf 3211591) (lf 17247584294)) (node (node (lf 1499191) (lf 945846087204814884) (lf 1499191) (lf 1499191)) (lf 1810649) (lf 7895909104260166680592) (lf 74769340940296))) (node (node (node (lf 92919001391241) (lf 134148203528204) (lf 92919001391241) (lf 92919001391241)) (node (lf 46734412128261) (lf 891820483325509700) (lf 46734412128261) (lf 46734412128261)) (lf 1144050661371822294) (lf 9297996782744185028662)) (node (node (lf 84628054252200188107210760) (lf 107757106135054) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7583965261) (lf 1126035154961088620) (lf 7583965261) (lf 7583965261)) (lf 3547567) (lf 10804838414)) (node (node (lf 7315234829) (lf 9076689879462610255894) (lf 7315234829) (lf 7315234829)) (lf 14564384969) (lf 3391829) (lf 141303753916466)) (node (node (lf 135252682399894) (lf 9076870031144286797860) (lf 135252682399894) (lf 135252682399894)) (lf 958501) (lf 7600977371862391160848) (lf 738665109035188232))) (node (node (node (lf 42334217805837) (lf 1107994367903711244) (lf 42334217805837) (lf 42334217805837)) (node (lf 13826064583) (lf 1071964470836559940) (lf 13826064583) (lf 13826064583)) (lf 1702428837122097210) (lf 9371900864724097204300)) (node (node (lf 270367) (lf 115455969345550) (lf 270367) (lf 270367)) (lf 1522266157712302098) (lf 3490077) (lf 88520752676886)) (node (node (lf 130854635831471) (lf 891802890870767652) (lf 130854635831471) (lf 130854635831471)) (lf 6241869909) (lf 3482023) (lf 1098987169387544646)) (node (node (lf 8254873651) (lf 1098986069003108390) (lf 8254873651) (lf 8254873651)) (lf 68726792233005) (lf 7379472334386467536924) (lf 882780298319118344))) (node (node (node (lf 114359947894920) (lf 945838390622994446) (lf 114359947894920) (lf 114359947894920)) (node (lf 50033081294923) (lf 9076743949046417866822) (lf 50033081294923) (lf 50033081294923)) (lf 1153060609204125884) (lf 88519812939784)) (node (node (lf 99517413531813) (lf 7305649325995941199894) (lf 99517413531813) (lf 99517413531813)) (lf 16443416787) (lf 3326251) (lf 891802896977936420)) (node (node (lf 11879653521) (lf 1125990074983792676) (lf 11879653521) (lf 11879653521)) (lf 6376054815) (lf 3391869) (lf 134151224066156)) (node (node (lf 8523341883) (lf 1108016358136594470) (lf 8523341883) (lf 8523341883)) (lf 13577380161132323012656) (lf 9371765736944066543656) (lf 945830694042025992))))) (node (node (node (node (node (lf 155655) (lf 8781596009781667708936) (lf 155655) (lf 155655)) (node (lf 12819325103) (lf 107757106135090) (lf 12819325103) (lf 12819325103)) (lf 16577896691) (lf 8855220876281263800364)) (node (node (lf 5570224147) (lf 90163309215758) (lf 5570224147) (lf 5570224147)) (node (lf 51132458688581) (lf 1126008766681940038) (lf 51132458688581) (lf 51132458688581)) (lf 115457138711704186634616894) (lf 882794046778015752)) (node (node (lf 30239724216359) (lf 9002749780780306956310) (lf 30239724216359) (lf 30239724216359)) (lf 16443416773) (lf 3326259) (lf 945846092506480676)) (node (node (lf 1378131176279400466) (lf 8781532974780047196196) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 14967070927) (lf 3441023) (lf 675614712372756488))) (node (node (node (lf 4764917767) (lf 90164919828492) (lf 4764917767) (lf 4764917767)) (node (lf 2105529) (lf 130849266286642) (lf 2105529) (lf 2105529)) (lf 1117027414004367540) (lf 8043708253324154880046)) (node (node (lf 84023517546404981246148614) (lf 130849265991694) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 61028197556239) (lf 1108019656671526986) (lf 61028197556239) (lf 61028197556239)) (lf 3195139) (lf 107762944606220)) (node (node (lf 163831125229612) (lf 7305793441184017317910) (lf 163831125229612) (lf 163831125229612)) (lf 9076798002144061571270) (lf 3162443) (lf 141303753916454)) (node (node (lf 65425170161715) (lf 1125990074983989284) (lf 65425170161715) (lf 65425170161715)) (lf 2105561) (lf 6420241635954756255760) (lf 74774038560776))) (node (node (node (lf 109961364504713) (lf 891820483057057804) (lf 109961364504713) (lf 109961364504713)) (node (lf 13691846853) (lf 9224263857341322543172) (lf 13691846853) (lf 13691846853)) (lf 113643749955258445950812216) (lf 9150566945342316298294)) (node (node (lf 1794205) (lf 1107993268392067086) (lf 1794205) (lf 1794205)) (lf 14027448465) (lf 3293453) (lf 107760797122574)) (node (node (lf 12617883812) (lf 1125982378402594838) (lf 12617883812) (lf 12617883812)) (lf 1794139) (lf 3408225) (lf 1098986069003108385)) (node (node (lf 8120639529) (lf 108856349179942) (lf 8120639529) (lf 8120639529)) (lf 16107765928) (lf 6346382606463792283672) (lf 8781388844198808289288))) (node (node (node (lf 43433863553039) (lf 115455969345548) (lf 43433863553039) (lf 43433863553039)) (node (lf 114912455614661) (lf 9076870048736472842308) (lf 114912455614661) (lf 114912455614661)) (lf 140204578791643) (lf 9372081009808703979598)) (node (node (lf 1319065) (lf 134148204101646) (lf 1319065) (lf 1319065)) (lf 133055538430163) (lf 3309861) (lf 1157559254720086038)) (node (node (lf 3288719405) (lf 1098968476816818212) (lf 3288719405) (lf 3288719405)) (lf 14832853205) (lf 3309943) (lf 17247862858)) (node (node (lf 4094124077) (lf 1098987168514752550) (lf 4094124077) (lf 4094124077)) (lf 69826438094895) (lf 7896026204447548293148) (lf 7305793433487435923464)))) (node (node (node (node (lf 4630585349) (lf 2550251532) (lf 4630585349) (lf 4630585349)) (node (lf 516153) (lf 1098986069003108402) (lf 516153) (lf 516153)) (lf 16577880275) (lf 7527172396562072010796)) (node (node (lf 14295670941) (lf 945846087204503566) (lf 14295670941) (lf 14295670941)) (node (lf 59928551710733) (lf 9224471024023693590598) (lf 59928551710733) (lf 59928551710733)) (lf 140204578824383) (lf 141296371859464)) (node (node (lf 1324087979945549830) (lf 891795194289373206) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 47834326425623) (lf 3506491) (lf 1098968479837356068)) (node (node (lf 64324987412517) (lf 891802891139465252) (lf 64324987412517) (lf 64324987412517)) (lf 778329) (lf 6346364587667236257808) (lf 882780298318807048))) (node (node (node (lf 40133315338245) (lf 1098968476816801804) (lf 40133315338245) (lf 40133315338245)) (node (lf 9445588753034933305504) (lf 1098993765584617522) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 69827109511255) (lf 9371873826633658515502)) (node (node (lf 100066162573463) (lf 107756703334414) (lf 100066162573463) (lf 100066162573463)) (node (lf 122059751022790) (lf 9003083080138081812562) (lf 122059751022790) (lf 122059751022790)) (lf 3293443) (lf 115459526115340)) (node (node (lf 1417261) (lf 8781532967083465801750) (lf 1417261) (lf 1417261)) (lf 5973401685) (lf 3293515) (lf 10805133362)) (node (node (lf 65425170161703) (lf 9076743930354720194596) (lf 65425170161703) (lf 65425170161703)) (lf 9445732885817342951584) (lf 7895981161854204739600) (lf 675614713446580232))) (node (node (node (lf 15944059559941) (lf 1071964470836232204) (lf 15944059559941) (lf 15944059559941)) (node (lf 47834058006599) (lf 1098986069003157572) (lf 47834058006599) (lf 47834058006599)) (lf 9445854497302812229816) (lf 9372080996614564446262)) (node (node (lf 1302559) (lf 108858899480590) (lf 1302559) (lf 1302559)) (lf 14027399313) (lf 3326223) (lf 10805133326)) (node (node (lf 3288719375) (lf 1107967979624955926) (lf 3288719375) (lf 3288719375)) (lf 12765696389844770185298) (lf 3260783) (lf 1157562556342026308)) (node (node (lf 12416622761) (lf 134148203626534) (lf 12416622761) (lf 12416622761)) (lf 8389533805) (lf 9371765728147973521432) (lf 74770146443272))) (node (node (node (lf 9961593105863934074886) (lf 1108016358136594444) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 14027399367) (lf 9224480030123436720196) (lf 14027399367) (lf 14027399367)) (lf 9372076526007534436538) (lf 9372026971011221946454)) (node (node (lf 3020234789) (lf 1108016358136594446) (lf 3020234789) (lf 3020234789)) (lf 12544308438262711230532) (lf 3309863) (lf 141298250334244)) (node (node (lf 7583703057) (lf 891802890870865956) (lf 7583703057) (lf 7583703057)) (lf 16980353237) (lf 3449251) (lf 115459526328402)) (node (node (lf 12685107373) (lf 1071972167417741350) (lf 12685107373) (lf 12685107373)) (lf 140203907735787) (lf 6420241643651337650206) (lf 9002893888271801679880)))) (node (node (node (node (lf 1006706695) (lf 137447140868108) (lf 1006706695) (lf 1006706695)) (node (lf 1564849) (lf 945864778902454322) (lf 1564849) (lf 1564849)) (lf 68727597867061) (lf 9371873825534146887724)) (node (node (lf 14228553884) (lf 1107975676205760526) (lf 14228553884) (lf 14228553884)) (node (lf 14765654221) (lf 1108000964973576266) (lf 14765654221) (lf 14765654221)) (lf 1056893) (lf 17247092748)) (node (node (lf 22542605918217) (lf 882787994900512790) (lf 22542605918217) (lf 22542605918217)) (lf 119311441649815) (lf 3440961) (lf 107760797122598)) (node (node (lf 12685058213) (lf 9002902910864219226148) (lf 12685058213) (lf 12685058213)) (lf 1827025) (lf 6420169578360718196752) (lf 1125974681820692488))) (node (node (node (lf 79790579942186610048679940) (lf 108856349081612) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 5704851525) (lf 137447141638194) (lf 5704851525) (lf 5704851525)) (lf 1684415537923154006) (lf 9371864822732938641460)) (node (node (lf 117659959279767) (lf 130849266089998) (lf 117659959279767) (lf 117659959279767)) (node (lf 130856783569094) (lf 1108016358136594540) (lf 130856783569094) (lf 130856783569094)) (lf 3416479) (lf 141303619682316)) (node (node (lf 7315234853) (lf 7748524306153106620438) (lf 7315234853) (lf 7315234853)) (lf 8120901705) (lf 3277139) (lf 10805411890)) (node (node (lf 135252682408119) (lf 1107975676206350372) (lf 135252682408119) (lf 135252682408119)) (lf 892997) (lf 7896026197850478526480) (lf 675614718144200712))) (node (node (node (lf 42333143965709) (lf 945864778902454284) (lf 42333143965709) (lf 42333143965709)) (node (lf 1468220762757849094) (lf 9002956971651933814852) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 68727731871803) (lf 8855355999663247949896)) (node (node (lf 86441664369572614550765582) (lf 7248363534) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1522266157846528083) (lf 3490073) (lf 141303216979982)) (node (node (lf 7449468943) (lf 9224480004834669281302) (lf 7449468943) (lf 7449468943)) (lf 14967070931) (lf 3375473) (lf 141300532609094)) (node (node (lf 1531963) (lf 945863679390810150) (lf 1531963) (lf 1531963)) (lf 68727060930605) (lf 7526983236581629083676) (lf 1071931485487153160))) (node (node (node (lf 44531361898509) (lf 82465922400270) (lf 44531361898509) (lf 44531361898509)) (node (lf 14564270277) (lf 1126008766681661510) (lf 14564270277) (lf 14564270277)) (lf 139105067245789) (lf 9372081032898448162936)) (node (node (lf 3020201989) (lf 738672804811276310) (lf 3020201989) (lf 3020201989)) (lf 14832804051) (lf 3244331) (lf 882795697723179044)) (node (node (lf 11879686313) (lf 1071946878650040356) (lf 11879686313) (lf 11879686313)) (lf 8523604059) (lf 3277179) (lf 1108000967859552338)) (node (node (lf 16980091053) (lf 135247849947174) (lf 16980091053) (lf 16980091053)) (lf 1144046262788145326) (lf 7600959365160463040542) (lf 891787500258377736)))) (node (node (node (node (lf 1543626759) (lf 90162503909388) (lf 1543626759) (lf 1543626759)) (node (lf 1548449) (lf 1107994367903711282) (lf 1548449) (lf 1548449)) (lf 7852433461) (lf 8855256906177794457646)) (node (node (lf 47830836387863) (lf 108856349081614) (lf 47830836387863) (lf 47830836387863)) (node (lf 52232104534087) (lf 135247849947210) (lf 52232104534087) (lf 52232104534087)) (lf 2105597) (lf 10804838412)) (node (node (lf 12416524453) (lf 1071939182068645910) (lf 12416524453) (lf 12416524453)) (lf 135804116164759) (lf 3227975) (lf 115459526115366)) (node (node (lf 31339772796967) (lf 90167201841188) (lf 31339772796967) (lf 31339772796967)) (lf 1810641) (lf 6346391609265000529936) (lf 882780298318823432))) (node (node (node (lf 110511187435657) (lf 107756703334412) (lf 110511187435657) (lf 110511187435657)) (node (lf 5167947781) (lf 7748524331441874059332) (lf 5167947781) (lf 5167947781)) (lf 1144050661371822262) (lf 9298077847537477845046)) (node (node (lf 10330573028833030774792) (lf 945863679390810126) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 7583965201) (lf 9224480056511715786868) (lf 7583965201) (lf 7583965201)) (lf 3178761) (lf 17247289358)) (node (node (lf 103365905588388) (lf 9224263832052555104278) (lf 103365905588388) (lf 103365905588388)) (lf 14564384921) (lf 3424597) (lf 107762944655428)) (node (node (lf 3825655861) (lf 9076897052742051069988) (lf 3825655861) (lf 3825655861)) (lf 565285) (lf 7896125277042280857616) (lf 7231862342004387381256))) (node (node (node (lf 9887797121270329483268) (lf 1126008766681628684) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 14362935495) (lf 1098986069003436100) (lf 14362935495) (lf 14362935495)) (lf 1702429936633724986) (lf 9298140910026889052236)) (node (node (lf 270365) (lf 1071972167417741326) (lf 270365) (lf 270365)) (lf 1522266157846519826) (lf 3359007) (lf 882794047717539862)) (node (node (lf 15973351599) (lf 90164919844900) (lf 15973351599) (lf 15973351599)) (lf 6241869901) (lf 3506545) (lf 1107994367903711265)) (node (node (lf 11585104751533025091634) (lf 1107993268392067110) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1957999) (lf 7600833263271384809500) (lf 891787497708077064))) (node (node (node (lf 114361021759633) (lf 82470620020750) (lf 114361021759633) (lf 114361021759633)) (node (lf 181424653697099) (lf 9224317901636362715206) (lf 181424653697099) (lf 181424653697099)) (lf 2089087) (lf 141296371073032)) (node (node (lf 98967590600869) (lf 738672807227195414) (lf 98967590600869) (lf 98967590600869)) (lf 134704738771141) (lf 3195187) (lf 891802894830452772)) (node (node (lf 16174686377) (lf 7305793448880598712356) (lf 16174686377) (lf 16174686377)) (lf 8523604047) (lf 3416479) (lf 141303619682412)) (node (node (lf 4228309039) (lf 1126030756914511910) (lf 4228309039) (lf 4228309039)) (lf 13577380161132188794928) (lf 9372026945722454507560) (lf 74774039052296))))) (node (node (node (node (node (lf 141838207991812) (lf 1098953083654602760) (lf 141838207991812) (lf 141838207991812)) (node (lf 17114325179) (lf 945863679390810162) (lf 17114325179) (lf 17114325179)) (lf 16846332147) (lf 9297942734051098345516)) (node (node (lf 5570453523) (lf 882795691481792526) (lf 5570453523) (lf 5570453523)) (node (lf 59928551710789) (lf 9003083073541012045894) (lf 59928551710789) (lf 59928551710789)) (lf 115457138711704186097745982) (lf 1157532865501102088)) (node (node (lf 10846928735012546469894) (lf 9076536757075279380502) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 9003002018649834406084) (lf 3424565) (lf 1157540563961659428)) (node (node (lf 1378133375302656018) (lf 9002893903664964468772) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 14967038159) (lf 3506559) (lf 738665108095467528))) (node (node (node (lf 4765048839) (lf 945846087204503564) (lf 4765048839) (lf 4765048839)) (node (lf 1450145) (lf 134148203823154) (lf 1450145) (lf 1450145)) (lf 1135041812513849524) (lf 8855364992568851546158)) (node (node (lf 100615985504407) (lf 134148203528206) (lf 100615985504407) (lf 100615985504407)) (node (lf 61028197523471) (lf 1126034055449444426) (lf 61028197523471) (lf 61028197523471)) (lf 3219847) (lf 141300398063628)) (node (node (lf 19998818348) (lf 882787995303313430) (lf 19998818348) (lf 19998818348)) (lf 8191327264458147414166) (lf 3195211) (lf 107762944606258)) (node (node (lf 30239992635415) (lf 945846088949710884) (lf 30239992635415) (lf 30239992635415)) (lf 1777825) (lf 7379472327789397770256) (lf 1098953083653832712))) (node (node (node (lf 109962438246537) (lf 107757106135052) (lf 109962438246537) (lf 109962438246537)) (node (lf 14228717765) (lf 945863679390859332) (lf 14228717765) (lf 14228717765)) (lf 13872528070710259286072) (lf 9298140897932261146678)) (node (node (lf 1794207) (lf 1126007667169984526) (lf 1794207) (lf 1794207)) (lf 14027432137) (lf 3211535) (lf 141300398063630)) (node (node (lf 103365905588388) (lf 9002956946363166375958) (lf 103365905588388) (lf 103365905588388)) (lf 51133398278219) (lf 3514795) (lf 1157559257807093828)) (node (node (lf 8120639513) (lf 115454224252966) (lf 8120639513) (lf 8120639513)) (lf 16644636840) (lf 7526974227183351070744) (lf 9002749773083725561864))) (node (node (node (lf 43433863667727) (lf 134148204101644) (lf 43433863667727) (lf 43433863667727)) (node (lf 119310502125765) (lf 9224444001326417690692) (lf 119310502125765) (lf 119310502125765)) (lf 9372081034555501134042) (lf 9298140914424935563348)) (node (node (lf 1319057) (lf 135247849947150) (lf 1319057) (lf 1319057)) (lf 133055538446547) (lf 3211559) (lf 1157560354231730198)) (node (node (lf 3288703017) (lf 1107975676205776932) (lf 3288703017) (lf 3288703017)) (lf 14832853197) (lf 3342711) (lf 141303216980042)) (node (node (lf 8389107765) (lf 7248363558) (lf 8389107765) (lf 8389107765)) (lf 1648386740367253550) (lf 7600977378459460927516) (lf 882780298721918984)))) (node (node (node (node (lf 2483134469) (lf 107756703039500) (lf 2483134469) (lf 2483134469)) (node (lf 516145) (lf 1107993268392067122) (lf 516145) (lf 516145)) (lf 16846315731) (lf 7600977387255553949740)) (node (node (lf 12080873624) (lf 90167201529870) (lf 12080873624) (lf 12080873624)) (node (lf 59928551661581) (lf 9224480031222948347974) (lf 59928551661581) (lf 59928551661581)) (lf 9445881521099197104318) (lf 1098966828892192776)) (node (node (lf 1324087980348203014) (lf 82470620151830) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 65426780905495) (lf 3350935) (lf 10804936742)) (node (node (lf 11363716799950966136868) (lf 7748524313849688014884) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1056863) (lf 7526956208386795044880) (lf 74771756843016))) (node (node (node (lf 40134925950981) (lf 1107975676205760524) (lf 40134925950981) (lf 40134925950981)) (node (lf 1613893) (lf 130849266565170) (lf 1613893) (lf 1613893)) (lf 69827109511223) (lf 9298239972726016966702)) (node (node (lf 117658348617879) (lf 108856349179918) (lf 117658348617879) (lf 117658348617879)) (node (lf 130855844044998) (lf 9076897078030818508882) (lf 130855844044998) (lf 130855844044998)) (lf 3318163) (lf 141301337702412)) (node (node (lf 7315267629) (lf 9002893895968383074326) (lf 7315267629) (lf 7315267629)) (lf 8120901719) (lf 3342667) (lf 17247584306)) (node (node (lf 65424633159703) (lf 9224317882944665042980) (lf 65424633159703) (lf 65424633159703)) (lf 1990891) (lf 7379481334988652527632) (lf 675614714251886600))) (node (node (node (lf 24740152582149) (lf 1098986069003108364) (lf 24740152582149) (lf 24740152582149)) (node (lf 1468220762757857351) (lf 1107993268392116292) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 2056315) (lf 8043699252721969889338)) (node (node (lf 10551960966121102950414) (lf 1071965570347876366) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 16174948497) (lf 3211543) (lf 17247584270)) (node (node (lf 4228243495) (lf 1125982378402873366) (lf 4228243495) (lf 4228243495)) (lf 138003542139091) (lf 3285391) (lf 108862456283206)) (node (node (lf 12416622745) (lf 135247849472038) (lf 12416622745) (lf 12416622745)) (lf 7584194637) (lf 9372026936926361485336) (lf 882780298319020040))) (node (node (node (lf 9961593105864873598982) (lf 1108019656671526924) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 14564270279) (lf 945864778902487110) (lf 14564270279) (lf 14564270279)) (lf 2072701) (lf 9372081014206750490710)) (node (node (lf 3557105701) (lf 1126030756914511886) (lf 3557105701) (lf 3557105701)) (lf 119311307530437) (lf 3326247) (lf 90163309215777)) (node (node (lf 11879702701) (lf 90164919943204) (lf 11879702701) (lf 11879702701)) (lf 16980353229) (lf 3187075) (lf 141301337915474)) (node (node (lf 12685058221) (lf 1098993765584617510) (lf 12685058221) (lf 12685058221)) (lf 140203773485263) (lf 7527046288075924013086) (lf 9076680864566774104072)))) (node (node (node (node (lf 1543577607) (lf 738672804676943884) (lf 1543577607) (lf 1543577607)) (node (lf 1564833) (lf 108858899480626) (lf 1564833) (lf 1564833)) (lf 8121131093) (lf 9372026947921477763116)) (node (node (lf 1237015) (lf 1125990074983677966) (lf 1237015) (lf 1237015)) (node (lf 120960239378628) (lf 1126015363751493706) (lf 120960239378628) (lf 120960239378628)) (lf 1056889) (lf 88520752545804)) (node (node (lf 31338833174537) (lf 891795194289471510) (lf 31338833174537) (lf 31338833174537)) (lf 122609976631495) (lf 3473729) (lf 141300398063654)) (node (node (lf 16443154597) (lf 9076689887159191650340) (lf 16443154597) (lf 16443154597)) (lf 2105567) (lf 7379400270195359711248) (lf 675614712372772872))) (node (node (node (lf 79791760533807327459983364) (lf 7248068620) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4899512325) (lf 1099009158747635762) (lf 4899512325) (lf 4899512325)) (lf 1684412239320891446) (lf 9372026952319524274228)) (node (node (lf 1253401) (lf 134148203626510) (lf 1253401) (lf 1253401)) (node (lf 5436465229) (lf 1108019656671527020) (lf 5436465229) (lf 5436465229)) (lf 3449251) (lf 88520752545806)) (node (node (lf 4094009357) (lf 891795196839772182) (lf 4094009357) (lf 4094009357)) (lf 8120901657) (lf 3293523) (lf 17247862834)) (node (node (lf 1107989974287310998) (lf 1125990074984267812) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 892965) (lf 9371765723749927010320) (lf 9076473698983914684424))) (node (node (node (lf 42334217707533) (lf 108858899480588) (lf 42334217707533) (lf 42334217707533)) (node (lf 118211393167559) (lf 9076743947946906239044) (lf 118211393167559) (lf 118211393167559)) (lf 69827243499579) (lf 9298077857433082495048)) (node (node (lf 14966579351) (lf 134148203823118) (lf 14966579351) (lf 14966579351)) (lf 12470404365078758055954) (lf 3391773) (lf 141303619682318)) (node (node (lf 61026049777679) (lf 90163309232164) (lf 61026049777679) (lf 61026049777679)) (lf 16846119123) (lf 3441009) (lf 1157555959406379078)) (node (node (lf 4094124083) (lf 107759387836454) (lf 4094124083) (lf 4094124083)) (lf 62129722466349) (lf 7600770212876601507868) (lf 1098953083654029320))) (node (node (node (lf 26939175854089) (lf 882787994900283406) (lf 26939175854089) (lf 26939175854089)) (node (lf 13490495625) (lf 945864780647383110) (lf 13490495625) (lf 13490495625)) (lf 139105067245757) (lf 10805583886)) (node (node (lf 3557072901) (lf 738672805616582678) (lf 3557072901) (lf 3557072901)) (lf 134704470319301) (lf 3260715) (lf 1157532867380150308)) (node (node (lf 11879686289) (lf 1098968476816916516) (lf 11879686289) (lf 11879686289)) (lf 6376087583) (lf 3309947) (lf 1157560358258262098)) (node (node (lf 4228341815) (lf 137447141638182) (lf 4228341815) (lf 4228341815)) (lf 1144045712696787118) (lf 7600977379558972555294) (lf 9002902895471056437256)))) (node (node (node (node (lf 2617368583) (lf 90163309215756) (lf 2617368583) (lf 2617368583)) (node (lf 2105533) (lf 1126008766681628722) (lf 2105533) (lf 2105533)) (lf 134706483601589) (lf 8855274920576303972398)) (node (node (lf 30238650327059) (lf 4966367246) (lf 30238650327059) (lf 30238650327059)) (node (lf 61028197556295) (lf 137447141638218) (lf 61028197556295) (lf 61028197556295)) (lf 2105593) (lf 17247289356)) (node (node (lf 11342749833) (lf 1098960780235522070) (lf 11342749833) (lf 11342749833)) (lf 135804653068487) (lf 3260743) (lf 141301337702438)) (node (node (lf 65424767508531) (lf 1071946878650236964) (lf 65424767508531) (lf 65424767508531)) (lf 2105565) (lf 7379409277394614468624) (lf 891787497707782152))) (node (node (node (lf 110512261177481) (lf 108856349179916) (lf 110512261177481) (lf 110512261177481)) (node (lf 5704818693) (lf 891820485607211076) (lf 5704818693) (lf 5704818693)) (lf 1117028513516011702) (lf 9371864823832450269238)) (node (node (lf 10268893321) (lf 107759387836430) (lf 10268893321) (lf 10268893321)) (lf 14027448525) (lf 3326217) (lf 10804936718)) (node (node (lf 103365905588388) (lf 82470620446742) (lf 103365905588388) (lf 103365905588388)) (lf 14564368585) (lf 3490139) (lf 1157540566109143108)) (node (node (lf 8120639543) (lf 9224471005331995918372) (lf 8120639543) (lf 8120639543)) (lf 16711753897) (lf 9371864802941729341456) (lf 738665110645800968))) (node (node (node (lf 9887797121271134789636) (lf 7248363532) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 14362984647) (lf 1107993268392394820) (lf 14362984647) (lf 14362984647)) (lf 140204713140467) (lf 9372026965513663807564)) (node (node (lf 270353) (lf 1098993765584617486) (lf 270353) (lf 270353)) (lf 120410953392339) (lf 3408159) (lf 88520752971798)) (node (node (lf 130854635831471) (lf 945846087204519972) (lf 130854635831471) (lf 130854635831471)) (lf 6241820749) (lf 3211639) (lf 1107994368642302022)) (node (node (lf 16845873339) (lf 1126007667169984550) (lf 16845873339) (lf 16845873339)) (lf 69826572574799) (lf 7895981168451274506268) (lf 945830694041829384))) (node (node (node (lf 936845490254913672) (lf 1071939182068416526) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 181425459003467) (lf 1071965570348187718) (lf 181425459003467) (lf 181425459003467)) (lf 69827243729007) (lf 88519812956168)) (node (node (lf 11544101029) (lf 7748371183765775745046) (lf 11544101029) (lf 11544101029)) (lf 16443449557) (lf 3227955) (lf 1157533966891794468)) (node (node (lf 16174686353) (lf 882795691884707876) (lf 16174686353) (lf 16174686353)) (lf 6375989279) (lf 3506557) (lf 141303753916524)) (node (node (lf 4228309023) (lf 1108019656671526950) (lf 4228309023) (lf 4228309023)) (lf 16175194321) (lf 9372080988917983051816) (lf 1098953083654324232))))))
set_option maxRecDepth 524288 in
private def p18951 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b4061808e8bd30e941cb83290c1617a2321c13f0c822d3c321849f093610f2321c2bb0c7e14ea320c49f0936089410c81b3036a1014319c323087504fe17d82bb0942127c24e849b0c66101421e84230786066c0c58197022204fc2e687210eaa1dbc39b8027021a021c31ac4eb15c20612319c56b09a60bec15d83a5072e089410c8325036a02ec05885e90c1614ea058c0bf0161184608f81008c17128424f849b0c2117ee319874289a7127c24e8225043218d42fd860b084610143a581b509a61c5a31fc13f0b99182e11282290bf61d0c10f8219032e0edc59b45cd8942127424d85cd0c1619ca2fdc2bb093e127431f8423032e18cc114821f028e17342fd463f880a0ed429d463585761ca439b828f0d4518ce1de870a8a771cdc3bf8225043214ea30cc74b050e1da2308c61107a619c430bc4310cd9184624f849d093619d4218866e8c170f5c30c45fb893a126c2508673075208ac114821f0102051c2e1861900ae0f5c35845cd8942126c2e645e98e762b9439245cd87a60f6c30b456b860a092215dc4a10936197c24e8663079a0aec38585cd049215aa2e6c2bb0e1615ac15d849f0936198424e86630b9a18d420a83050ef91736112821f166916fe13b82448ad70ef43a14557892215a422442bb893e126c330849d0cc6128432f85570c6a15ac2db80fb057618442f483d50efa0234209865a8b6f128424f83c28ad7126c2ab81970c690aee24d85570c6a127433184a10cbe0ea4115822901f6047c3088081057616fa2abc49f0936198424e8663044a08640c584150aae1df42118737080a1dfc29dc53b0e41155e24d849d0cc612841e6865e8a7706d4269c1a901750cae26b857d09a104fe114821f027d0aee1ea80530d6102ee05d82978942127c1e040bb89360aec31f80bb00520ea4115822901020a5c2db42bb8576134c3be83a9073e0cac24d849f093a0e941cb842908421014204877f0ede14ec3a182690eaa0c9418586428a770ef40cb870a89a7126c24f864b093a19341d4839f08261904195c24105210aee1d4839f0522126c24e864d0656127c3258491045e0904320841306660d842248569096a14ec176429789361284324849d0c9a0f4c114821f0d62015c0a1860a8177126c2508649093a19341d4839f01760f4c31f82bb16ba0a5a195c49b0942192424e864d07aa182c24f864b0452087c0e281c30bf604f431942bb8936127c3258641093a193420984a10c9202ec1ea860b0452087c15d869108522d5c0a342bb8936127432684a10c9202ec1e9863f07520e7c13b82968177126c24f864b0942192424e864d09221a3413b8b5f0576155c25b856b065602ec3208413088f0ccc22440bb8936127c325868d065609dc250864916be0aec2ab84b709e21d0c05d83370b9a01042fd83bd02310cae0e281c70bf601042e640bb8d1a09dc24d84a10c922d7c15d8557096e15ac2698679093e192c24e864d092211242238415065618cc05d8b588577126c250864909220ea41cf83fd05760a5c31f4b5f82d605b42fd803f0b6d0cae04b842b09360e941cb82710eaa0cac187864296bb126c2508649093a1934120863f07a609dc3464b5b82da0af41fe457b8afa15ea5acc08b0b992b8e2048ae296af03ec1e14467881e119a5aac77902a61c82575c08715d52c1616e856f800e14d42a784aa897b15bc25e4467893a126c1ab846689df13bc582825296a70c6c12f4b5186960b6a5a7c49f093a065c2114b4d89360e2c1d641fd83fa06f41084b4b872e0ab259dc39116760bb25a4c40707612d1e28d8252968b1a94353822c8c47102c21e45f584ba0ab22f9c5f500ca018c2f945f58bea01843114b39967208425a1c40508792d06205843a967f076c0c44b3d896e15aa59dc5450afa14ea59cc5110b061602267c571099d2cde37b86f504592cd61828198827b03ec09e4b3381ca03041d2822c9663102c1d84b2f939a0ecc4e44b2d94462cae1d98a26965326fc1d989b6964f153c27b4b2593420ecc4ce4b2387960ec2060c0e50181131e26385710a4d14ce2948532964301bc58fc5590a392c7656185268ab701bc27485598ac21322253c51b094e149c13e45098b06142228bc2110ab2156c28b4b1b85f20b922b9c5330ac215ca58cc26904b12b5e56b827e962f049c58acad909e52c4e0cb810295ff2bfc12845218a861482588c281161f2b5c0954b0d82a204aa259c4b309f52c2e27c84af800e12b625784ac959f2b3c1284b09896613ba583c4ef04aa2c162598522960715c426344e789ce043a05ac31b01692c0601384a1093e0f041e18261022209440858aff8a42150c2764afd95f2095257dc4a109360fc257cc51b0ae214c2294c5610a512bde0d4818895eb150c29b4af38a9e14d2578c26907812bbe013810c95db054c0934aeb85ba0624574c5370a86140a573c01f02ae043a273c4e7094e13f40c44ae5834e1b9a260c56f09812b8e24f849d05f61082570c54f0a012b7e13f8add800e14a456dc56109512b66561810a8c5f14b4140460789421274317860695af13e4296c5430a592b5614f8ad385022b4612a8acf9596149a317c4a1093a0f5c1ed862e8c0f181c1e98604959b13e40954acb8ae2146a27ac56109e92b2618d82e6958f043c562c4f3158715c42734ac1853e095255fc027021d) (ReplayFast.packedGroup 6 0x12ae255800680e7127424d807289b3075457544d780e201b226ac49f093610f421d84d383360c241b144cd8a1e1332268c55b021d132e2a184ca895312a4003442f8c36127c24d862d085e18a2264c54f0ac512ee2a78574865f12b419787568973128424e862707aa18aa25bc1510c1512d612a8acb09e512b615282a70ea10cbe1508766807f0cbc01f849d01760cbc229864689230d1416e44738a7e151c2c34457804e2bfc55f44138826147222ac5610a95111e56e8280888b043c218c007095a13b21b1c02706c5105623f84138ac2152c1f543fd826604a21fdc30d004a0f8a1f2c4fb08ba143c2bc43e384aa0f6e003851b0ae212921e4c571168d0e4623f83ea871b149c1f5837b8ae215221b1cb07021d0d8638f81a90e650cde390877f03521cda197c49d017618e4228863a807f115c22a803e8657127415d865108a2193a176c60507be180a159c69f02761c8214bc49b0c2a0ea41cf82950942183c309860307c208aa149c28d0276083a147c6b302761de2115c6b3051a1de2107cad7025100c61f283e3006108362d885bb00ce16820fec6570c1a0f5432a41e98be616e20f3c06f000e2b6c264417782ee01f20e3c3e904fa14b42a841bf8352076c08781b7958a04920c7c2bf055905a61638367075902f61c98395052902ae0f3849502ca0f6c0fe80ab01790586068834d0a82138a05ec49506c2106c239407f88120bec1724073881611a2020c4ef021900fe14b803f00e609a402086d707721b1a020c03f04d2127424d80bd075208a4115804100fe170c03880730d4e0ee435a40bd808200fc05e814784d20a5a05ec0730d220ee43434041807e09c414b403f893612741d48229045600fc03f85c3043205840ac8642807f127424d849f0cea0a5c0a38297093612740b585c301be00a401f854709aa127c33a81690bfe01042e88337017905a608885b6807f126c24e816b0b860a5c0b4803f006212442ae83fb07ba05820b5c22b075208a403e4169893a126c018822b075208a415e807d0b8500fe018849d093605ac0b685ff007e170a0b0c3a9072e08a410c82b302c2127424d8665006218c41f1849d09361994250863107ea019436a4147838a071c2ff80410ba104f613b824681ab0c6c05740cf84d60912065c40509a60ba421040c38a8e136a05cc405076102ae2bd8512814f102456440818976138a03bc51707f901d6134824680e70ea41cf8295018500ee135804480630e7c01880c307520a52018c03100ee1df2018c49b094200c42f5849d0ce6127c3388413082a18fa018c49d09361284339849f0ce20ea41158229044a087c10c803b012e01cc0408b330b82173c03a82bb00aa19f401885fd01861ad420a8637014e173435840a78452087c09e407587520e7c14a40738936128401480ab0cd601cc2e7849d0ce60d8c0f4849f0ce20cdc0534073893a126c250867303d20d8c06e849f0ce212441d4839f0452087c319808b0c6e032c26c84db096e12e4283857f00e611cc074814700e902ae24d849f094219c4199849d0ce6104c0f4836301ba12441d4839f0196136426d84b7097214f42bf82ed08e608bc14982bb01860a3c35a40a781ba071c05e832b019501e610f821903c501de1d4839f0452087c0a18075852a173415d4073882a070c0c7403b807612d426b849b0942127433981e906c600f606e80ca8077126c25080dd093e19c4268803b0b9e0cdc0e380b88077126c25080730c6e15a424f8671093a089410c803b0c66022c372866b066600f40df80bb036e1014210403d844a18cc37282190936127c25086710922111421581b701762b8c30b403b8936127c25083a9045608a403a85c1010200ec01e83c880eb126c24f84a10ce201dc336832f0a8a137c24e867306c6037424880ab041a06fc05d80a7017e17e41bd839101aa01e403a867c815715a424d84a1093e19c403b866d065e151426f849d0ce60d8c06e84910c6602fc22284310176029c2fc837b0722193406780790cf901de24d84a100e618dc2b4849f0ce2124405580bb037e18cc04584470cd501ce28984df09a2127424d84a10ce607a406e849f0ce212441d4822b045210540e1864b0b9e155c1c6832f06660cd4336866b0cb205a405480ab0bf202ec0ff821100fa1704039807682d31b9406183050bf501ce250849b074a0894107816900e617f406a80410bf202a406040778936128424f86710aae0cd432c832f0cda0e34268864b0b9e070c28984df093a19cc0f480dd09221a6405480ab0bf202ec0ff821101aa05a403b85fd008219f22abc49b0942127c33881c3093a19cc20a85568c9b151426f849d09361284339836301ba127c3388491075208ac11484310176029c2fc837b0722033c03a807d0b81192e0e180dd066e02e2324c49f09362d0a30bc49b093e128433883a5072e1b9c19486168c87128424d83a916960fd231fc66b011a18da319c49d09361284339849f0ce2104c20a866b011618da305c1550e4517ee1d4839f0525150625d85408aab155426ec58309b917a62b8855e8187030c24e849f0852065c2b585fb093a030c24f8429032e18fc15d44d3810e127c24e849b080a10ec21e84230612066c0c5841f85b22ba40c2413f893e126c31940c3827e0bec2b584d30576190405d8643080a107c29d85e9017e)) (q (ReplayFast.packedGroup 6 0x9c5618abf02920e3a319c3b70b0e04bc4af840f0dd61bb41d989650c630bdc1a9c24704920b9413a835302d1152e1da83b70a95183617b82468a9718341d9854b130a26e4314c2f700e9152e20783cb08ce152c37a89870c2e096c12e82a905560c441a783ad05e60b9230bc40f04da09bc1a785b105ca0c5c17983ac8a9709a412d825d048a091c15482ab06220dac17b854a81b70ddc06d460d825e260409789a90e0a1c1c13485cf04b60e1c15485b68c1709a412245ff868a0c242d841d183a211321a7c34f06a60eb228cc2990a3117e64ea81511179170617b82488b63103c1734579853e129c560455b8586100a29ec5270a5617a45708af30a13156c21b43e7850214cc16d427b8766224a121c4cb09f1071e2b782d8825f04bc0e38243076e0f440a9827b076a1614152888684f7090c09781c7076e0f440a9828707ce0f641e7812709e613e41bd8af507d209ec2ab82dc87cf0a1c0a98309061625f412e82710f7a00641ec83cf024e0f9c27943d1876a2612121c5b1038f04bc28483b70a7a090c2e08579038e13e4296827d053e17e20e3c153024e04ec1e881c7053e208a2fec1af0046043a2bcc15305060f641e7812709e613e41bd8af50af20fa22e0c243061617042fe84f90a5a17e413e45fd82a60c2c2e0812707a2071c2fcc2a511111706185828304920ecc18289948487054c16982430a8a161613e81c70a5e0f442bec4b3024d1516134854484d709ac12342d584ca096a121c28307b20f3c09384f309f20dec57a83e904f60b5417482690485153e134825a87cf2b0c1bd810f08660f9a29ec3b70a9e264c1d989b90a7a0c2c2b488908a9f0edc1d989b90a7f09a42e14509825e0edc4b1850912b60a7c18583b312ca14f413e85270a562b2c57982550b9a00142be82d88a7b0a0c2b54509876e1bac37682690b9e096c1c385b7057e0912169c3090b9d093e14f824e825f170409782d302760edc1da882089c3138410842d3876e0b4c284812709e62b0c55f83b5035225aa169c3b707960b4c284812709e613e42f48af5076a0ecc4c3840712d6021c0d4853d0a2d14260a8844885a70c24284825d04be1124138829902a2007c1da81270f7a13cc27c8b03158614b4036810b050200ac16984ae8a130ed44be4449876a221a097c5c1089204bc2fc83b707ba113c2ff83b307b215a428488850a1b021c0d48507157e076427681c115ea078613081e08a1315a41e5814902462214248c027010e06a40c4838f09f911262e0812f0bf20edc1d983cb089213cc5658ac30bd21244013825505320a8428681490a122afa286c3f708fa10e4284c1a91109124627b8ae109f22bd427985e912da265404381a90a7d1126093814902a2053c4448885004e0f2c1ee844f010e06a40e08261048e0ba416c8531071f2b2c2f4854f04a90cce1418562838306a404385d10082147c5708af30992061427182dd087210dc0e08349090e0ccc0d0c449167a161209cc087092104be1db844f04d2051c2e7825b070e0a6415485fd02a2007c305812b024e04bc09c83d904fa149c5818ac300da01bc08780df03fe06a40d781a103ba143428484e106fa0e3c068460b89f2181629685198a3209f22fec6b90b6d07860f082468bf30edc184830b0b9e17f42fc85ff8276208a2fec4f3158625b40d488890bf7054400f810e8bf3173c0938151111117ae56381268ba3009c12945cf84d209722e6c26104ee094c00d87b88ab7110c2ad45c1876e17022e1c305048d17061e583b3169225922dcc3b312c916de123824506720dac1d645b1876e161e1da89588b0702fc02445818026002c3e7457f84c215f617482468af70544093457984f6092417482d48aeb0a0c17482488ae3044407f456d83be11aa2b4c02105422b4413e4563848a092413082e904a62be42714561802a12ba246c4af0a0606120f0c2e909c5077e0ef81e088d7101c1e5846d08d6123423b822c83c30784116455f80e201722aec02504a5156e04384e3030a0ba40c584248aaf021c4b5454f853210e423e83f68a971c341d6454986120a6412f4547898a13e22a2c29904b5150e00a8071001212a4251805c8a23061c0948435831604b408141a587962d220cfc44f086e10d40d2819f0a21150605f80908a7f101c0c4853d83aa058229bc29904f914d613e851b84c21466141824487930f2425244978042125a287c28d04f9142e0968b12892f0a8412a416188720b7423e834508d9036e06d81608893125c224448589261212243c493090d13862a384e08963143c25845058a1e141225fc50f097d13162a184c4898715f428544a38ac2130a108c5190421001e2518006896312c400344a5894a001a068c0db01a1034e06d80d2831f0e140c7417781ce05da28ac49916b501ee073807a80fb039c03e44038942100a23dc49d08f5113624f844c891f126c2474479893a11e2278c2110a2a15b42784517831214040944513876e2a42288c47d068a0d24236848703aa1604094858302720df628882108387021c16e85310a6a14dc2b8854f0a86157c2958503087210dc140818506fa121c0e18b388a0f06240958501964e1402157c30b06960abc00284fb85020ad629982dc855f0c2c1a58ad282c70ad41ca82ae82bb057410a81628083009c02044e3810e0b6226dc02115a5) (ReplayFast.packedGroup 6 0x10921ecc3b3076a0a0c146886b0b8221321c7c54f04d2091c12282f10ca10cce08e81a1881e2c8a0c9c3090c7105360968570823b04bc0a6811d034227b41d98aad035a044408f8193100906b60cb810082df07bc0b7822c834304740a681ad0342069432f41a187962d2432b81a1076628b40d48abf09da1484296853511bd0706236846906d218320d6c3cb023a070209cc6af0d5a08b208ec14d023a04e40d6812f076a0ecc53183330222047c3f581938032042c27484f503250cce2f48a0a835b04e40978655071e110c0888109021613b427484eb0a5a13d4264812702560f6413e8a1905420c2c19981ad03f610e2221c12f027219541c780ff025a049c2798acb1586043c0d681a914320c2c24b8332871f007c01388ce82730ed44ec83b3025e19544f1830b13f204e40c9c50b024d04e62798acb092e229208ec14d0a3204e40c9812f07660ed4013830b07960e3c088811d0236042c27684e90a4214b457a84f50cc20954093812b053204ec1ec81d515f609fc1a2884f089e101c221872708d50e3e18583cb01fe04b409384f315960e3c24b81a91159064e18583cb089e2d241d9850d032613cc093813b1085064e5658497116d04e628c830b029a04bc29e83b50766158c08d87130e2e276c589812d024e13e457a81930272270a2b1c53d025e0c2c07f812d024e13cc5658497033d14f6097830b07962d241d9853d023e27343eb801b0ac60a0c2b488a68a7b0c2c07f812d024e13cc5658497114d14660a6853d0a3204bc0d283b50766191c506464f9616049a28cc12f07962d2428c83b31436191e04381a9021204440e1443583520612084c0870352042427484eb09ea2b840938435030917a604385658352070a2a1c325015d14f632383cb169214642a14501851a0a1c41944e38336070e08080ff031604b40c28501024d05360a681c30cc905e60bc84028387070c0a883cb16920a761d988de83c3062c08041c3879607065a483b313dd06861e58b49029f0ecc53c414d8c9e05340e1830b03c222940a7833303420ed450541a1861604bc22781a9076a0ecc53181c1080e068429884428343009c5658ac30bd2095414e81a0888706a4043802706160b6416e82e90692110c0c5818509fa2b0c2f481a08887040421281110886043421b8491899213aa199c30b06660ecc2b284ed004e0c2c22788b511d606a40e08563080e14f40d08283053a09f2199c52115ea1744130824705d2138c45a41e182a200842b483b5050627642b189ca8387278c0a888ce829b04bc1da83b30cda052432781e1029a067c0a7814b06160f2c22786430d8a1b0436188c3115a021c0d48491071e075c27e81c3030a0d140c58193023604020cfc3b51135053618583cb025e05240a882a1029a125c32187150e261c444ed851d0a3e101c27a852909920a044e18345033e064c221811b08020f0a0f0c30b0796113c5a48333114e053c185866f0a6222dc18581e1038119be1c781a9116d0cce0a880210ad20ccc4e6466d87660f2c3278b4913ca054446845438a86227229ac0210a6919ae011810c8cc30c2c2e8464f8c9e1984332c9ed0cc7054446e4661834a195c32fc3b50cb70ecc52a46578a96051c2a785cf04d20aac123824506720dac1d987730759193e32786550cae05441da88c08cb30b0c12d4657876a276232ac54f04d2091c122836b0ca30afc14a464f834a14643238151076a19361d988c28c8f06941da85cd8766276a28cc54b028e153c2e7851904d20aac184852b048e091457982e906d60ce41d984e30e720eb22b6c2e905b5064608e81910201064e2b6811d032604022a1c12f138a021c2e688350276150c3e88617823e16fc13b804701fe0b2c0bb45cd851a20d22a2c13b00b9071608f8271078906ee38e83ac825f0edc1da8545025e25f40dd829f079e054c4ac412f8766151409783b7037617341e7829f0df61bfc4ca82f7038915f62be852e8b9b06ec1db812f0a8a054c30b83b3081e256c4b2829f05ee09f4171852706122b2c2e682468c2f0ecc14185c112c90f5e13e83d707d1151609783b703760ed41d9854512b21bd437b898702a60f3c14c861704b515161d9812f076e06ec2a2862912c915160a98545079d18fe00687b8825f0edc0dd812f0c7e263c2c2c29f0c8e0f3e2c283cf07b20fa4093864b8966154a31fc3b7037604bc1da898104d2096c14c86470c7e049c1ec85848c8f0554446463f89f214b41da851913010d3e18d8b5304ba0b0412e85b104de0d3a31dcae1095518ce20782e505c60c441a742d585520b52306c1f108f5152e154826d04b51466134851904b514d61508534890f04a4280818683770edc2a58633076a0ecc0dd840f0c1a26144dc82f706a70d5c1724335850609220e2c40f06a506860138abf021a053c21c8437066a121c0e281a08c1b0ed41d9860d130e18c61ab807e8c1b0ed41d983cb08ce18c4306863f04fe0d1431d463f85060a3412482f7105918ee2078b1a8c1b0f2c2938acb0c720c242e8838f04c206a44b5860d12ed18e61ab85b08c63103c37d897d0c6226520ddc6330a960edc097898f12e206a40dd8523161218e20ddc12f076e18cc1da89810a96263c31d80270a6a0a8444641b98376084c0dc45358a6a094231dc9710352149c5618639957e18de0a8888c871f))) (q (q (ReplayFast.packedGroup 6 0x114a116c40b04591646013810a843f0dbc10f4573868a0c2417342c5858a01f21b6c1f506da11e22b6c2c104890af6153815706c505b6187825280ef05b415e80768a7715b4048445f88be0ec227dc40d06320b9a26cc47f0871135607080e30191131e07380e5096f047c02144ad823e03fa253c44b07810f0e22583c2856b0ad413f44a1861618ba108c2a502aa15f201ec03d0421093e14f82470492098414184a7049d0e0e1c18326860305541f442fd85fa0c04061449f810e2c1224ec02709610ace15281570565126e12e82c104bd090e121812a88d70d9c14a4467802a0a9422342eb8406040c175810088a70bbc123445185b615cc22d43c584d20f12217c22301c2085c07280ad0cba02ba1f8c48907e110b636e83b50dc10fd61dc83b50ef50f9e1d986e087c31dcc1d9876c87ab0ef41da870881ab038407280d487a7112c21142cd88960f1a10dc63b031105de138825a8093010c02482cd02ed05162d1809b0b2105060a0821b02890f3601082a107c50cee024804306760b34061439d803e00543e8433f867e0ce412e439387260e7415843ad861a0b621d4c06d0ab21474128439f873e0ea415282a714250ea651282a114310e961b48478873f22d4457829f116104961c18124872f0d2c1f3436186960b721a7c2bf05610cde1c5848e86570d2c27d412586760492176c2a505010bae0e481ec85770a94159c281098e01ba0f6c17503da02ea14bc727051f0ef4378422d891210ea115c1a7010608a6218810c844b0c7420682e2843f07d423c42198432015402d85a68433176c02b859683bf0c8c12f41cf827615142a3812682df025404881cf018100c6018816e82d700c41a74169806211aa0afc0310b6d056e0188632828f00c40ef4125806205a2061c031075902ee018822c80f30084128403f829a0492018c03f0c8e00c2039c13b024d00c6114821902be01e4039821f02d6050c018828d0c0e08ac0aa8694807f01e401f80bb018504fe2ec809b0b9100c6114821f028601e41d4839704320ac40af813f0d2a1b5409d8030827f0ea41cf829500f201cc14782968197018c030857c81870ed43a640bb828e0aca01ec0c3007901e639b80790efe00fc3c083a9072e08a411282190e4206d43238b5502b60ac405d877880f300fc3c082b3093e126c1128219081604fc0d9843c807f032c01f83b50566051c1d98746807f032c57182b30c8219241d4839f028e0a442278073093a0e5c1ac803f06960bb43bb82bb06c2114431e403f8566190432483a9073e051c148807300f20cac01f82870c321c5c0d4872880f3113c03c40cb889e0acc039849f073e0e5c1e683590ede0d2c17587370c82032c3bf83370a76191401f842d09b10bae039876f06960e7c227839706b20acc0a38743093a126c1d2877d060e0bac334866708a601e432943cd8566051c3a183b915c61df2065c49f093a032a197c1a70046139a176c76f050e1cfa159c2b300e6128424d83a9072e08a410c82ad02b20fd4197822904320564250849d05da2c04313862b0eaa0f541e6432f80e60f8419786d485670ea41cb82ad05661c643908219045201cc0ac86bd0c860a8425b83d287bf020c0d3818487a7128424e862b079b15f41e9862685db0bb432840738e361d94250849d0452087c10c86cf02b20544039876b03c61cbc0ed861f079a1882039c3df08ce01cc3b143df8e5e1c6c3678151045208640ac83a9072e08941d783cb0ece0ac41ef81b5036604fc3a884ad09a901ce39780870d9e1c6c0a8822904320564250849b07520e5c11283f30ece0ac41ef819b036a141c0ea807287bf127c24d80bb0c461da205dc4a1035210bc05d83df0c39197619181b48657127415d865d08a60caa332c13b0af900c61d4839704520864158815f0061090e121806e8973098432f42978452087c0a18297097204ec0aa86b2851f08a410f8143054a0a3c2d480650c01197e15080210caf2b3c13e4651896e1b52323c4a1093608a410c83cb02b20fca317c1a906c51856587827c83c304440f0457d8afa09f21f2c3e50255184e25d84f68c1b055c00f810a8c1318bc27c43e1854a0a7c36542ed82aa054c35e40318942126c01882ed0c1100c601884a10936184c1f086148bd3076c28b457183e6050a1a9c40f06a515961ed82508a1309841e24109821204741da850d021f22f408e850d076a04242b283cf053e22e408e81090aca0f3c14c825f0612096c13885710a1a0ecc1da879d1186006420388ad0352043c27684eb15ea2b8426485088ae30474286819e8acb047428683b50212054c44d45638032008c3d941bb853e09f2084c11d021206ea29ec1530a330a7c1e741bb837614344508153079e0a7c46541bb828e153c2e7826905320e1c1238245079e0ce41b582bf02a606ea084c11d0caa042428688af053e0f3c0a988988213047428683b3023a1954043812f0a32044408f81090f362274406801b00120c2c14f83e28a33021c09781010a32065c453410982a6042228cc1530ac91436152845582aa0f3a21ac08708690f6622a852909ea0a940aa83d7024d0cce5858128823b0ccc08e83b507661434199811d07b204ba285c2f904910f661c783b307b2142c20782f70887091c0cb84428a1b18c4531450b950e0d5c2d888eb061215a2221c101077e) (ReplayFast.packedGroup 6 0xa840a880710b650c1e2cd85ad00b616f2106c0e701c2038c2ca820d060e180402985e0860f018403285f6831f182458640d580820354393872d0bc60eac350828f08d6039c39a813b031e16a2147c28d0e69063e1a2827f0a5e12cc09385250982039c07080e50d7e157c065868300ca17bc01d818f0be10356020834501c2039439680af0d7e0354183828e81ab0c2402080d50b5d010607280e1008202bc10b8223015a0c740da43e181c6039417c80908083010420f83e08807021c24f84af068a140c33c84d486b30a7c32b40418b56092c020854280870454085404186b216ac07080e5015a02bc184819b07560e84113859708060a54253856b04960e9c07383ab01ca09e40218041023e0f543894543874e0e6407080e50a8516ae2d5841f81c6039404885db05d2062c04380e101ca02b4057819b0612107a2d5c42f0ea512b6134856c8083039c0728043008a0444130804085bf039c07282770089086621e83ed078107f614681510cc907a62cb83a1043a1d4423c83ab0bc60a541d880ff07320384113821701ca0d640f184d502b2086415681fd015e07a20fec0e301ca0b7a0f4c223042e06cc0888441087e0fb422584ad077e09140f481fd0b5600242eb86bb0d6e08ac35f45d781ce03842ca8071041916ae34783b90d09165607380e10b56175c2ca805b0b3a019c2d2459581ce0384071859500ce164a2ebc0e101c6015c03180550ba516ae2cc80550bad166607380e30b56016c2cc41fd8446087411382170cf61aa41318b4483d307a40fe42198446085c217831903661a9a0fec0e701c61a4c369821903f91d46206840b06b11d361528155072119d62bd8609958a17ea2f1c21d044e050a2ebc0e101c6178c03085d686b30e6410e83a1042e078c1ac84d48be7182409342df85be02422d7c4db0e550a461d583a1052107a607380e103d1167e0a88590884f020c33a4307845e0e9c07183a101ca176c0488197060d07a62f981e90b5e019c2cf41e981ce03840f44329800217aa167c387065107b608081ed020508261a2807e81f703ec213417382e608220bfc2cf02fd1a7e00f869f0ae3007c257417582ea15c23a5c31d0c710bce179865881a70804069474782a6042a3a1c0f3030d012605f80488e7f021c00486328c83040c07f818b02221902310c30b0c411cee1da8a9e8e730dec1c8417f82fe01f232cc40905c9049609282468abb0a2413f412584920494172426d84da19641e044998ab2135a083c0850ab903f6083812d022203f2181c405060501de24c80768e6f05442224733876a1f0a397c3b511991ca61da89908e4b0544283432f82a20cba391c3b90e430ed45404675804619d2358c17704e21ac21f4c3e90a111c660d485fa8a3f02dc05944ff8a4608d433044358a3e148c5708b09086a13fc57b4509804e2b2c56182510a1216422aec719004a0c342ae81c68e3f06bc2fd41b7861606dc16c85310a722b0c28284ff0869181e08f81ac89ff062c0c08101092b044457741b78616181c57b403f836e062c0c384fd09fe2b0c27a803f021506de0808103022204b40db810a88b3124c24a84588e370f1c0be84028e3308fc11b86428abb08d42ae4717876a27da1e9c40507a51c561da89f287cb11f41f24711880a112c210470d880a11be57084bb030e11bc22d460d89da1832383c3b50e0d1c2e1dc89768e130ee41de89768e0f0ee45184705877a25ca284c1110a110fe61da89b487d30fe41f446ff88622b9a37dcac315cd1bde0d48ae68deb007c25846ed876a279a375c289106d1b5e1da86d68dcf0ee444946e5877226fa36ec3bd13351b5e1de89a68dab008c00e88a28437008c0d3821a8d9f055409544e78046069c27346cb83b6086a273c1db09cd1b1e1a581db16211b161dc8aaa8d830ee447246bd87722a9a35cc3b5129d19f600f81db0cf91ad61da83b912951ace1da890e8607065c181469f89da0432181c3030d3d082e105843a8d63112c25383c702fa156a357c1e108691a9e22083ef04bd1a8e4b3840512c91626202869e810302042c4468d82a612bc27684f90d191a7e22584248d2b065c34a8b128d330a640ef4695820204b40888b168d23054c346c127029a042a343c44b08750db62258103084a0db4211446f88de062c21344458046069c2224633803e18ca33ecb0b161919e60ea81888ceb069c24646738022209a338c135024d18ce257863283eb07d4234466f85a20422336c1350cd30074333c1550c9d082610481588cbb069c57344e782a6139a19bc01d0961082e21f820b066d09be137831304b9136e15084da8ca7076c095455d804a0f6c2ae46518a5e06ea324c0130c8f00444124645827604a2236c48908d9189e31384408c87157457c83ac858b05ec16246418c6a0432035cb0300d518f60108b2104a118ee01288f48c6713e42bd462b8ab201ba313c47d07d5188e57e82d88c4306a402042538616094a30fc01b04c609422aec30d0ab9187618582548c330c6c12e447188e2116a303cae905b1176e07280e3011d1726188826f04b90eb604283ac862b09bc18a825c87bf06341ef45b7853205da2d3c27104b915b6191825c81bf11f4220407781be01da115c023045505a626a8168857f0afc2b6455f8012157a2cbc3cb16610e76010839c87e30f2c1f8445384ea)) (q (ReplayFast.packedGroup 6 0x1484296853480d70054038806b09490bae027806c85c70c6416fc2e7057f0b8c12f849b070a0d9419f805a83bb130c0ee40cf8b4e04f4067817706720dac1c382bf00b50b6e134831904b90b66150807885af0a94144827c85a701c414681ce856b132c03642a9825a19d214bc19b09290a4617c835284af097c24d8060844f02141fd422389120f2c1f9421d870a0ac210bc1a90919083656e827c8403102417d82e283db09d412341d383b62912060c1d3068603020f5c1eb040a015a0c3c08715c22bcc25d818705b6106c22d41e98a96172402d83170556097a0dec2ef00b5066600680110f0d056e0ad8976810307641c081db01a202042424189877623c20b5c2a900b5059608a800b01a9057e099800f0c9d056e1dc896a82b30ef45044147877a270a0a2c087030d04e62c38960824b0ef4524403b85f200ea073cb5315920c6c18a838509360d4402d40e5817e02ba071c40b079611b2070c40901b30bdc01d404784e2011a069c3b5134d032e00f8151048500ee01d82e2818709241238283097100ee01d8124817700ec0f640a380760bf204ec03b0675026e01d82ea806300ec0184099807605aa047c03b02bd019e01d815a80c700ec0a3406180762d3202dc03b0185015e01d80ba80ab0d2c15a40538542013601083db00f101064fb83b3140100ee026815901c6039401d805301220ba4258853900ae0eb402b8055009a00ec02980cb07c212c42978041050604fc368405780b6015c029803b009a12bc28180e501c6023c0c580e101460d1406481d5030e1caa02dc055009a00ec02984b10a5e0104141853680af032c02080e501c60244120825a80ab013401d805301960f84258853901ca038c048804104820ba40ac839907561d841d682d90e9e0c242fa825880a7032c1f081988083016c030869302721b2401d804d02b201041d383990da20c9c042830d096214bc07185e30d9a034c029827f00ae01542ef406180b601340ac80610d5204e43568085061a0f34355406180b6032c02083a707320eac2f182ad07ea0514031805307c20c9a029c15907ea014c04e80e701c60c1a02dc03b009a056407080e30496028c1a280c903aa036404c808502ca12642f183f5009a00ec0ac8085096214bc25784f902920184033820d00a6027404d840301c2038c12580a3068a03240ea81290e5a032c07380e304fa016c2cd8257048905960268159010a12bc27c80e101c6092c05183450192075414b4099819602641f086ac8133036406583e10131014e07380e500a610b41ea40998496028c1a285e307ea038407180c903aa013404c842f02a21c7206cc24b01461a4c06981390da1034e01d804d02b20214257850309f219dc07080e3068a03240ea80d90d9a178c1a483f5093204a40b2820101a604dc35f84dd06fa061c0de81888077032c0ac80e701ca009401d419982b202140418730828b038c25b859900ae01542ee40a3828a032c0ac81990146021410b40a38146013425881e8842f0f843a941e9828a066429c80cb01c603941f0853b0ea5066616980ca8147051418480cb0b9e028a01dc01d052200ec364414582b2038c072813903321b243a9801d01220ba40a241998196039c072803b0522038c072809105d20514368868b0ec2032c07280e301220c14047818b009a0564111821d03321cc40418467091a1dc40d581e90ee906ce18c8638828b01340ac80850ade0b5a051c0cb05be028a09fc2a104f904e61f080ca8147056401280170d110136065804d0146003c00482df0d01028e02680cb0d36002c16f867a809b032c0a282170446032c1f0821d044e013409c815904d21aa413080e301ca1354048404d898e032c1f0815900820e9c1cc80090d1606cc134813f0d120c9c24f830d014601320d9c0cb028b0e84122413f8082088c10b81b2809b039c07185e5009a16d2051c15901ce038407180e5014604fc026814489ab0ba4321449f82b201041d3839904960c34193849e87430eac1d08294893f039c07080e30b4601342ec4291893e0562065c291019510b602d858c87ab039c07180e500a6171402b858a8197178c1ea873d0d4a10b41fa80e70e820a342d480cb0d8510b61ea84d487eb0fd4216405381c603942e380e701ca172c029858e87eb039c07080e307ea175402985a087eb039c07080e300b6015c2c943d58bc60fd458983d4893f005c00e867e885b039c07080e30bde174c02a859c8133056400e80e701c603940338063093210b404c849f0b19135609d8740896f039c07185bb0c1e014c2f3442f82b2007407180e50256126412184f301322c0c03684b700ae10ba25bc0e301ca171402a85ca893f016c2c54499895e2b32217c0530b8d10b60ac80e701c203942d080990b1d0cd624c84a8852f2c3434e415980820564020842c82b30a5c3718305066a01040ac86de883f04cc09343e7804212ba0acc3e700821adc2f180e701c2089c10b86db02b205442d280cb0bd90f9e020869702761b8214bc04107cd00ae015810a851f2afc01384ee81ab009c21885908083010435080410d7e0a5c217841f01aa13540ea80410de21a0c099812909f21314147855e852f0b7c14b442f80821cb214bc41f00820a5a20fc0e701ca12dc020839901ce0eac11382170e5a1c3c21786830d420ab439586bf02b2) (q (ReplayFast.packedGroup 6 0x234232cc3bb14b9195e1db8a4888e326ac1d989a68263020c39b4113915a1f6c2388a0880ef054c00f863303ce1bd426a84a5057e04c40ff855302262c0c180807700d91946373888683cf007c0a881e68c9f1ca44be427b84f6223a1b2c2a702ae115c31e819b06c9190e44380111015189e4c48011105d18761d989768c270024417460f87722652306c309019a0392304c3b5111d18064ca85ff876626422fbc3bd0beb0edc52945f1877a0edc49545ef877a0edc50440b3819a02ca2f6c3bd076e297a25ac3b7116503b601382a7096a2bb206ac0ed01a917a615381570c0503b607686328bcf003c1db88108bcb03c407a83d48b6721b42d98ab48bc7006400f879c8bc30ef41dd88c28bbf003c2eb45dd82a219c22edc0190f3d17661dd83b71501175e09986328bab008c49245d3803e18cc07684d48b97007c26a45c7877a16ea2e2c3b7142d16f61db88cc8b770edc51f457f877a21121c6c115071a1832247ca2b0fbe11c608a831e882b01fc20a8200886b06a40ee442f82a60e52210c3050b86092413082830cad1056184842e88070a7c31182e9049d0fa61a5844687a70f8c2ff8446879306ac36543c78c2611c21aac13d06aa16fa193c56b060a10841938710878b09dc2c14121819e09a409043a186120d82105c44b080a082c20283b103be0c8c1f7843e8417077c191820a847f08fc0294389893a1942190c153053e0dec1f441d1878a2bc41d081d080cf099403342cb81de123212dc29904c2096a10cc31b014d084e20a84e8839b002425841c9832e0c142c44121880a112c05c8121078e084c0e481cd071210f410c83d30806123a13ac5c3060a09d413982490e2210841b7832700b6100c190843e838f10d40db857f0cc107160e3857f079105fe0d4848d095e062c27682cb0201011e08f81c502fe011a165c111074d012e308813d0116047c2df8277017a06f4165804a8b6b04440d642bf803e1bfa053c409057e029a171c40d05c5104e560829f082516ce0a880728b5f0a0c130835882db091c130816c8a93111c2a48b0485c30c6c17045ad85422c422d5c3bd141916a61da89308a6724c41dc895088f304cc2f444518a86274a20cc15315450dae0aa849886cf021c20c841d08a10d5614182e904fe14cc5a842f18b9e153c18482990655099e010861c848304544c540618582018210fc2f1083507c60f882c70482099c1aa82e0837b0dac0de41f186ce0dac17041ef843e11e40f88102828707bc0a144df85f20b820f6c1ed06ed09ae17c826a863f04d41ea426584ca091a03ec31f00f90dde13483c083f3284423f8a0a83bb007c0a885eb0bf6063c26881e509da07e429684af050209f41bb835d01a2036c26f808703b91696206803a8b470ed41de89b68b430ed44b9459d876a246a2cdc011001a1e122ccc011001a1e0a2cac3b51571164e00986728b1f0ef4413458d876a1b122c5c3b511b5161e1da8a2a865f076c041832e892306bc2fe8491087115be1da83b3076e261a2afc55f001e00243de455f9042002c3c64477915a05444e14423880e11dc211454393be0d2c4ea453b803a12ba12bc257087514de01082a7096a1b3a157c2a1055d14960d481db031d13be1ae80da89cf0be406144dd822a1d1a1b2c0cd06c907ae0e681ea86ff0dfc06844d582a22b6425244cf854a055458844c78036009c3dc44c3876a2402069c0d313010fe61fc89888973099c188825c896f069c0d58966894f002c007878a893f127c00bc023002d127e24f887500321e5a24fc01f003a00543d64017803a005c3cd4495801e203a23dc19b0c4d11b60d3846c87831c6c1e0409d88f6027444d447b82a205544ec444584ae11021b4c36908f50e56041844480d700240354307854a0c1a0bdc39502f511d604184e68567007c159443f880a1a1a0ccc0130331026e0cb809a836f021c0db421b8106086a210c44b080a10840f88588871310fc1c4843c848b05441508591163a09f2051c2450146129c22583950e3511b60d589dc80672b2c00d80330ba102961db88be80672b0c26780a5006619aa192c28d06962b7a189c38707120fda03dc3b71145011603d804482fb0b0c1fb417b874605f40d88324813b054c460407d8626016a03dc05b067a01f403d817b0139119e1dc87e287a30f444d84461877a212a22fc8cd025e232222ac3bd147910be1a28ad4885b0ef44ee4031840a00c2212c13b0abd106e172835586aa016a17ac35105ea0b82201c46108bd05e6164817887f71b3c0aa873909e50b9e20682e687eb006c131829f0ac90fc6359890a87c30ef448543db832e02521a0c50f00120a340388525098215120f6c34103d90f560a8857b003e2c521d5c01b001212ba1d3c1a902190e8613483c1068201d21ccc47505290af618781af057902fe05f8044871b002c2b0432786de11e20bec39507460c9a090c44b094e0f1c0be8120870b1034073438185ee19620b6c02502d90b9617382e506fb0c5c178805a8147091c25382c901450b3e12e82cf04b50d9605f80ac86a70be41234349831a12320b5c2ab02d505ce1e583f102e60fda143c3b50772201a108c7c307661f1a060c2870421024e0cb82fb08121094060809286870a8422a433f83b6121a19dc3b90f210ce61dc8ab2821f22fc462810f11750c1e1c682ec85fb) (ReplayFast.packedGroup 6 0x27ca170c01f09a105ce2448172847f10141b641ef846a08fa0e3c087038d07b61d181ec83d70bbc1be419986de07ba0b8c1990abd03760b881ea80cf03a4033403d81ba00f216fc00d07e9068e16d81a2844307441bb855b04421132155c2db0c520742047c26907fe06f418b808e837b2c6430582ab037a01d2162c71513b507a60f489588587020c14bc3e111e9051e0a3895684bb270c1da89c8843b0eec53541e78106168206bc3bd015f0edc4eb40a7877a275a044c41b06a20b9202dc05b014e030418d825d04be06d414c849b05c6087415882e101ae02bc04480c903aa07c40f382459316080e1da89b683e3112444741e783960ed44da83fb1361072e4c283fb131106d618d81f10a15029e18d80a705c6097c14c849b0b4e173c0f3821d05620b8406b80af011203240ea81b5077a231c3f88853068229820dac3bd0776230c53183fb14d105ae06080b581ce103418d849b16a6087415882e101ae02d405781cb011206d410180c881830c6c5a9831502d5016e060805b04890a2e0ed82a507f50916441896911ea020c00e86cb0356259c16d813880b7030402d83dd048a0b6c0ee42458516169c16f849f081a0912145c31907c2091400e83bd113509161f88083048a22ac33689f6848b076c041836b0d9606ac454405b8182016c2e782df0812091202dc31900b624444fe88a513f60996041801d0791016e18b83110a96016c32a835105e609161de81e98776276a060c0c1063607a42e780a702b507a6060831b0b9e029c2d541e7863617240b5c2f502d50306060888511ee25ec00e82e312f2079c4ba82a502aa0e442a8854d099612bc264806f013e028426c41e78caa25ac0f4835105e61c2a060c0c105c619540f341f58b9e153c17b831704ca0ac20f3c3bd115a283c508883d02aa1d34325841e83bb173c0d1c54f062e0d3c15882c30b820742060c38f018207a41a882f30b55056615281dc822b0a7c25040f38016045404380f2827f021c0e240f9822a002c11540f382ca12bc27284ed09f2140c57780f901e606040944123803212bc27c84ed022a04cc09f8159025103e607c81230289062614f815306c505660c0810c827f04cc092c4af091a13940af810501f103b601381bb06b215e4293826106122b0c07540cb876e0492060c3bd1415028e13b80a280cf03042f3806681831794033407782a206a407a832880cf01dc07680c100ce021c04180cb0522238443d827501ab237c1d988da819703b403b80c100ce021c065812f0522236a065c29111a5019e033807701da03040138671094a0edc1dd80cb0b2e0c8447140cb804e12bc27682cb01aa23c42df81a505060e24476406780ee03b40608067010e195414888ca80cf03b403b80c1019604fc2de8067019e09a447087a30ada0454115887a827f04fc03380cf0f460064165413f91960d5c1c08664819703b403b80cb0b7a19ac06784af09da03542cb84dc81ab1ea408a874711da06940c440cb80ee03b406080cb0cd60b2a065c45f00ef03b4060844f00ee032c06a82910a2501de07680c10caa01dc09f815908160edc01d8a7682b30a4453d413f82a2113c0d48395076e04fc0ee82a5077605640d28a7e82b30a4453c413f852229ba03bc01f010e1cdc2eb84af09da13e438c85dd027e172c03b8159019e202425685970719056642d859714fd01de00f84af09f217741528076827f29c454e84ad0ced03b607680a48197054415080d5072a07740d1813f0306185458884ef019504fe00f844703ce13bc10640ed82a2030422780ed02b204fc150839503ba06a41de881910a203543a5884881ab054404380d4827f03040768159027e0ef442488450c720c64428812f109504fe0438633026a1182076c151003e030422785d70266021c04180ed024e13cc27c8b03158614b438c83bd03ea0a8409f8abf050201bc14581a301b507d60fa8639048a0c6404c8930848b249418e8a4283eb295c4948a3d03be0a640fe8a5281db0304041808702660ef452389270c72068404c8309149603b451d40bf82ee09c405f82c50b0505661de884681d7160c14b80b0818312d406081590cfe129c0a8800f0b7e033c141883f048a0a84075857c82b3003c009883c81c70f2c205848903ea038a089c3b70d1d030606083b7034a1a3a060c67f0182092c1cf83b7004e0564210868e818312d433f80c10b8a17bc03380cf091d03060608683022612b4067831f022a0edc3f04113822616aa18fc01f063e1354042891a82271ac41de81128d07285c2868a1881831a0c06086931466143451c4693825e1a3e1dd8a30818314fc3478a331472283c09a80c08d1f04bc0ac45ab877616aa345c8ad076a22ca344c2a504f90f4e14f83d28d0f21dc1da887c8d0b0eec1de8a4c8b9704542e5421f94160ed45174067881e0b6c03382f705de074410f82c90c150e363da838d129105f61e5848902fa088a269c3bb125d0b2e2528ac303520b2c1d34469916e0ecc4594369889610fc269843c81c7122420583cb01c60da42344683943a04bc50b468187662a1a2c3c587140d19fe1db8a228cf70edc1dd8aaa8cf30edc1dd88e4814b0ef4052467794461cdc49f4675876e0eec54d467383362b9a338c3b711a919ae0678019093e1e943d084ad0cde1ea226ec3b70f4a137447146658776))))) (q (q (q (ReplayFast.packedGroup 6 0x27e00b809f0262039c2f2897512f625e41528157042617f2073c38f01ce07740ac80e78026039a098c017026219540f5896b0022207a0f5c013138504c604f8017071e04c40ac81dd9316004441841a38c7e25620acc0030c4e06ac0ed850702aa2614008882a8263004c00788530026003c426828b10a1027e04f862900e9030641880090f95027e00b809f0182039c2f2896a81cf039c197898a81cf0cbc03b8a6c8183027c00b80130022207c009832f0405027e04f8017016b25640078832813f005c047c0130022207200bc09f002e030420680e710fa027c0478017076622040fa80b4818304c404781f504320302098c08f0346097a060c09f002e1a1a05ac3b510ed023e00b809f016a103407382db10ee023c10f40b5802e027c05a862904321a1a05ac09f00ea08aa044c4ed09f21a4200bc01701820b6c0ac401781820b6c00b8089013e04c405a40c1818207740f5425f813e08ae115864d117d08ae1da86c08183022400b81eb0c5203020f5c09f0112005c05a8017011204c40acc09f0d1504c62da822a818308bc10482aa816b082438388ac813f027c0d9809f0c62195404f80c1016a026429940b58182195405a80170262020c1584131803e12bc27682970cba0acc50740c1813e18c432a80c1013e026406cc6b50261030600b81af016a022406086550106085a060c655003e12bc27682bf03d6079c06c40b58342027e05a808f0182027c05a840d0632005c0ac825f02ae13ec1a282ed060e149c23e8ac30ce6110212fc40d01ce0b6c4964159813e087c05a40d982b2299205ac0c1016a030404f801701b22484491891d054a055c1c885510a5a1a24141891b0b3a0ecc48a85c1123d036616a80c1013e005c170840901b224b4498825f12650b8616a80c1013e068c09842d58182027c00b86b9076a252412f894c81830b8c060421f881a039c35a42178e0e09a2060c089018205d60cb82fb02ea0252060c09f042e030403a8130842f030404f86b483f329a41d98a5e82b3085c0f083a6826324bc1d9892a813f04c40ac801703f2023c16a84fb068a027c16d821f14150b562068319003e12bc16d85510e0e282c152815708f60afa10fc3b9146d082611581110202062c21341f982b2022400b813103f21024104803b043d082600f8157041216d4085420989da14b410482ec85670ed411781eb035e28ca0fcc01702b204c404b8707071e07e207ec4ed084e062c0d380fc83cf0ed419c415985c605620bac10102ea040a0acc2b3002e02240ac81e7003e18a423b86948567005c044815903ce0aae03a8269941a07b61d98a0883cf007c04184af09da109c0c581a7010603f20acc2e30112005c0ac801f0e0e054434a4159802e007c04184af09da0ed438f832f157503f600f815101fa18ca044c0170112019c0ac8885002e0224033815903ce026443941e7802e07b4044806702b210bc4484159811206cc00b808900ce079c134815905222622134c29112d5056600b808903da079c1348067081e113c0d4835715920564481426980ce0a444b582ab1309079e00b808900ce079c20780e70985079e00b81ed0112019c0f38979055626ea0f3c1af03ce0ed415f89b083db068404441bd8bda0fe2050c3b5156d022604481bd011f0c640f6843e8113023c044888504d206f2044c017011e02240de821903ea07e41de897912f625d447b847f014107e65078915141607e4050c1af054a055c24882bf01420b82044c08f037a10241348973076a02244b542698c5217ba044c4b90111023e13481bd011e07d40f881f50149023e0de821904d2005c0478895112e21cc0d4802301061b2a047c269076e0ef404788be8557055c1ca4269837a09a400b8219056604c42928908826304c400b408f811e0aaa159c907065e2702134c1bd0432005c1db8269003e0b2c0418525129d09a610c826902622552134c219081219f4041894d007616a212fc2a502ae084c37b409f85da0acc293809f0df5096612c83bd09a5096648283b911f1056e2d5815a8443178432841b5836a18620f6c40d06320ec412f849b04b906f60de82db058507ae15f821e837b06f416181a384d2068c0f681d10c1609641648220837b0b0c03ac1d100ea06f41ff81ea837b07441ff81bc858715bc161865913050b0e1dc83bd1365022616a80888577055415d428d8a1e0a3403980650a890ac651983b5141d0a5e53283b5156909761c583ef0561087610e898a8093012407f416b8a0613e4161405b83b6133a00bc01700b605ac12e405b876a016a12ec25d071e242a12ec08304b9016e00b805b052e02d448742978182005c487805b8106272200bc05b002e09761c789c280b70ed44e4801780b6011c00b80990caa068424f825d1216226c4eb809d13b212bc19b8669054a154429783d684bb016c0238099093e068425883b50a5e228c4f882d7106d005e00b829704ba0b9430c821904d21732172c65512150a5e1da825d802e05ac487401780b6011c00b825d095612a457084f5052e0b6c4ef82c383b6144214bc65513be11b4365425d876a016c4fb86d5014f076c25784f90a06144202dc05b0caa026405382c3028d029e32a825d00b6195404c82970caa04e402d865503660b940d282ef025e029a177c9f5115219b44fd42e5885a06ac09786d50692) (ReplayFast.packedGroup 6 0x26d42768551052e0fac0cd840b01bd0a3e441853d111d09d64ae899d02a609d447e81a7061a0a3c1d982610b86268213ac15311160a9c25089a3076609d44d0431f82aa01c4036831b8ab22c0c28e85270a690c66106851b0ac90c5e043830b098e100a016c02d00d90c06043899b0b0a269a17ac64500122c2a172c30b03890b2e4bb83b312e50a5e0a98abe84fb0ecc4b04271936a0ecc4de4269804e18ea133c2a704cd033e1538300808b16e44b0400b8caa0ef406b8067019e021c022800b04d21fbc536801906961522134c045019e021c06b800b019e021c134801901e109a6043804503d21e72005c001001603c43f74265854a135a078c0f1059505de1db89ea819f195417a4073808e01cc0a3896f028e01cc1de80cf1409051e067804700e6051c132826902ee0a644b5883d00ce04cc508834b08ee17ca132c01705ca281a0a3c0cf008e051c039c04700e507a600f84310e3105660ed8074817f021c12f4073819e01140f48159017e0a5c412888b010e05442b884f900e626720f4c3bd008a195a0acc04503d102fe00b86dd148d0116067804704e2021c05f8265008a05640088289077a09f42d3830900aa225a0acc04504ca02fc138808702b2169c0bb830905320cac40a415982a20ef441885b70d8d011613280bf04e2021c033815900220a2418b85a702ee0a641068023008a0c8c43943178512004413ec01f0b6e08320acc06702b109c60238017017e0994138827d05120ef44d781db02ee0a6431b861484fb005c2c74271802e164c03388270b4e05dc144829904fa149c2978ac3111a005c38c86f5135a020c19188fe84370d2c2ae40bf808e0994138831703b60c64043821b017e23e440c85df10ed086e0ed832f0406086a18cc017130221242d3800f043624a41918044862f005c52c898b10a6021c2ef88c6859f076c073427184ca011c0338177053201142cb898502a60f3c4c141ab834e06aa12fc01f04bd099613283b5077a011c4b04045802e169c1388177017e0e1c16783a300890996132889b062e20cc00b854313be076c14989d6862f165c4ec850d13ad099618b80e913ba005c4ea80b511360c644ef8265017e242a18cc66f13ad0c5e0238958803b007419b853b000e14bc27c84c10519011619e839b0089078600f869f03c21232188c3b713cd039e0d3802301cd0bde344801f0a5a022217ac01705ea005c36b42f58bea2602179c50516121abc1d342e5877a25c2171c3b9077a268216dc5010dd50ace1db89c884d70ed451a4269876a1c1210cc3b9077a20b20f4c0cb12b906d61da89c2835f19541f841ab8106008c320812d0bd5026648983b3121d01d600f81e8802f026400b807505c6236203ac099002e22c421581af036a21e40d58099002e0acc0da88790106011c314849f113e01d432041af802e09ac04cc38f035e026400b821905b60e1413442db802e0b8c4a14219835e0264179801705b60ee429289190432289a16dc1af01320bd20d7c099002e249c10c82da81330bcc1598017008e026417282f7065e06ba17bc80114520544006839485cb0bcc04c801705c90bd604c8017128a086435e421385b606ce1dc83b5153506be1da8a228133005c04c8213036606ba16dca49076629320d7c017035e293c134c3b5153906be17982b30342005c0d785fb09d213d416d826902a2288c039884085b70b6c50242f3802e0bbe37689d285db2a941d98a9c85cb28141978a5085c30034008878e84d30acc00b815104d20e54008886085b7292c134c269085d0b561da89d285670e3c15942bf8b4225aa159c0170562005c06542b192fe0aae1da899c852f1924423800f12fd0a2e44f8067111509ae45d83b511a9084e49383b5127d07d649383bd11f904c600687be80ef0ecc4eb401780ee06cc32a8131008e005a0f4c151007d074644280131159005e03b8017034618c40f480670c4e019c09789828347004c0088159876a20a2098c1a302b201dc207801706ae18c4564821f03ea04c410981ab013e000c00081d080ef0b8c03b40e78a2e04b43204077851601dc0da80e7034709ac00b40e780ee068c0da8047002e01dc18d80e703ea05e410081310a4a084a098c00d00220cea04fc131013e1f3a0d1c1a3051701dc18d85a6834701dc0da815982e2005a049c581034501de32a8159008e056403b8093045509ae2cc880f00121e720acc159019e01dc00b82038c86004c24a415980ee005c1c781590f32004c3ce4159801600344434077802e01dc1018159008e1ebc006838f1229056603b8047040601dc00b81590caa09a4498800d0f6d09a6001800104bf06a40e8421f8b36206400487b0840701dc023865500ee080c10f87db0126119a10fc077002e0034049826884271f6c004883c8407056403b8017000600040d381d1855219020bcc1790fe200443ca41798012003442940758c1601d40bc81d083eb07d43f780110f2507d6004800d10a107ae1d9884a82b319540ac4131801a04c20acc077008e039e07380170f9e04c6008878881cf005c006809f801220ca03bc017013e01dc47b80130016245413587ae80ef039c03b89090a4a241a03bc00b00ee03c413587b681e3000c00081a901e203dc31a83a680ef004c03b893081cf039c32a88f90022205a073c0130016003c48580cf0f09)) (q (ReplayFast.packedGroup 6 0xf0a068c1510d8d02de15080d080b7016c4b740b3880e02ca02dc05b006e101c01583cb010e02dc4d181a90e321c9427684eb03aa2bd42648160816f016c01b8151080e00ac059c48908960da421e829902e501ae20382f480b70ac44b78037064e050201bc2c3037a00dc238404d809a259a01bc2cb010e00dc0158597164a01341384037858606f423882cb1652021c02d8b24806b0c240cd8021000e12f4254855900e200d41268039006e041405b80b300d100d60cd8009000e12f403880df00d60414066851f00690a3e010861f00e20a3a122c97b055e25e20dec1bd01c2091400b8600848b06f412285a5057d0b7e4b3812f12c10afe15f82df081e0bd6591802a85bf139c0a042bf89ce2572122c1bd12e6038430e41bd802e06f4015895b12fa00ac00b8245133218c43074245802e0b44122899707722654100896d063a0cbc15e4245802e14944b641bd802e193c0de8597056206f420682a10272054415f824505860ec4329836909e60fb428441bd834204e415f81bd0a4a091216bc29906810af647f801711f50aee2938b0300d90aae004881e852f0a84010833c80b70a8402d42858696076c149404d85420084185804d0c45033e254852907d2033a08cc2a100420462134c86500e2200a133c3bb04d1089e0108087094a2c0c25885530a460a9c0aa836b04ce089c1f5808100dd09a61db880684c70a9c06f42598c8a151c212422184421762121cb510aea09fa119c4af0666140c3a1413583b604d4199401d80120072118c98d0a1a2642110c0e10b8d004e009800f10890866410828d1305025e04b87be8397003c0e542038026003c42941fb8212294a0b0c30b02c107be185830d103507960ed83fc83a30eec1db8ab883972c2c1fe41bb83b60bd20dcc02b1325056e1de802a827f2254097888e81bf005406f4137846206ea08cc3cd0ae6111a075c3af007503460f78396819f26944db850f1061025e004882480b70e5c026c2e9018500be185813e805700ac1e88097005e09a4125813702c60a7c026802b019e0554068805b02ba03ac1e98011023210ac40f8155089e0a7c16883570b62189418485370ad2104c0ec828506ea1214239834c823306e430d84b712ae0af44bc40eb810618e4184881f051215a206dc23d0ad103461ab85b10612125c28e83d91305033e1348873110a020c10183d2812f00bc1348137009a00ac0e8823305be04640ad815503a20a7c0ee81db047a1852017c02b009a04dc04b802f019e182402dc1550042113c14f82d10c720c2429b8ad50af22b0420981fb050a016a067c44f053e0b44443802102aa0d5c2d883090a6e2b542bc8ac1082607ec1ae805b8a3a036c315402f826e0134015829f005e0a7c18b81cb05ce0d14140852715960944130837b15862c0c18e805b012e0ed407581e502aa0c1c15d806d019e120c24080d10aaa14520f2c317082a0882075c0eb12d1072e02d83170396004420a822103ca1b940ed881e8397016c18b8097053e072c20a822103ca076c384405b853e086417383450502149c565861f0f321f2c02d87ba84330c5c20a82188397225c4bd89c1086a25a2017c96b1316221c0ed81cb005e133a10cc21904420a2416b865f0a4e098c1bd87cb0e9a1f22119c1d1082a1c240fbc08304b1074647c896b131611d44ac4189876a0a24414415b882a056a09bc2ab06690466439889703a211d44414107826e1382076c2a707f50136026802b07a1013601580d3009a00ac07688f912d6256418681a7031225fa076c3b5020e2402026c04d0056034a026c02b009a046419c81f712ae03b4144881e83ef00ac02681190672021c1da831712c20b7c076801104660d9440541e5854e0554121860d0a6d046619b8335009a191c08c802712b904664b787010e0600a425484a509ea2b0c4ae8153052e1d1c576849903ee06740b3811903ca13c219ac02b12fd0136015804d07a109e613c83c085bf0a7c19e404d809a0cec399833505bd0cf62b2823104190cee015804d0673221c0aa851913050136015897f13361efc006826311160a9c0268337810e25ba19ac005066e021c3dd881f066a221219bc7c1104e223419ac26300e20a9c0aa83a88657155c4c042eb8e661ef2017c34505cd00ae017802b133e139c448402b805e26a44ba899f0056021c4488021054220ac2df896305060544106831b05d615f2015c02f135200bc3e2801b010e267c4b1832b1122054418c831b05fa01b4276802a865700bc4cf82a111210b9e18e82e68643148c297853484eb184c3e4402f84ea00bc19043298616100a190c885068625ca147cb1f00d900be017828f06020c5e010802711050c0617c82490b5e091a147c02f12ba222c14885a50283269429289a281bf002419a402f81be266c4af829f02a600bc47f81a7052e115c27682610c0900be06f899b12be050404b80df12be266c3e0888d0602054c013829f05fa0c6427684f90aa2167c37b86cf07d600bc040863c828316fc14180ec81bf021c06f8275028209a4190831682830a7c043824b0282058c0ae828f068600840aa89611052180c18c805901d909d64ae824b133a20940a0888b02c6057409d85e881bf131c06f827486430c34201431791ea14f448040df851e0d0c4b08343053e055436389b7010e0c5c201830905fa) (q (ReplayFast.packedGroup 6 0x25620383050885024647883b311cd00de01b82f90a16091c1638141052a0dc409e8139012202a423580c9002e075414185a501c2025409f83b30fee216412c88d0817b03cc5384095806e0be409182470a160b1c0a0801700d609842d280e101d604f423580bd052a04e418483710ba202540488523032a02a458480c903c6081c10282150182050c07f81110216030c12781310766238a085c10b165a0e9c20c40cf819e285a0a0c617024504f61a9850b058e142c23584de824700dc07082f9024504e61a9827305f204f4124845302de0dc414a413185f20924141835304c20384273835911d5048e00e80170cea007404780c30bb1044e5118a9b0ffa29c449f8087061a048a083c01f04d201b418d865514ed03061f983f705920ab2049c01f00321e82035c01f020d00e6007806a806f00dc0748039018101ae04381db046500de01b82770b860074098806b02260eec33d8087022e2a6a01bc655003a024c1828327076e04fc01b88db01862a4201bc3b7006e030c09c40378f4a00dc459413f942e233454285251505024e32a801d0226176404980370cf504e63fe8037144504c61db801c8247069c01984fd0a62061420e83ac82030d2c0b5852d15ea090a068c3ab011100d6043800903c200d40e240c18caa030454888db017229da060c6550c2e030408081231446034446a4123817222cc3d28811010e0eac0b54101919a285c068c1db010e01d2060ca9f11d202e4542405b869609fa01fc1db0696061c27b805a807300e400e80d3007d02161d988d0807f0304042803f0202034404182ce82030ecc4a340858caa040430b80848183030414e4107804e176a060c65501820404042c3b311a2235c3d388b7004e021c042881282030ecc47940f3876629ca01cc039003902ee5508a730ffe218c0ab8262810b0024192403f87662ac201cc0bb0072054400f80d3010a2cac29281db007e0ecc0438aae81a70c142e181ad0ad6065c1df8199085102ee0e4803902a2007c05d8b2b03b600fc1d98087152503461d98a2c819f0ecc50d40bb8392021601c83b3154d00e605c8085019e195401c8a1504be29ea01cc0b9010a033c32a80d102a20d2c05d825f0cfa076c0b5875f0eba041c2968af5007102ee05c8085019e1954068811701750346547825f143d033e05c81c9019e072405c808502a20344178834b022e02ec33e81db02d6041c2968af50eb61d6401c40bb82a202ec3ee40d182a2195450f80d3127a069c0e1811f01a1034e06080d18ff202ac42e40b982a2007c1908b090966042c0a6857a810b02e406880850caa28542928a7a81a3072404280cf8caa053a042c655010a021c0a8891701761f74060c11f078902ee055883e817302e432a8a7c8173021c32a8a1e816b040c080812d02220f52055c00905a5025e11782da8127099c108408f8cf209ea035c1d1165101a610181dc80ab023c05a404d832202ea005c0e9001501160078122806f006c079401d803a223c01b8045111a03842244045803a07c400e8045111200ac026828b079600dc05c813e809b007444580370b8609842b58283003a225c0228889062e0d2c13f85271596094c1938894808b011400e81f0808b14fc01bc27b003b00740de80d3037a00dc00e8161131d0076022801d12ba258416f85970a1a258a022c01d006e256c022895d12d21ba41a5804d00aa255c0a381db01261ee400a856109560ccc24c84b10d96140c2bb8af30a5e051422d8b51015609fa02ac08712ad01361a584110ad60c144ab8283010e076c13f80550a562b8425d846f167e117421986a2808b011400ec01d006e01341188992809b00dc00e804d034a25b404389990df21bf420881510cfa076c58684f90a5a2bd44c68039810e0d2c363827f16a20d84151829b06be0cb411d8b3a803b007402681bd00e614fc1e8815700d200e415283cf020901a6158801f00d212bc25484f9094614a4068868880d301cc09c403992fe01cc098401d809a069400e89a512de01cc04380970cf90076026801d000601cc0a081710182076c2928b0d060a0d2c13a870d09ed007600f81bd00e6058400e80390ae212c4276852f02ce15241a58719138100e600f8087010a25ec3dd86f30dde207c0b3834b02a201c4297806b04b600e200ec073003e04e42b884b10952033c27c852f09460a6403481df01a209fc1a589b710620074484416792f625ac10d881e8273021c19587bb103e25cc0c480710271058629f804c82830aac3dd413982a2073a08bc34b06a9041e1e38b0c820b260c00687c2809b013416140d183120862026c655009901ae15d828080d31e1c14687c2807301c40a8801f097e133458484b3007201b403485fb0af6059c08b81ff020e0dfa026c601006f06f401b804d00d5014e32f823d00a501ae069802113360a84210405b82a2194a026c05b12ae016c01b80d100d604e4043802b079602e402640d180b625a44ab806b05420d2c140852b00b60abc01b84110d46021c1cb82e903b611ba035c95d00b700dc02d806b01a20914068897b05420d2c140852715962b0c16c8261059a04442cf40d18542021c068810502a21282082c2a113820e5c05b82e901862622068c0870542041406883b5016e26da068c0d11315041620282a1005602e417e84ed02a2167c1b4811107da) (ReplayFast.packedGroup 6 0x16c4794059877200fe01a806b007e280c41e8a0500e600d43ed88ad08ee02ac504403f80d600c401a803f14d62954520884f1186021c039867d00121fb201fc06b006200d402c88471092214c01f880e80b300c401a805914b217e445e8a3d0ca6007c197852500e613cc4948a570fd22c0c0ef8071053201b202cc035010e01bc0ed80750696061c29584f700b62c3409488b900b201cc2f184aa80eb22ec51d867d00e600243f3406f806a00c452888c7148a054403987f101562982035c031006a01ac5358a0d14aa293452e8285109d01ae01a81ed006a07ac01a8031004e0ecc5298a4914c2021c1a581db06ce061c243852b0956016402d4051823e0122027c2fb07b500c601881a1009e01ac018803500a200de00b803680d700d4018801700a2290400b80bc809f00c402880310c7201ac0188017006a013404e83090456084c042804f05420c741d9862f14bd01ae0f380bb0365014620782fb00fe2c4c0d680fb08c60ec2018c051006200d42c34061806a085a028c0510062014e01a83b5042e22cc0cb80b480a301440188073006a1f6c00c805280a301840188035141201443378a0e80a300c401a8051042d018601880351409013601a8a0308ee009c026405388ee013634a8216806300c40358035009a014c0378147076a1634030886511b6200c0d2800501162aa2037c06b00a6013401a8a57006a01340fd406b80d601342cb858b003e01bc34a858c80d701340298031006a294c42481470fd20024104892903be0b5c45e4053809a014c1da8a9080a700d4523404d80a600c4035804d006a021c0a38061876a01d4040801100c212940d28ac301421c6411540759022097c4344061876a004405c817f1569014e018806b009a051c0438053010e00d42cb8061035608240a8859880c3127c10f84af076a02244a440538816077c2b6832305822cc42cb825d087e10ec22083bf0336070c0a981e6809b00c4035808700c2051c03a8035009a014a03ac1470b2e014e01a85e3006a014c0424061806a00c40358147010e018403a804d834a013203ac0350bc600d4029804c80c30c5420581df0ada0c8c2cb839300c22d0404e8445077e138a035c031006a01ac03a885f0022021c0468a9d03d22352046c0470b2e1ff405f8a9880eb00d401883b500d7292442380470fce01d445d40638032073202bc0110939014e01a809d0d2900c601a803100a206b40888b13025a014c02b83d50e5d015e04888b880a306b408d811f032e101c0c885890896014417f822d0846122402b843d0362026c1c1816880a700c40d6811f00d60444589812d006a018c04680a9015a0e9c274805309ea15ec2c540ad87aa0ed447340a987aa043a046c3cb080e122422580b3087e10f40a4831302e605f41564063806206b408f811b02222c4c0968197032200d4028806307aa02a2031c3d500c6014c47680bb11b1018e04688ba80a706dc11a862080a3101c2c4844b05fe108c02b848b087e10f40bd8278806300d40188052806f01443904031806216340314031806e018c0138031015a02861dc80a0815b06dc17984fe80c700dc01a80ad006a021c018802703f206a40db830b05e6148c29c85670cc2095416e8439086e0cc415c837306b6124c20b874516750136115825f03f100c602681910062088c2008062809b122420583cb0382038c08140318322081402680dd006203fa05fc019001a1a3205ec03500a102ee013829f01121484296813704a102e6008868c815b196c5294091947a02fc521408d813a230445e81151189021611580d902a206aa01bc035042600dc029c0510e422902028c3b9076628fa01bc0370456013c1da8aab010e0a5c11b8052809f298c2868a5c806f009c11583b90766296c529822705ee0214028884a806b00dc148804f006a00dc0338655131a2644046812f132a265c18285c30ad61c441398398811b00dc03385fe811701c4042c15101120a9415a404f8caa013c01b8095006a033a040c01f00321e92027c655009d01d609d873e809f013c01b8095006a02f403a81a9010217ec12f84ed09d2000c04384c50a5a13d442a828d14ed020604288cc80eb2a2c1d98a8280df054c331404f809e00d401b85970c2e00dc04a865500de1a0453f406f80d6054c04484cb00de23343fa826510ad01be2868084809f00dc04a80350caa02f201ac03700ce007404a8035009e00dc033801d012a11a2027c03700ce007404a8035017200dc033801d012a2cb201ac03700ea00d4033801d01aa071c048403582a200d41ee8075006e019c00e8617009e02041508107076607f408e886e809f054401381c7010e02d417682a105fa0c6c061831909da13e4036806f05d2022c2fd857b019a188c0cd804f015a07ba01ac075006e019c00e861702a200dc01a808105420c8408384b30a1a04742d94035804e071c01a82fd09f202242d94075806e019c00e86170b2e01d404680a991a6236c29e88dc811b021c013808d076620443d280d111c5023601388130f4e03444754075849600dc033801d0b2e058c0ae8b310856185c0a8807501020a8408383b30a1a07f4435408195260ecc548407582a202d401b8027010e01d40ea803505420c6c06181ab00de02340668081019211943164035810e009c12580bb07661ff442f80350225)))) (q (q (ReplayFast.packedGroup 6 0xec0ba8003002e021201dc08d00760424021c01705a2032401a897c8077048c01d8151006a029400e403b807601fc0218083006a0bac1de804d006a001403383bb077a022c3c687ed02660bec07982250fdd01fe01d8083006a0074050807f03ee01841de83bb024217840378a6880ff001403f820101220d14184811300aa136c20a887e807700ec00e409185f601fc0628540807700ec056804103b6016c2d6834500fe017a021c043024500ee207803b01ad010e00e804300ce13a427a80910255048e00e80af8776014c07080d68117024409584f31586005c0578123015e024409584f3158601042c8812101c2168c120808a82471fe44cc8043008102be00180408123076c02081db0306001400b8003024203840578091077a04540e9841514cd04860018120815f000c0ed80af0243045c08ec3b9077a26fa08bc003006a0872057c00303b6001407080af131617ac0998852815f013c0464055809e038400b80550c9e0ef40708055002e16ea02ac0e1003a045c05780550bca029208bc025004e0f82057c01d022e03841de811b01c2047403380ae823b12ac570811d076e24ac53081a7167d0476020813513ad046e01e89c2822f045c027801c822f038408b80830bdd045e07085f08197038402780ca822b25fc0338a508197032c1584113815a00f404181f4809f0694027411181c20292087c3bd00e1043601a864e821700d43424109802e0882021c0190085041e2cb8040820701ec4e841018166014a07fc29f088e15cc1f140fd93b20ed44f840fb89ce016a020c7170082277a079c1bf007903ae217803c81d319f401e40e7865e00f2072c475007902ae00180aa808b011401e404181ca025402040e593ee0edc4b440e3876627d206ec3b7106d036606089c881ab03d428b407d80fa095a01bc067001600dc49e893901c2045c49a40d3804e03c2068c00b01e224ea031c0630079033e070805e819b0ecc4f040c992be005c4ad406582da27d202ec05d024e019402d40b581c202d2063c01b053e0c7a061c9eb01830ecc04a8052817f0ecc4f540bd80a601de1dc8076816b0ecc029405980be035c074812080a70b1402c801713ca014c056405980b2259430b89ef016a1f5c32a89e5003602f450089f3107606ec4e640bd93de27cc05b89f90b2e27fc33780ac817720ec004801b016e27e405d81a113dd02ee05b89f90b2e27fc05a82e48173005c08440b7815a27cc286805a816b021c4e640b3877609f2056c0ad016502ae4f382d513ce025405540b393d20ecc4f340ad815a0c444ae40ad812a0bba055c3b313d101ee1da89e080c7021c024405b80b6018c03d801d012b025406940a9845600d4453408f81c2023a031c0631145028600180670039026e00d82e4812700d442940918056266202dc19f1145007e048801f00b50246001808d877a0072045c0350fe1022601a8932810b27841d989e480eb021c0804071800625f40338a4480df149401e406d835e2432031c3b3114d017e1dd8059876e27ca02bc3b713c1014e07084e7114d013601a87b0807b00f41de80030b4200f2024c5e50ba500f601f8003007900fe01a85ee807b00d44b54037804e158a018c0270ba9000e01a8003007a05d410b4003809a00dc0018031006a231c0ed803f00a221da001c035006202d408f804900b2000c02f404d80a600f402b8175006200d4026406185ce0c7406380e480af014401b404d845603641978056807f020c0734037806e00f400b804d006a00c401e804f045600d401b8031007a013c030803f0a4a07e2030c035006e00c401e804f081a054401f81db065e063c06c819b063a0b9c220834507c9013e17d8b13035a01fc027840901f607cc1d24037807a05d401e8035006e018401a828707720ed411582a102a20a3c4334061806a084a02fc0350316065c21380d880b3016401181a7059e190415488c680b324cc0ac8876807f29ac1d98a60807b00fc01e8059162604b41da81ad02220f5446d4059962604b40d68111006a0f5445e403d80b200fc0cb8b13025a00f402f8053007e065c01a8b13025a016401e805f035a04441ea88ac80bf0d2c208803503b6021c10781290a2e13e427b81a90a5a2bd425d828106c22d4422c82b706f20ba41af8239065a16243a48b3a807b00c401a803d04d6284201ec031007e065c308803502f206b40888059162604b41ea80610f5620541448087035a0444589812d07aa00c400c8063066612bc00386950a5e07640eb84ed0982052c2ae810d00be0d1c0ce86d900790186018805b806a231a02cc03f162604b4018805914422a5c0ed812909e62b0c0d68111032e00c430887fb00320e9c11f8a9480b300fc0d68111162604b40cb8031006a184402c805b07aa22c4170812d03b6021c030406b804e00643f9406181260cca02dc1970c2200d40188b13025a1cec02cc847140a29443f381db010e0064004833280af0ee42ca403f80c200fc02b80590b1a00c4043806b00b621c442c834b00e61e4400c800d0a91016e01880110512021c02d88f300da15c407e405b810e19f402d88d10a5e01cc03187a680db2a344798953003e07a41068699157901ae0438031154e218c008867d11ad015e01f858d0062016401f80870366015c43880b71025015e01880870022015c14482970a5e) (ReplayFast.packedGroup 6 0x63401380230032004c039878504161e42004c0050002000c0038087008a0024006800f004e008c00983bd006a01cc3d8820b0fd9003e00280010006003c0438233030203bc114400d800200140018007010e04cc19f801f000a000c000800f0266021c092400987760002003c0a10005001601e8003800a000600e800701560024009800300b6185c0008015001a014c1d9801b0052005a00dc01d000600345974017803a001c05580030fa620dc06389f0802b001c00b801c801b007404a80068003000400980098caa001a000c007003a002430b800080130044001809500a602fc04380208003001c01a8001098e002400689670022257c0178006800300440008009001a001c00180c30006092c00a800305ca1f6400180a70082069407180ba801b0044003803d00350026003800d006a1ee4004881c801b000c0128003001200b2000c011000e00ac001800d0186000c000802581821f4a000c001000600240188095004900c60018839065202aa016c0c1106d008600180d8801b0044001800d0037271c3e6809b139d0036001824b001a00561ce805a801b000c04a8053001a0b9401889fa801b004400180be800f0074055800d0236003400e800313ae001c04f8003076600b2003c01d0006003405e800313ae0054009801100062754043801b106604ec28084af000e083427c84c100b9006e001801b0c0e1f3a00ac00313ae0054008800313be11440ed82931065005600189d7080e02e44ee844b04de09b4181807c801b007400183b900a60ed4056800d00421c5c4e48b130022000c4f58087025a016c00182970026069402389f10fa60054333402180062c4c096802103b62722010c01113d60d2c04b820e801b000c1dc8053076a003400186070fa5002e00885f6800b001405682b300b2002a002c0ad000a00440bb400581ba004c1de8021000a021c4e1805b0542108402f4021804200cc159800f03960edc0ed83bb0082014c20380d70fa62c8c051802f13e900ce159800f0036072c1db81db077601040298407164627c4018c22700b5004e019803b00660434008803700ce00f4018801314ea01ac01c8a6e806300d40878037007a00d401f8087008a07940ed8479077a13e40e5819b0fca2bd401883a1016100fe00884548077015c4ad4037906a00d4019857f104500ce001807b13a203044f040138066040c00880330006007422a803d000600740198087077a000c00e8071002622e2019c617003a00d402b402d823e06b4029402980ea041a00bc035018600460088017077604440544017802e0044014803c802f02bc008c01d000602b400e800301060044027805300b6005c27380cc804b038c029401180660044012802b007e00cc012802b00220aca012c003006600444e481b5006600440018025139203840164033802e00cc4f18003021206e2019c017006600dc001810913220ed4021403781c2005c08140338066000c00b81090e46010a019c01713c200b61d980b6804b00f44e540138bca03a2008c01100da004a010c02100b5004e00880ad0076004c184805b01b60f32009c011045e080405e40118022004c015803b004a00b4047879d013a0592016c01300560094014c03b0091009602d80210022004c015803b015a033c2c08119006610240294011802600ac00880cf0022016c0108013005600ec04e815f106500460098035005600ec06980110076018446285df10a1004e008805100260a44001803b008205ac29084cb00b60f9c01283ab107200841538155005a01e2012c1db0faa03b42d287d88027000c3e789d90076016c04e82a701be20ca008c0130022005c4f083b5016a2742009c0370046069c00180110076004c25780eb0a062cfc01283df0772010a012c003002e0094033899500aa06e2012c017151a015454440138006005c0d180350026010a008c03700220094001801d077600a407380a880530ef40338116804b000c02a802b006e069c012803b0052015401b803b0096019c070800300d1012e03385d301d623ba014c1db01aa1b2a008c01100a602cc008805300520ecc05e804b0fa500ce1dd8065005500460568037004a00ec070840900aa01dc01280e1015a021401280ad082a004441c4029806e009401d804d00520154019807f01c20034042c41513b101fe01280e1081201de07f80fc8067000c07c802a805300dc02680290006014c01b8025076600cc03b8003060227c2032c3b3000600ec053804107a627c2019c00300a60ecc01b803b0342010403f816b0a420be42d280648053040407c808507720ecc01581a7005200ec04481a1022e2cfc27e8033061e26d42d281048113069c012803b0d96129408b81930065021607c802b034e009401d8035130e068400686cb0239013605580ad009a042c171803512fd013601b80e1019600ac1de811501ca292a01bc037015623f41dd83bd009a2502036c00302b501360708926806f00dc00186b3006e000c48580e1013100de026803707720ef401580551209013601b803b009a23d4067890a809b009c02680670112076c11980f501ee0cfa026c03511f100de026806d0856005c01d82d100060af41dd80d1006e0ef4018404d802e24ec49b83b50b4a249201dc04d0076020e0ba807f800602f2026c03b0006013407d80aa809b)) (q (ReplayFast.packedGroup 2 0x1cc009400b877a0002004c0010012002c01a80028013000c0008009001a009c011801900260ef40398785095a1e32006c00500020034043800f03b60cfc07a8232801f000c0008007077a0024049400d800200140038003001200341de800f03b6024a007c0050002021c07b8232801b001c00280030002) (q (ReplayFast.packedGroup 1 0xd4001800b0022001c002800d00020024078808714b201bc45e4009801600440048003000223140318a56801b0004001800d076e0202006c003004e) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18951 : (runProg 6 (evenMask 217) (s18951,get4 s18951 0) p18951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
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
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h69 h74 h77 h83 h85 h89 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s18951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6862 u101 101),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1580 32),(R Z7631 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u116 Z2873 116),Z5422⟩,⟨⟨(R Z405 u70 70),(R Z7065 u71 71),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7788 u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3225,Z5974⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z7315 u118 118),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z2179,Z3559,(R Z6369 u101 101)⟩,⟨⟨Z1255,Z7524,Z1255,Z1255⟩,(R u48 Z2411 48),Z3880,(R Z6688 u118 118)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6949 u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 Z1652 96),(R (R Z7705 u89 89) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2993 u114 114),Z5540⟩,⟨⟨Z525,(R (R Z7100 u71 71) u83 83),Z525,Z525⟩,⟨Z1990,(R Z7812 u101 101),Z1990,Z1990⟩,(R u112 (R u96 Z3310 96) 112),(R (R Z6058 u70 70) u89 89)⟩,⟨⟨(R Z1036 u83 83),(R Z7351 u89 89),(R Z1036 u83 83),(R Z1036 u83 83)⟩,Z2234,Z3649,(R (R Z6432 u83 83) u118 118)⟩,⟨⟨Z1369,(R Z7543 u101 101),Z1369,Z1369⟩,(R u112 Z2480 112),Z4775,(R (R Z6740 u71 71) u101 101)⟩⟩,⟨⟨⟨Z187,(R (R (R Z6984 u70 70) u89 89) u101 101),Z187,Z187⟩,⟨Z1749,Z7738,Z1749,Z1749⟩,(R Z3051 u115 115),Z5692⟩,⟨⟨Z616,(R Z7133 u71 71),Z616,Z616⟩,(R u112 Z2061 112),Z3372,(R Z6129 u71 71)⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u118 118),(R Z7374 u101 101),(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,(R u112 Z2280 112),Z3741,(R Z6550 u118 118)⟩,⟨⟨(R u32 Z1424 32),Z7566,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4900,Z6799⟩⟩,⟨⟨⟨Z308,(R (R Z7012 u70 70) u101 101),Z308,Z308⟩,⟨Z1818,(R Z7762 u118 118),Z1818,Z1818⟩,Z3133,Z5815⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7156 u71 71),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R Z2131 u73 73) u97 97),Z3465,(R Z6274 u118 118)⟩,⟨⟨(R (R Z1199 u71 71) u83 83),(R (R Z7496 u83 83) u118 118),(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,(R u48 Z2360 48),Z3854,(R Z6602 u101 101)⟩,⟨⟨(R u77 Z1508 77),(R (R Z7600 u83 83) u118 118),(R u77 Z1508 77),(R u77 Z1508 77)⟩,Z2796,Z5106,(R (R Z6834 u89 89) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6876 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1603 96),(R (R Z7692 u89 89) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2927 113),Z5430⟩,⟨⟨(R u74 Z498 74),(R Z7086 u71 71),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1931,Z7793,Z1931,Z1931⟩,Z3248,Z5994⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7319,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2189,Z3589,(R Z6382 u118 118)⟩,⟨⟨(R (R Z1280 u17 17) u57 57),Z7529,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u112 Z2433 112),Z3886,(R (R Z6718 u70 70) u83 83)⟩⟩,⟨⟨⟨Z141,(R (R Z6954 u70 70) u118 118),Z141,Z141⟩,⟨(R u96 Z1656 96),(R (R Z7711 u89 89) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2998 u114 114),Z5563⟩,⟨⟨Z545,(R (R Z7105 u71 71) u83 83),Z545,Z545⟩,⟨Z2009,(R Z7823 u118 118),Z2009,Z2009⟩,Z3321,(R Z6066 u70 70)⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z7355,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,Z2238,Z3665,(R Z6496 u89 89)⟩,⟨⟨Z1375,Z7548,Z1375,Z1375⟩,(R u112 Z2484 112),Z4804,(R Z6746 u71 71)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6994 u70 70),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7743 u101 101) u118 118),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R Z3078 u52 52),Z5704⟩,⟨⟨(R u77 (R Z667 u73 73) 77),(R (R Z7137 u71 71) u101 101),(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,(R u112 Z2070 112),Z3385,(R Z6134 u71 71)⟩,⟨⟨Z1148,(R Z7388 u118 118),Z1148,Z1148⟩,Z2306,Z3820,Z6561⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7583 u83 83) u89 89) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u116 (R Z2680 u114 114) 116),Z4915,Z6804⟩⟩,⟨⟨⟨(R Z321 u5 5),(R (R Z7029 u70 70) u118 118),(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u116 Z1847 116),Z7766,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3153,Z5846⟩,⟨⟨Z883,(R (R Z7166 u71 71) u118 118),Z883,Z883⟩,Z2136,Z3501,(R Z6349 u83 83)⟩,⟨⟨(R u32 Z1218 32),(R Z7500 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2377 112),Z3859,(R Z6624 u101 101)⟩,⟨⟨(R u32 Z1535 32),(R (R Z7609 u83 83) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2810 u51 51) u53 53),Z5164,Z6841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z6896 u70 70) u71 71) u118 118),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1642 32),(R Z7696 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2946,Z5480⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z7091 u71 71),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R Z7798 u101 101) u118 118),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z3264,Z6020⟩,⟨⟨Z989,(R Z7328 u83 83),Z989,Z989⟩,Z2217,Z3614,(R Z6409 u83 83)⟩,⟨⟨(R u74 Z1347 74),(R Z7534 u118 118),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2471 48),Z4745,(R Z6728 u70 70)⟩⟩,⟨⟨⟨Z158,(R Z6958 u70 70),Z158,Z158⟩,⟨(R u50 Z1724 50),(R (R Z7724 u89 89) u118 118),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z3009,Z5586⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z7120 u71 71) u89 89) u101 101),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z2027 u71 71) u101 101),Z7831,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,Z3327,(R (R Z6084 u70 70) u118 118)⟩,⟨⟨(R u21 Z1100 21),Z7360,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u48 Z2253 48),Z3699,(R Z6506 u89 89)⟩,⟨⟨Z1405,(R Z7557 u118 118),Z1405,Z1405⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z4817,Z6769⟩⟩,⟨⟨⟨Z260,(R Z6999 u70 70),Z260,Z260⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7747 u101 101),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,Z3108,Z5723⟩,⟨⟨(R Z747 u13 13),(R Z7142 u71 71),(R Z747 u13 13),(R Z747 u13 13)⟩,Z2083,Z3433,(R Z6142 u71 71)⟩,⟨⟨(R u21 Z1160 21),Z7395,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u77 Z2328 77),Z3824,(R Z6572 u101 101)⟩,⟨⟨(R u96 Z1457 96),(R Z7588 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u50 Z2747 50),Z5056,(R Z6809 u83 83)⟩⟩,⟨⟨⟨Z354,(R Z7035 u70 70),Z354,Z354⟩,⟨(R u116 Z1854 116),(R (R Z7771 u101 101) u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3163,Z5870⟩,⟨⟨(R u50 Z899 50),(R Z7170 u71 71),(R u50 Z899 50),(R u50 Z899 50)⟩,Z2167,Z3510,(R Z6358 u89 89)⟩,⟨⟨(R u96 Z1232 96),(R Z7515 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2389 112),Z3868,Z6638⟩,⟨⟨(R u96 Z1558 96),(R (R Z7623 u83 83) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2834 u115 115),Z5214,Z6847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6922 u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1647 96),(R Z7701 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u50 Z2964 50),Z5508⟩,⟨⟨Z513,(R (R (R Z7096 u71 71) u83 83) u89 89),Z513,Z513⟩,⟨Z1977,(R (R Z7808 u101 101) u118 118),Z1977,Z1977⟩,(R u48 (R u32 Z3284 32) 48),(R Z6040 u70 70)⟩,⟨⟨(R Z1015 u52 52),(R (R Z7345 u89 89) u101 101),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2229,Z3618,(R Z6416 u83 83)⟩,⟨⟨(R Z1355 u89 89),Z7538,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2476 112),Z4760,(R Z6734 u71 71)⟩⟩,⟨⟨⟨Z164,(R (R Z6967 u70 70) u83 83),Z164,Z164⟩,⟨(R u50 Z1729 50),(R Z7728 u89 89),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R (R Z3025 u51 51) u57 57),Z5658⟩,⟨⟨(R Z588 u10 10),(R Z7128 u71 71),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u48 Z2035 48),(R Z7847 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3337,(R Z6114 u71 71)⟩,⟨⟨(R u21 Z1104 21),Z7367,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u112 Z2269 112),Z3706,(R Z6522 u89 89)⟩,⟨⟨(R (R Z1410 u83 83) u89 89),Z7561,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u50 (R u49 Z2530 49) 50),Z4860,(R Z6793 u83 83)⟩⟩,⟨⟨⟨Z266,(R Z7006 u70 70),Z266,Z266⟩,⟨(R (R Z1812 u97 97) u115 115),Z7753,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z3127 u53 53) u57 57),Z5785⟩,⟨⟨Z777,(R (R Z7150 u71 71) u101 101),Z777,Z777⟩,(R (R Z2107 u33 33) u57 57),Z3454,(R Z6167 u71 71)⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R Z7491 u83 83),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,(R Z2342 u101 101),Z3829,Z6589⟩,⟨⟨(R u21 Z1477 21),(R Z7593 u83 83),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u50 Z2753 50),Z5067,(R Z6816 u83 83)⟩⟩,⟨⟨⟨Z360,(R (R Z7060 u71 71) u101 101),Z360,Z360⟩,⟨Z1866,Z7779,Z1866,Z1866⟩,(R Z3208 u118 118),(R Z5934 u118 118)⟩,⟨⟨(R Z904 u17 17),Z7310,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u74 Z2171 74),Z3524,Z6365⟩,⟨⟨(R u96 Z1242 96),(R Z7520 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2406 48),Z3872,(R Z6676 u118 118)⟩,⟨⟨(R u32 Z1575 32),(R Z7627 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2840,Z5309,Z6855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6864 u118 118),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z1599 96),(R Z7688 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2890 u118 118),Z5423⟩,⟨⟨(R u1 Z420 1),(R (R Z7082 u71 71) u83 83),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1924,(R Z7789 u118 118),Z1924,Z1924⟩,Z3226,(R Z5986 u89 89)⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z7316,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u74 Z2181 74),Z3560,(R Z6371 u101 101)⟩,⟨⟨Z1266,(R Z7526 u118 118),Z1266,Z1266⟩,(R u112 Z2428 112),Z3881,(R (R Z6713 u70 70) u71 71)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6950 u70 70),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1653 96),(R (R (R Z7707 u89 89) u101 101) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z2994 u114 114),Z5543⟩,⟨⟨Z531,(R (R (R Z7102 u71 71) u83 83) u118 118),Z531,Z531⟩,⟨Z1992,(R Z7813 u101 101),Z1992,Z1992⟩,Z3317,(R (R Z6060 u70 70) u89 89)⟩,⟨⟨(R u21 Z1044 21),(R Z7352 u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2235,Z3651,(R Z6436 u83 83)⟩,⟨⟨Z1371,(R Z7544 u101 101),Z1371,Z1371⟩,(R u112 Z2481 112),Z4778,(R Z6741 u71 71)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6989 u70 70) u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1759 u97 97) u114 114),Z7739,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z3052,Z5697⟩,⟨⟨(R u77 (R u69 Z646 69) 77),(R Z7134 u71 71),(R u77 (R u69 Z646 69) 77),(R u77 (R u69 Z646 69) 77)⟩,(R u112 Z2064 112),Z3375,(R Z6130 u71 71)⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z7375 u101 101),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,(R u112 Z2287 112),Z3756,(R Z6552 u118 118)⟩,⟨⟨(R u32 Z1426 32),(R (R Z7578 u83 83) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4903,(R Z6801 u118 118)⟩⟩,⟨⟨⟨Z309,(R (R Z7013 u70 70) u101 101),Z309,Z309⟩,⟨Z1822,Z7763,Z1822,Z1822⟩,Z3139,Z5816⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7163 u71 71) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z2133 u73 73) u97 97),Z3467,Z6282⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R Z7497 u83 83),(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,(R u48 Z2364 48),Z3855,(R Z6604 u101 101)⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z7601 u83 83),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2797,Z5107,(R Z6836 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6887 u70 70) u71 71),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1605 96),(R Z7693 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2930 113),Z5453⟩,⟨⟨(R u74 Z501 74),(R (R Z7087 u71 71) u101 101),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1933,Z7794,Z1933,Z1933⟩,Z3250,Z6002⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z7322 u83 83),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,Z2203,Z3591,(R Z6384 u118 118)⟩,⟨⟨Z1307,Z7530,Z1307,Z1307⟩,(R u112 Z2435 112),Z4733,(R (R Z6720 u70 70) u89 89)⟩⟩,⟨⟨⟨Z153,(R Z6955 u70 70),Z153,Z153⟩,⟨(R u96 Z1657 96),(R (R Z7713 u89 89) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2999,Z5564⟩,⟨⟨Z548,(R (R Z7106 u71 71) u83 83),Z548,Z548⟩,⟨Z2020,(R Z7824 u118 118),Z2020,Z2020⟩,Z3323,(R (R Z6070 u70 70) u101 101)⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z7357 u118 118),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,Z2240,Z3666,(R Z6498 u89 89)⟩,⟨⟨Z1376,Z7549,Z1376,Z1376⟩,(R u112 Z2485 112),Z4805,(R Z6747 u71 71)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z6996 u70 70) u118 118),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1765,(R Z7744 u101 101),Z1765,Z1765⟩,(R u116 Z3080 116),Z5706⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R Z7138 u71 71),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(R u112 Z2071 112),Z3388,(R Z6136 u71 71)⟩,⟨⟨(R u21 Z1149 21),(R Z7389 u118 118),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2312,Z3821,Z6564⟩,⟨⟨(R u96 Z1445 96),(R (R Z7584 u83 83) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2718 113),Z4957,Z6805⟩⟩,⟨⟨⟨(R Z322 u5 5),(R Z7031 u70 70),(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1848,Z7767,Z1848,Z1848⟩,Z3156,Z5849⟩,⟨⟨Z895,(R Z7167 u71 71),Z895,Z895⟩,Z2144,Z3503,(R Z6350 u83 83)⟩,⟨⟨(R u32 Z1219 32),(R Z7512 u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2385 112),Z3860,(R Z6628 u101 101)⟩,⟨⟨(R u96 Z1546 96),(R (R Z7613 u83 83) u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2813 u51 51) u53 53),Z5189,Z6844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6898 u70 70) u71 71),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1644 96),(R (R Z7697 u89 89) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2958,Z5484⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z7092 u71 71),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z7800 u101 101),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,(R u48 (R u32 Z3274 32) 48),(R (R Z6030 u70 70) u71 71)⟩,⟨⟨Z991,(R Z7329 u83 83),Z991,Z991⟩,Z2223,Z3615,(R Z6410 u83 83)⟩,⟨⟨Z1348,Z7535,Z1348,Z1348⟩,(R u112 Z2472 112),Z4751,(R Z6729 u70 70)⟩⟩,⟨⟨⟨Z161,(R (R Z6961 u70 70) u83 83),Z161,Z161⟩,⟨Z1725,(R (R Z7725 u89 89) u118 118),Z1725,Z1725⟩,Z3018,Z5597⟩,⟨⟨(R Z563 u67 67),(R (R (R Z7123 u71 71) u89 89) u118 118),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z2028 u71 71),(R Z7843 u118 118),(R Z2028 u71 71),(R Z2028 u71 71)⟩,Z3328,(R Z6088 u70 70)⟩,⟨⟨(R u21 Z1101 21),Z7361,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u48 Z2254 48),Z3701,(R Z6508 u89 89)⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z7558 u118 118),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u50 (R u49 Z2527 49) 50),Z4818,Z6770⟩⟩,⟨⟨⟨Z261,(R Z7000 u70 70),Z261,Z261⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z7749 u118 118),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,Z3109,Z5733⟩,⟨⟨(R Z748 u13 13),(R (R Z7145 u71 71) u101 101),(R Z748 u13 13),(R Z748 u13 13)⟩,Z2096,Z3434,(R (R Z6150 u71 71) u118 118)⟩,⟨⟨(R u21 Z1161 21),Z7396,(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2333,Z3825,Z6574⟩,⟨⟨(R u96 Z1458 96),(R (R Z7589 u83 83) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2748,Z5058,(R (R Z6813 u83 83) u118 118)⟩⟩,⟨⟨⟨Z356,(R Z7054 u71 71),Z356,Z356⟩,⟨(R u116 Z1856 116),(R Z7773 u101 101),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z3184,Z5871⟩,⟨⟨(R u50 Z901 50),(R Z7171 u71 71),(R u50 Z901 50),(R u50 Z901 50)⟩,Z2168,Z3519,(R Z6359 u89 89)⟩,⟨⟨(R u96 Z1236 96),(R (R Z7517 u89 89) u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2403 48),Z3869,Z6642⟩,⟨⟨(R u96 Z1559 96),(R (R Z7624 u83 83) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2835 u115 115),Z5225,(R Z6848 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z6930 u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1649 96),(R Z7702 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2965,Z5524⟩,⟨⟨Z518,(R (R Z7097 u71 71) u83 83),Z518,Z518⟩,⟨Z1981,(R (R Z7809 u101 101) u118 118),Z1981,Z1981⟩,(R u112 (R u96 Z3300 96) 112),(R Z6046 u70 70)⟩,⟨⟨(R u116 Z1028 116),(R (R Z7348 u89 89) u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2230,Z3644,(R (R Z6420 u83 83) u101 101)⟩,⟨⟨Z1360,(R Z7539 u101 101),Z1360,Z1360⟩,(R u112 Z2477 112),Z4762,(R (R Z6735 u71 71) u83 83)⟩⟩,⟨⟨⟨Z184,(R (R Z6968 u70 70) u83 83),Z184,Z184⟩,⟨Z1730,(R Z7733 u101 101),Z1730,Z1730⟩,(R Z3046 u115 115),Z5661⟩,⟨⟨Z590,(R (R Z7129 u71 71) u101 101),Z590,Z590⟩,⟨(R u48 Z2044 48),(R Z7848 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3339,(R (R Z6118 u71 71) u83 83)⟩,⟨⟨(R u21 Z1105 21),Z7368,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u112 Z2273 112),Z3708,(R Z6528 u89 89)⟩,⟨⟨(R (R Z1412 u83 83) u89 89),Z7562,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u50 (R u49 Z2531 49) 50),Z4868,(R Z6795 u89 89)⟩⟩,⟨⟨⟨Z267,(R Z7007 u70 70),Z267,Z267⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7759 u118 118),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R Z3130 u53 53) u57 57),Z5801⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7153 u71 71) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z2108 u33 33) u57 57),Z3456,(R Z6242 u83 83)⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7492 u83 83),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u48 Z2349 48),Z3830,Z6591⟩,⟨⟨(R u21 Z1484 21),(R Z7594 u83 83),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2754,Z5092,(R Z6829 u89 89)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),(R Z7061 u71 71),(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1873,Z7780,Z1873,Z1873⟩,(R Z3210 u118 118),(R Z5954 u70 70)⟩,⟨⟨Z920,Z7311,Z920,Z920⟩,(R u74 Z2172 74),Z3525,Z6366⟩,⟨⟨(R u96 Z1244 96),(R Z7521 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2408 48),Z3874,(R Z6678 u118 118)⟩,⟨⟨(R u32 Z1576 32),(R Z7628 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2865 u52 52),Z5362,(R Z6856 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6865,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z1600 96),(R (R Z7689 u89 89) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2921 113),Z5427⟩,⟨⟨(R u1 Z421 1),(R (R Z7084 u71 71) u89 89),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1929,(R Z7790 u118 118),Z1929,Z1929⟩,Z3234,Z5990⟩,⟨⟨Z941,Z7317,Z941,Z941⟩,(R u74 Z2182 74),Z3561,Z6374⟩,⟨⟨(R (R Z1278 u17 17) u57 57),Z7527,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u112 Z2429 112),Z3883,(R Z6715 u70 70)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6951 u70 70) u101 101),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1654 96),(R (R Z7708 u89 89) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2996 u114 114),Z5561⟩,⟨⟨Z536,(R (R Z7103 u71 71) u83 83),Z536,Z536⟩,⟨Z1993,(R Z7815 u101 101),Z1993,Z1993⟩,Z3319,(R Z6062 u70 70)⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z7353,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,Z2236,Z3661,(R Z6444 u83 83)⟩,⟨⟨Z1373,(R Z7545 u101 101),Z1373,Z1373⟩,(R u112 Z2482 112),Z4799,(R (R Z6743 u71 71) u118 118)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6992 u70 70),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7740,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z3075,Z5699⟩,⟨⟨(R u77 (R u69 Z653 69) 77),(R Z7135 u71 71),(R u77 (R u69 Z653 69) 77),(R u77 (R u69 Z653 69) 77)⟩,(R u112 Z2065 112),Z3378,(R Z6131 u71 71)⟩,⟨⟨(R (R (R Z1146 u70 70) u85 85) u118 118),(R Z7376 u101 101),(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,Z2295,Z3759,Z6557⟩,⟨⟨(R u32 Z1431 32),(R (R Z7579 u83 83) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4906,Z6802⟩⟩,⟨⟨⟨Z310,(R (R Z7017 u70 70) u118 118),Z310,Z310⟩,⟨Z1845,Z7764,Z1845,Z1845⟩,Z3145,Z5837⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7164 u71 71) u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R Z2134 u73 73) u97 97),Z3495,Z6284⟩,⟨⟨(R u32 Z1203 32),(R Z7498 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2375 112),Z3856,(R (R Z6612 u101 101) u118 118)⟩,⟨⟨(R u32 Z1521 32),(R Z7602 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2807,Z5132,Z6839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z6888 u70 70) u71 71) u83 83),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1628 32),(R Z7694 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2933 113),Z5464⟩,⟨⟨(R u74 Z504 74),(R Z7088 u71 71),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1934,Z7795,Z1934,Z1934⟩,Z3252,(R Z6012 u118 118)⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7323 u83 83),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z2204,Z3595,Z6390⟩,⟨⟨Z1316,(R Z7531 u101 101),Z1316,Z1316⟩,(R u48 Z2457 48),Z4736,(R Z6721 u70 70)⟩⟩,⟨⟨⟨Z154,(R Z6956 u70 70),Z154,Z154⟩,⟨(R u96 Z1658 96),(R Z7715 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3005,Z5565⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z7118 u71 71) u89 89),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z2025 u71 71) u101 101),Z7827,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,Z3325,(R Z6074 u70 70)⟩,⟨⟨Z1095,Z7358,Z1095,Z1095⟩,(R u48 Z2243 48),Z3668,(R (R Z6502 u89 89) u101 101)⟩,⟨⟨Z1378,Z7550,Z1378,Z1378⟩,(R u112 Z2487 112),Z4807,(R Z6766 u83 83)⟩⟩,⟨⟨⟨Z258,(R Z6997 u70 70),Z258,Z258⟩,⟨Z1770,(R Z7745 u101 101),Z1770,Z1770⟩,Z3101,Z5707⟩,⟨⟨Z724,(R (R Z7140 u71 71) u118 118),Z724,Z724⟩,(R u112 Z2074 112),Z3390,(R (R Z6138 u71 71) u101 101)⟩,⟨⟨(R u21 Z1151 21),(R Z7390 u118 118),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R Z2318 u13 13),Z3822,Z6568⟩,⟨⟨(R u96 Z1450 96),(R (R Z7585 u83 83) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u50 Z2745 50),Z5001,(R (R Z6807 u83 83) u89 89)⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z7032 u70 70),(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u116 Z1850 116),Z7768,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3157,Z5859⟩,⟨⟨(R u50 Z896 50),(R Z7168 u71 71),(R u50 Z896 50),(R u50 Z896 50)⟩,(R Z2162 u10 10),Z3505,(R Z6352 u83 83)⟩,⟨⟨(R u32 Z1221 32),(R Z7513 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2386 112),Z3861,(R Z6634 u118 118)⟩,⟨⟨(R u96 Z1547 96),(R Z7614 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2815,Z5208,Z6845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z6900 u70 70) u71 71),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1645 96),(R Z7698 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2959,Z5487⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z7093 u71 71),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R Z7801 u101 101),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,(R u48 (R u32 Z3280 32) 48),(R (R Z6032 u70 70) u71 71)⟩,⟨⟨Z992,(R Z7343 u89 89),Z992,Z992⟩,Z2224,Z3616,(R Z6411 u83 83)⟩,⟨⟨(R u74 Z1350 74),Z7536,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2474 112),Z4754,(R Z6730 u70 70)⟩⟩,⟨⟨⟨Z162,(R (R Z6962 u70 70) u83 83),Z162,Z162⟩,⟨(R u50 Z1726 50),(R (R Z7726 u89 89) u118 118),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R (R Z3020 u51 51) u57 57),Z5624⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z7124 u71 71) u89 89),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z7844 u118 118),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,Z3331,(R Z6092 u70 70)⟩,⟨⟨(R u21 Z1102 21),Z7363,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u48 Z2259 48),Z3703,(R (R Z6514 u89 89) u118 118)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z7559 u118 118),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u50 (R u49 Z2528 49) 50),Z4843,(R Z6774 u118 118)⟩⟩,⟨⟨⟨Z262,(R Z7002 u70 70),Z262,Z262⟩,⟨(R (R Z1791 u33 33) u51 51),Z7751,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,Z3115,Z5757⟩,⟨⟨Z749,(R (R (R Z7147 u71 71) u101 101) u118 118),Z749,Z749⟩,(R (R Z2104 u33 33) u57 57),Z3437,(R Z6156 u71 71)⟩,⟨⟨(R u21 Z1164 21),Z7397,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u77 Z2334 77),Z3826,(R Z6584 u118 118)⟩,⟨⟨Z1466,(R Z7590 u83 83),Z1466,Z1466⟩,Z2749,Z5064,(R Z6814 u83 83)⟩⟩,⟨⟨⟨Z357,(R (R Z7055 u71 71) u83 83),Z357,Z357⟩,⟨(R u116 Z1858 116),(R Z7775 u101 101),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z3190,Z5872⟩,⟨⟨(R u50 Z902 50),(R Z7307 u83 83),(R u50 Z902 50),(R u50 Z902 50)⟩,(R u74 Z2169 74),Z3521,Z6362⟩,⟨⟨(R u96 Z1238 96),(R Z7518 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2404 48),Z3870,Z6646⟩,⟨⟨(R u96 Z1560 96),(R (R Z7625 u83 83) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2838 u115 115),Z5269,(R Z6851 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z6946 u70 70) u83 83),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1650 96),(R Z7703 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u50 Z2966 50),Z5528⟩,⟨⟨Z519,(R (R Z7098 u71 71) u83 83),Z519,Z519⟩,⟨Z1988,(R (R Z7810 u101 101) u118 118),Z1988,Z1988⟩,(R u112 (R u96 Z3306 96) 112),(R (R Z6050 u70 70) u83 83)⟩,⟨⟨(R u116 Z1030 116),(R Z7349 u89 89),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2231,Z3645,(R Z6422 u83 83)⟩,⟨⟨Z1362,(R (R Z7541 u101 101) u118 118),Z1362,Z1362⟩,(R u112 Z2478 112),Z4769,(R Z6738 u71 71)⟩⟩,⟨⟨⟨Z185,(R (R Z6982 u70 70) u89 89),Z185,Z185⟩,⟨(R u50 Z1731 50),Z7734,(R u50 Z1731 50),(R u50 Z1731 50)⟩,(R Z3047 u115 115),Z5678⟩,⟨⟨(R Z591 u10 10),(R Z7130 u71 71),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u48 Z2050 48),Z7852,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3351,(R (R Z6120 u71 71) u83 83)⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z7369,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R u112 Z2275 112),Z3710,(R Z6538 u101 101)⟩,⟨⟨(R u32 Z1414 32),Z7564,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u50 (R u49 Z2532 49) 50),Z4870,Z6796⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7008 u70 70),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7760 u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R (R Z3131 u53 53) u57 57),Z5809⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7154 u71 71),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2109 u33 33) u57 57),Z3460,Z6254⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R Z7493 u83 83) u101 101),(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,(R u48 Z2350 48),Z3831,Z6593⟩,⟨⟨(R Z1489 u13 13),(R Z7595 u83 83),(R Z1489 u13 13),(R Z1489 u13 13)⟩,Z2787,Z5094,(R Z6830 u89 89)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),(R (R Z7063 u71 71) u118 118),(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7781,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3211,(R Z5956 u70 70)⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7312 u101 101),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z2176,Z3555,Z6367⟩,⟨⟨(R u96 Z1245 96),Z7522,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2409 48),Z3875,(R Z6680 u118 118)⟩,⟨⟨(R u32 Z1577 32),(R Z7629 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R Z2866 u52 52),Z5414,(R (R Z6858 u101 101) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z6875 u118 118),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u96 Z1602 96),(R Z7690 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2924 113),Z5429⟩,⟨⟨(R u1 Z426 1),(R Z7085 u71 71),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1930,Z7791,Z1930,Z1930⟩,Z3235,Z5992⟩,⟨⟨(R Z957 u17 17),Z7318,(R Z957 u17 17),(R Z957 u17 17)⟩,Z2183,Z3566,Z6376⟩,⟨⟨(R (R Z1279 u17 17) u57 57),Z7528,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u112 Z2432 112),Z3885,(R Z6717 u70 70)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6952 u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 Z1655 96),(R (R Z7709 u89 89) u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2997 u114 114),Z5562⟩,⟨⟨Z544,(R (R Z7104 u71 71) u83 83),Z544,Z544⟩,⟨Z1996,(R Z7816 u101 101),Z1996,Z1996⟩,Z3320,(R Z6064 u70 70)⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z7354 u101 101),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,Z2237,Z3663,(R Z6494 u89 89)⟩,⟨⟨Z1374,(R Z7547 u118 118),Z1374,Z1374⟩,(R u112 Z2483 112),Z4803,(R Z6745 u71 71)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6993 u70 70) u101 101),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7741 u101 101),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R Z3077 u52 52),Z5700⟩,⟨⟨(R u77 (R u69 Z659 69) 77),(R Z7136 u71 71),(R u77 (R u69 Z659 69) 77),(R u77 (R u69 Z659 69) 77)⟩,(R u112 Z2067 112),Z3384,(R Z6132 u71 71)⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z7380,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,Z2300,Z3763,Z6560⟩,⟨⟨(R u32 Z1432 32),(R (R Z7581 u83 83) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4912,Z6803⟩⟩,⟨⟨⟨Z320,(R (R Z7028 u70 70) u118 118),Z320,Z320⟩,⟨Z1846,Z7765,Z1846,Z1846⟩,Z3152,Z5845⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7165 u71 71) u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z2135 u73 73) u97 97),Z3500,Z6288⟩,⟨⟨(R u32 Z1212 32),(R Z7499 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2376 112),Z3857,(R Z6616 u101 101)⟩,⟨⟨(R u32 Z1532 32),(R (R (R Z7607 u83 83) u101 101) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2809 u51 51) u53 53),Z5157,(R Z6840 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6891 u70 70) u71 71),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1629 32),(R Z7695 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2936 113),Z5473⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z7090 u71 71) u118 118),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1943,Z7796,Z1943,Z1943⟩,Z3261,Z6018⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R Z7327 u83 83) u118 118),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,Z2209,Z3613,(R (R Z6406 u83 83) u89 89)⟩,⟨⟨(R Z1333 u10 10),Z7532,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2459 48),Z4742,(R (R Z6723 u70 70) u101 101)⟩⟩,⟨⟨⟨Z157,(R Z6957 u70 70),Z157,Z157⟩,⟨Z1712,(R (R Z7723 u89 89) u118 118),Z1712,Z1712⟩,Z3006,Z5582⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7119 u71 71) u89 89),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z2026 u71 71) u101 101),Z7830,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,Z3326,(R Z6076 u70 70)⟩,⟨⟨(R u21 Z1099 21),Z7359,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u48 Z2248 48),Z3670,(R (R Z6504 u89 89) u101 101)⟩,⟨⟨Z1380,Z7551,Z1380,Z1380⟩,(R u113 Z2515 113),Z4816,(R Z6768 u89 89)⟩⟩,⟨⟨⟨Z259,(R Z6998 u70 70),Z259,Z259⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7746 u101 101),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z3105,Z5720⟩,⟨⟨(R Z746 u13 13),(R Z7141 u71 71),(R Z746 u13 13),(R Z746 u13 13)⟩,(R u112 Z2076 112),Z3424,(R (R Z6140 u71 71) u101 101)⟩,⟨⟨(R u21 Z1159 21),(R Z7391 u118 118),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2327,Z3823,(R Z6570 u101 101)⟩,⟨⟨(R u96 Z1451 96),(R (R Z7586 u83 83) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u50 Z2746 50),Z5053,(R Z6808 u83 83)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z7034 u70 70),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u116 Z1852 116),(R Z7769 u101 101),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3158,Z5862⟩,⟨⟨(R u50 Z898 50),(R Z7169 u71 71),(R u50 Z898 50),(R u50 Z898 50)⟩,Z2164,Z3506,(R Z6357 u89 89)⟩,⟨⟨(R u96 Z1229 96),(R (R Z7514 u89 89) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2388 112),Z3866,(R Z6636 u118 118)⟩,⟨⟨(R u96 Z1556 96),(R Z7615 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2827,Z5213,Z6846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6918 u70 70),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1646 96),(R (R Z7700 u89 89) u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u50 Z2960 50),Z5505⟩,⟨⟨Z512,(R Z7094 u71 71),Z512,Z512⟩,⟨(R (R Z1976 u70 70) u118 118),(R Z7802 u101 101),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,(R u48 (R u32 Z3283 32) 48),(R Z6038 u70 70)⟩,⟨⟨Z997,(R Z7344 u89 89),Z997,Z997⟩,Z2226,Z3617,(R Z6412 u83 83)⟩,⟨⟨(R u74 Z1353 74),Z7537,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2475 112),Z4758,(R Z6732 u71 71)⟩⟩,⟨⟨⟨Z163,(R (R (R Z6966 u70 70) u83 83) u118 118),Z163,Z163⟩,⟨(R u50 Z1728 50),(R Z7727 u89 89),(R u50 Z1728 50),(R u50 Z1728 50)⟩,(R (R Z3023 u51 51) u57 57),Z5649⟩,⟨⟨Z565,(R (R Z7125 u71 71) u89 89),Z565,Z565⟩,⟨(R u48 Z2032 48),(R Z7846 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3333,(R Z6106 u71 71)⟩,⟨⟨(R u21 Z1103 21),(R Z7365 u118 118),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u48 Z2261 48),Z3704,(R (R Z6516 u89 89) u118 118)⟩,⟨⟨(R Z1409 u89 89),(R Z7560 u118 118),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u50 (R u49 Z2529 49) 50),Z4848,Z6777⟩⟩,⟨⟨⟨Z263,(R (R Z7004 u70 70) u118 118),Z263,Z263⟩,⟨Z1796,Z7752,Z1796,Z1796⟩,Z3121,Z5759⟩,⟨⟨(R u77 Z763 77),(R (R Z7149 u71 71) u101 101),(R u77 Z763 77),(R u77 Z763 77)⟩,(R Z2105 u33 33),Z3452,(R Z6160 u71 71)⟩,⟨⟨Z1167,(R (R Z7490 u83 83) u89 89),Z1167,Z1167⟩,(R u77 Z2340 77),Z3828,Z6588⟩,⟨⟨(R u21 Z1471 21),(R (R Z7592 u83 83) u118 118),(R u21 Z1471 21),(R u21 Z1471 21)⟩,Z2750,Z5065,(R Z6815 u83 83)⟩⟩,⟨⟨⟨Z359,(R Z7058 u71 71),Z359,Z359⟩,⟨(R u116 Z1860 116),(R Z7777 u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3191,(R Z5883 u71 71)⟩,⟨⟨(R u50 Z903 50),(R Z7309 u89 89),(R u50 Z903 50),(R u50 Z903 50)⟩,Z2170,Z3522,Z6364⟩,⟨⟨(R u96 Z1241 96),(R Z7519 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2405 48),Z3871,Z6648⟩,⟨⟨(R u32 Z1573 32),(R (R Z7626 u83 83) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2839 u115 115),Z5277,Z6853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z6948 u70 70) u89 89),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1651 96),(R Z7704 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2982,Z5538⟩,⟨⟨Z524,(R (R (R Z7099 u71 71) u83 83) u101 101),Z524,Z524⟩,⟨Z1989,(R (R Z7811 u101 101) u118 118),Z1989,Z1989⟩,(R u112 (R u96 Z3309 96) 112),(R (R Z6052 u70 70) u83 83)⟩,⟨⟨(R u116 Z1031 116),(R Z7350 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2232,Z3647,(R Z6424 u83 83)⟩,⟨⟨Z1364,(R Z7542 u101 101),Z1364,Z1364⟩,(R u112 Z2479 112),Z4774,(R Z6739 u71 71)⟩⟩,⟨⟨⟨Z186,(R (R Z6983 u70 70) u89 89),Z186,Z186⟩,⟨(R u50 Z1732 50),(R Z7736 u118 118),(R u50 Z1732 50),(R u50 Z1732 50)⟩,(R Z3049 u115 115),Z5679⟩,⟨⟨(R u74 Z593 74),(R (R Z7132 u71 71) u118 118),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u112 Z2058 112),Z3359,(R (R Z6126 u71 71) u89 89)⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z7372 u101 101) u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u112 Z2279 112),Z3739,Z6544⟩,⟨⟨(R u32 Z1420 32),Z7565,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u116 Z2674 116),Z4875,(R Z6798 u101 101)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R (R Z7011 u70 70) u101 101) u118 118),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7761 u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3132,Z5813⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7155 u71 71),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2110,Z3462,(R Z6262 u101 101)⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R Z7494 u83 83),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,(R u48 Z2359 48),Z3852,Z6595⟩,⟨⟨(R u77 Z1502 77),(R Z7596 u83 83),(R u77 Z1502 77),(R u77 Z1502 77)⟩,Z2795,Z5096,(R Z6832 u89 89)⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z7064 u71 71),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7787 u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3222,(R Z5958 u71 71)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z7313,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u74 Z2178 74),Z3557,Z6368⟩,⟨⟨(R u96 Z1247 96),(R Z7523 u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2410 48),Z3878,(R Z6684 u118 118)⟩,⟨⟨(R u32 Z1578 32),(R Z7630 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u116 Z2872 116),Z5417,(R Z6860 u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18951 ok18951)
