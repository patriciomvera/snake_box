import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33981 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3211631) (lf 747678904554274836) (lf 1204363)) (node (lf 97318121824393) (lf 981896879892283468) (lf 945866977925742634) (lf 97318121824393)) (node (lf 129207314784459) (lf 6862963506918730334248) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500509225) (lf 6124958618387998687240) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113809185431691) (lf 1134996725959720976) (lf 90162772344854) (lf 113809185431691)) (node (lf 3288670225) (lf 9297870661063897497616) (lf 8781695129655400267858) (lf 3288670225)) (node (lf 8781650092566125297862) (lf 8043618184630142189620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 945830694041829384) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84628054252200188107210772) (lf 878304192522305566) (lf 91269800181786) (lf 84628054252200188107210772)) (node (lf 12752224443) (lf 7895990173451506008088) (lf 12752224443) (lf 12752224443)) (node (lf 122609976631495) (lf 88520215904270) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114587327) (lf 8781388846397831544844) (lf 17114587327) (lf 17114587327))) (node (node (lf 52228882915351) (lf 954858789453594670) (lf 8707809048879858073636) (lf 52228882915351)) (node (lf 1515697) (lf 7822320292945868685340) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 1071947981584711718) (lf 16980353181) (lf 16980353181)) (node (lf 3309867) (lf 7453178238191565750286) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3506553) (lf 738671706104954900) (lf 1122313)) (node (lf 1417261) (lf 981902377450422358) (lf 1062957271447273522) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 9371783751342576058408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 8559955857719852957704) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072136) (lf 900827138058944536) (lf 1062940778772611094) (lf 82209907429036952849072136)) (node (lf 1378133375436881971) (lf 7527109330774125920272) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965201) (lf 7600977394952135344186) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464107209818288) (lf 8560199052099731406856) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1270064576834273307) (lf 783718705078321192) (lf 8707745992987516633114) (lf 1270064576834273307)) (node (lf 12685107381) (lf 7822131141761518780444) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 10805739540) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 1071933684510441484) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 981883685752750132) (lf 945847186716246054) (lf 1318945)) (node (lf 8412670172896167502018) (lf 6862945487022662680606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070879) (lf 1318962) (lf 14967070879) (lf 14967070879)) (node (lf 3440961) (lf 7231871352502177021966) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10403029131) (lf 3506559) (lf 1071938082556952596) (lf 10403029131)) (node (lf 1062952877965025444) (lf 5829855753602429288464) (lf 1071972167417741362) (lf 1062952877965025444)) (node (lf 8707854109071898132676) (lf 8043591158634331406380) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 8781343808202534502408) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161191059) (lf 878296495806578716) (lf 127550328553494) (lf 14161191059)) (node (lf 31339772796967) (lf 7600761203478323494936) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410953375891) (lf 9371900865823608832078) (lf 120410953375891) (lf 120410953375891)) (node (lf 17114800311) (lf 8781289767206029213708) (lf 17114800311) (lf 17114800311))) (node (node (lf 8043618172539944263826) (lf 981877088682983464) (lf 747687700915863588) (lf 8043618172539944263826)) (node (lf 4228309023) (lf 7379472334386467536924) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439179) (lf 84671052791834) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408153) (lf 8707773006888699510796) (lf 3408153) (lf 3408153))) (node (node (lf 99517413531813) (lf 1144014371850010678) (lf 8781541983078813581350) (lf 99517413531813)) (node (lf 57729259987013) (lf 7379481342685233922078) (lf 57729259987013) (lf 57729259987013)) (node (lf 106390194915959185433296928) (lf 13288128545) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195211) (lf 882783596854001678) (lf 3195211) (lf 3195211)))) (node (node (node (lf 95118293082253) (lf 819744752043212816) (lf 8707809040083765051412) (lf 95118293082253)) (node (lf 131404458746023) (lf 7822122127965194256400) (lf 129755526299716) (lf 131404458746023)) (node (lf 114912858300615) (lf 9371873825534146887724) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740367253582) (lf 7305658325498614562824) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 117108525703317) (lf 981874339434151964) (lf 1044950569250865174) (lf 117108525703317)) (node (lf 12416639157) (lf 7822131139562495524888) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785941) (lf 76968028717068) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072701) (lf 945832893064855564) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 954857689941966892) (lf 945846087204618276) (lf 103914386186389)) (node (lf 516145) (lf 6862999529118679597084) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 909817289648668705) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 8781316789903305113614) (lf 3490079) (lf 3490079))) (node (node (lf 100067236438178) (lf 927851487487967304) (lf 111055640870954) (lf 100067236438178)) (node (lf 128107132035269) (lf 8043618172535514284062) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925283) (lf 1071986461069115425) (lf 1925283) (lf 1925283)) (node (lf 3359067) (lf 108861181181966) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597587) (lf 3408241) (lf 909808493555531796) (lf 1597587)) (node (lf 97318121808009) (lf 1135019267223158860) (lf 1062964968028782634) (lf 97318121808009)) (node (lf 8634058123378647646346) (lf 8043555127638289121320) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803273) (lf 7748272096877392019464) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938911371) (lf 878288798956634136) (lf 909817289648668694) (lf 96217938911371)) (node (lf 11879702697) (lf 6641602564839673528336) (lf 130855977467986) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 9371864822732938641460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991998988336) (lf 7748515291257270468616) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 119307280490633) (lf 918841536971112478) (lf 1044919782924959770) (lf 119307280490633)) (node (lf 12752216218) (lf 8043618169236979400728) (lf 12752216218) (lf 12752216218)) (node (lf 999917878962176198) (lf 891801246435426318) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1056889) (lf 7305658327697637818380) (lf 1056889) (lf 1056889))) (node (node (lf 86440483642843358226989070) (lf 1080959579020197934) (lf 127554355527716) (lf 86440483642843358226989070)) (node (lf 1614019) (lf 8043699236229295472668) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 129753177489450) (lf 6376087631) (lf 6376087631)) (node (lf 3506477) (lf 6125057700878335901710) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 90169885884436) (lf 40134926016521)) (node (lf 59926403964941) (lf 1080983768276009050) (lf 945864778902454322) (lf 59926403964941)) (node (lf 114912724082829) (lf 9371864816135868874792) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 747672307484508168) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059469) (lf 954870333587488792) (lf 107756703268886) (lf 114908697059469)) (node (lf 29140480991253) (lf 7600977371862391160848) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 7822347331036307374138) (lf 14027448465) (lf 14027448465)) (node (lf 16980582629) (lf 8707809033486695284744) (lf 16980582629) (lf 16980582629))) (node (node (lf 102815008792731) (lf 819747502097350696) (lf 8560181047596826542106) (lf 102815008792731)) (node (lf 12685058221) (lf 9150296715071022415900) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 107756703195158) (lf 16711885013) (lf 16711885013)) (node (lf 3260685) (lf 909804095509250060) (lf 3260685) (lf 3260685))) (node (node (lf 270353) (lf 1144013272338382900) (lf 11140481062) (lf 270353)) (node (lf 1026937276964839618) (lf 8043537107742221467678) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114587343) (lf 891820487016497220) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 8560036925811680657422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624369291) (lf 734172510832263184) (lf 1044916484390141972) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 6641512492847125954576) (lf 7748524331441874059332) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 9371765739143089799212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 738665109035188232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004497941) (lf 819744752848519196) (lf 891820483057057814) (lf 29139004497941)) (node (lf 12819292327) (lf 8855139800492854706200) (lf 12819292327) (lf 12819292327)) (node (lf 981901281160872082) (lf 1319041) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17047683254) (lf 7231790286609372577804) (lf 17047683254) (lf 17047683254))) (node (node (lf 1286173) (lf 1134999476013858856) (lf 7748380198661611896868) (lf 1286173)) (node (lf 8523341855) (lf 8043555121041219354652) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066907) (lf 1062934181702803482) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 8781713105571002810380) (lf 3522841) (lf 3522841))) (node (node (lf 1026915284316102818) (lf 927843788759089210) (lf 8781559997477323096102) (lf 1026915284316102818)) (node (lf 57729259970569) (lf 6862999530218191224862) (lf 57729259970569) (lf 57729259970569)) (node (lf 1826977) (lf 945866983227408458) (lf 1826977) (lf 1826977)) (node (lf 3342667) (lf 1044913185855258638) (lf 3342667) (lf 3342667)))) (node (node (node (lf 774704907479523466) (lf 900827137522073616) (lf 129752305074196) (lf 774704907479523466)) (node (lf 1071961176731410598) (lf 9371648630159615164432) (lf 115462009143366) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 8043591159733843034158) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 8707610875103090622472) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954848893111279762) (lf 1116982328255512604) (lf 1062977062656868374) (lf 954848893111279762)) (node (lf 12416622761) (lf 9371657641756916432920) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 882794047046451212) (lf 14564368581) (lf 14564368581)) (node (lf 14020102025498287898684) (lf 693631311247785996) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 103914386137229) (lf 981891932693938220) (lf 11006263332) (lf 103914386137229)) (node (lf 499745) (lf 6863008536317934354460) (lf 499745) (lf 499745)) (node (lf 8389369933) (lf 1071946878649925665) (lf 8389369933) (lf 8389369933)) (node (lf 3227941) (lf 747675606019391502) (lf 3227941) (lf 3227941))) (node (node (lf 22542605918217) (lf 963880284506996808) (lf 130849266090026) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 9371783745845017919518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 5460866824533992112136) (lf 15638241477) (lf 15638241477)) (node (lf 3375457) (lf 8781559984283183562766) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 319497) (lf 3506545) (lf 1071938082556788756) (lf 319497)) (node (lf 8560081976655523119240) (lf 1080977171206242382) (lf 15570108458) (lf 8560081976655523119240)) (node (lf 51132458688581) (lf 8043564134837543878696) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621449416) (lf 78074452492296) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 927828394321764490) (lf 878296495538143256) (lf 11006148630) (lf 927828394321764490)) (node (lf 11879686289) (lf 7822194185559232315408) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 8043618185729653817398) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107217) (lf 107761266884616) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878685320454280) (lf 963859941058854942) (lf 891797393312727066) (lf 972878685320454280)) (node (lf 4094124061) (lf 6198817663272125448220) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 1062938032275816462) (lf 5973401625) (lf 5973401625)) (node (lf 2105593) (lf 8781397853597086302220) (lf 2105593) (lf 2105593))) (node (node (lf 105014032031887) (lf 837768497676632116) (lf 91262820892710) (lf 105014032031887)) (node (lf 1613893) (lf 8043735265026314502172) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 107756703334433) (lf 8523604055) (lf 8523604055)) (node (lf 3277107) (lf 7453223274187839537166) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261177481) (lf 3473789) (lf 8560036929110215540756) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 1144034165206794330) (lf 13288128562) (lf 90673421238059478307602444)) (node (lf 130306960629963) (lf 9371927866530652176424) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091627) (lf 891787497707847688) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97316510998665) (lf 1116982327987077144) (lf 127550328487958) (lf 97316510998665)) (node (lf 11363464596172608667668) (lf 5829873772398985314328) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948553) (lf 9150566947541339553850) (lf 16174948553) (lf 16174948553)) (node (lf 16980418773) (lf 8781695088973470040072) (lf 16980418773) (lf 16980418773))) (node (node (lf 102814874558603) (lf 900812295390167080) (lf 8781559990880253329434) (lf 102814874558603)) (node (lf 16980091053) (lf 6420223628153316507676) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 111055640731670) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 7453367388276404027404) (lf 3440913) (lf 3440913))) (node (node (lf 1319057) (lf 918834390481076278) (lf 8560172046994641551398) (lf 1319057)) (node (lf 5839069255) (lf 7600833264370896437278) (lf 5839069255) (lf 5839069255)) (node (lf 778321) (lf 13154656324) (lf 778321) (lf 778321)) (node (lf 3293509) (lf 882783596853936142) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42334217707533) (lf 756694357259911184) (lf 8781532965983954173972) (lf 42334217707533)) (node (lf 61026049810471) (lf 6198808649475800924176) (lf 111063828348996) (lf 61026049810471)) (node (lf 43435743043599) (lf 7896044227642150830124) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368015970476) (lf 7748371176069194350600) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1243039680132481045) (lf 900827138327379996) (lf 1062957271447273494) (lf 1243039680132481045)) (node (lf 3825655833) (lf 6198817661073102192664) (lf 3825655833) (lf 3825655833)) (node (lf 51132995625029) (lf 882794046778015752) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756377656) (lf 81373255860236) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 33537051025421) (lf 878300894926897196) (lf 891802890870800420) (lf 33537051025421)) (node (lf 17114325179) (lf 6862972507520915324956) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253867162) (lf 747687708901818404) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391773) (lf 6051198666989325418510) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 981891933633462330) (lf 8781596026274342125606) (lf 30239724216359)) (node (lf 119310502125765) (lf 8043591150937750011934) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 1044950573076250706) (lf 1777873) (lf 1777873)) (node (lf 3490125) (lf 7453367389375915655182) (lf 3490125) (lf 3490125)))) (node (node (node (lf 918828892453732493) (lf 954852740864573456) (lf 84665750994966) (lf 918828892453732493)) (node (lf 1450033) (lf 6641539514444890226704) (lf 8560235117180634153034) (lf 1450033)) (node (lf 113813078204559) (lf 8043618181331607306286) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485231) (lf 882780298319052808) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579607) (lf 878294296917508126) (lf 738675004102967322) (lf 2080579607)) (node (lf 16711622825) (lf 7895963151853741735960) (lf 16711622825) (lf 16711622825)) (node (lf 14295802005) (lf 1062926485121409036) (lf 14295802005) (lf 14295802005)) (node (lf 16980353213) (lf 84671790792716) (lf 16980353213) (lf 16980353213))) (node (node (lf 6936696433977169445004) (lf 1144008874291871788) (lf 8707745998485074772004) (lf 6936696433977169445004)) (node (lf 96718788214909369626001440) (lf 7600896313666168111132) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 91270269976614) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 909805195020648462) (lf 3408169) (lf 3408169))) (node (node (lf 57727112224777) (lf 1080973874818842696) (lf 1062957271447273514) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 8043699237328807100446) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 7231754255613330292744) (lf 15906676901) (lf 15906676901)) (node (lf 3490145) (lf 8781596013080202592270) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 581647) (lf 3408249) (lf 8559982885914686996500) (lf 581647)) (node (lf 32438747504683) (lf 981901277938794580) (lf 891820483057057842) (lf 32438747504683)) (node (lf 51132458639373) (lf 9371765736944066543656) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 666607514460258312) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 819744752580083736) (lf 891803990382395414) (lf 1187857)) (node (lf 16174686353) (lf 6715398548333900709904) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 9371927874227233570870) (lf 7583965261) (lf 7583965261)) (node (lf 132507191877809) (lf 8707754990291166740488) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50029859676187) (lf 1116982328389730334) (lf 1062934181702942746) (lf 50029859676187)) (node (lf 8389107765) (lf 6862900449926877265948) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 88520618557460) (lf 8120901705) (lf 8120901705)) (node (lf 3416479) (lf 891789696731267084) (lf 3416479) (lf 3416479))) (node (node (lf 999887088878043278) (lf 918841538447507508) (lf 945847186716180518) (lf 999887088878043278)) (node (lf 178126521434181) (lf 9298140883638609985564) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523603999) (lf 115459526115378) (lf 8523603999) (lf 8523603999)) (node (lf 3391803) (lf 8781388847497343172622) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109962438246537) (lf 3383707) (lf 909808493555695636) (lf 109962438246537)) (node (lf 103915460010125) (lf 1135043456478969976) (lf 1071967769371164722) (lf 103915460010125)) (node (lf 130306960629957) (lf 9371729710346070769708) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 9126985736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7674638256168252850316) (lf 878288799225069596) (lf 107756703334422) (lf 7674638256168252850316)) (node (lf 12685058197) (lf 6641530511643681980440) (lf 12685058197) (lf 12685058197)) (node (lf 1728595) (lf 9371873840927309676616) (lf 1728595) (lf 1728595)) (node (lf 138555109834932) (lf 6051171644292049518604) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 102815008776331) (lf 927833893154439208) (lf 115459056353306) (lf 102815008776331)) (node (lf 4228341807) (lf 7895963154052764991516) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 270358) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277077) (lf 7748524300655548481548) (lf 3277077) (lf 3277077))) (node (node (lf 29140078370853) (lf 981891933365026870) (lf 7453376409769309945894) (lf 29140078370853)) (node (lf 113263121064130) (lf 8855211861385427648542) (lf 113263121064130) (lf 113263121064130)) (node (lf 761889) (lf 1044943972181000225) (lf 761889) (lf 761889)) (node (lf 3457353) (lf 1044913185855193102) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1207006484530167821) (lf 783715955024183312) (lf 7748542319452104507412) (lf 1207006484530167821)) (node (lf 97318524477583) (lf 6862891436130552741904) (lf 115461874925636) (lf 97318524477583)) (node (lf 61029271330831) (lf 9371864818334892130348) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574799) (lf 90169080578056) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235091) (lf 954852741669879836) (lf 13288128534) (lf 117108257235091)) (node (lf 8120639541) (lf 6862900447727854010392) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 1044923633363648520) (lf 14564368595) (lf 14564368595)) (node (lf 2040025) (lf 76968632696844) (lf 2040025) (lf 2040025))) (node (node (lf 85837127663781805736280084) (lf 900827139401121836) (lf 11006197796) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 7895990175650529263644) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 90168610930724) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 7305577264003856629774) (lf 3359007) (lf 3359007))) (node (node (lf 100617059377319) (lf 1144016570873266234) (lf 8781713119864653971494) (lf 100617059377319)) (node (lf 114912455614601) (lf 7527109338470707314718) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925349) (lf 14093533217) (lf 1925349) (lf 1925349)) (node (lf 3539279) (lf 107761669537806) (lf 3539279) (lf 3539279)))) (node (node (node (lf 43433863553039) (lf 981874338628845584) (lf 1044919782924828694) (lf 43433863553039)) (node (lf 7583703087) (lf 7822131135164449013776) (lf 8781695125257353756746) (lf 7583703087)) (node (lf 131406606491847) (lf 9371765743541136310324) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080995317913600174) (lf 9127149576) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 47832447049751) (lf 810737553727979550) (lf 90170288537626) (lf 47832447049751)) (node (lf 34638576050203) (lf 8043555118842196099096) (lf 34638576050203) (lf 34638576050203)) (node (lf 12617996333166656897046) (lf 738668406630522894) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1720445434923302974) (lf 7305649320498383061004) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 8117414157133615890572) (lf 900815593925050414) (lf 108862657576996) (lf 8117414157133615890572)) (node (lf 1564833) (lf 8855274910680699322396) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 882796797234806822) (lf 16980353237) (lf 16980353237)) (node (lf 3522857) (lf 9529638926) (lf 3522857) (lf 3522857))) (node (node (lf 97318121824421) (lf 1144024269602144328) (lf 1044943972181000234) (lf 97318121824421)) (node (lf 181424653697099) (lf 8855419026968287068190) (lf 181424653697099) (lf 181424653697099)) (node (lf 1908841) (lf 8707493781512778776584) (lf 1908841) (lf 1908841)) (node (lf 3178861) (lf 129751902421006) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 1335435) (lf 3285391) (lf 81366679207956) (lf 1335435)) (node (lf 101716168335497) (lf 981896882039767116) (lf 1062960569982205994) (lf 101716168335497)) (node (lf 129207314800843) (lf 7527046293573482151976) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621357445551554600) (lf 639585916695986184) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96217938927759) (lf 734172511369134104) (lf 90163309215766) (lf 96217938927759)) (node (lf 7583703081) (lf 7895963147455695224848) (lf 127557442535506) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 9371783757939645825076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695729) (lf 1044909887320375304) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84628054252200188107210760) (lf 900809546275553310) (lf 84665751126042) (lf 84628054252200188107210760)) (node (lf 104466222637210) (lf 6862999526919656341528) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038163) (lf 882783596853862414) (lf 14967038163) (lf 14967038163)) (node (lf 1153061708313116862) (lf 90169349013516) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 34636696870927) (lf 963865988708352046) (lf 8781596025174830497828) (lf 34636696870927)) (node (lf 1515681) (lf 8043681221830785957916) (lf 1515681) (lf 1515681)) (node (lf 9298154428528259072156) (lf 11140382753) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326251) (lf 7748326143371455447054) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1677860873) (lf 3539321) (lf 7305649324896429572116) (lf 1677860873)) (node (lf 59926672416811) (lf 1080981569252753494) (lf 1071964470836232242) (lf 59926672416811)) (node (lf 100344827939109294114897932) (lf 7600977385056530694184) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 8707529810309797806088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849055752) (lf 918823944382414872) (lf 1071947978161569814) (lf 82209907429036952849055752)) (node (lf 1482805) (lf 7600896307069098344464) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 7822338323837052616762) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464106941382832) (lf 8707773004689676255240) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1270064576834289691) (lf 878297596123529256) (lf 8781532969282489057306) (lf 1270064576834289691)) (node (lf 12685107373) (lf 7895918118056491204636) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 90162369667094) (lf 16711885015) (lf 16711885015)) (node (lf 3178765) (lf 9395585036) (lf 3178765) (lf 3178765))) (node (node (lf 270367) (lf 981891933230809140) (lf 1044926379994791974) (lf 270367)) (node (lf 954875284611965122) (lf 7379454321087469649950) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038159) (lf 2105394) (lf 14967038159) (lf 14967038159)) (node (lf 3473729) (lf 7305658328797149446158) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624254603) (lf 3539327) (lf 9932455956) (lf 13624254603)) (node (lf 1062946280693858444) (lf 6198790635077291409424) (lf 14093533234) (lf 1062946280693858444)) (node (lf 8117504253868195217548) (lf 9371756731943835041836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 84671522357256) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161240211) (lf 783715955829489692) (lf 129749620244502) (lf 14161240211)) (node (lf 30239992635415) (lf 7822122132363240767512) (lf 30239992635415) (lf 30239992635415)) (node (lf 981902380739748034) (lf 9371927890719907987540) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16711868599) (lf 78074720927756) (lf 16711868599) (lf 16711868599))) (node (node (lf 8043618172539944263818) (lf 981891932425502760) (lf 747687701452734500) (lf 8043618172539944263818)) (node (lf 8523341879) (lf 7527046286976412385308) (lf 8523341879) (lf 8523341879)) (node (lf 121510733439131) (lf 882790193923629082) (lf 121510733439131) (lf 121510733439131)) (node (lf 3424537) (lf 8707809035685718540300) (lf 3424537) (lf 3424537))) (node (node (lf 125905692598437) (lf 900822190994817082) (lf 108862791794726) (lf 125905692598437)) (node (lf 40136939708425) (lf 7527055295275178770462) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827037) (lf 13288874054) (lf 1827037) (lf 1827037)) (node (lf 3244363) (lf 891790796242960398) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112710479126669) (lf 837759150552727568) (lf 115458653700116) (lf 112710479126669)) (node (lf 131403384938639) (lf 7895909104260166680592) (lf 8560199086184591867974) (lf 131403384938639)) (node (lf 131405666967755) (lf 9371900847131911159852) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648379043718479918) (lf 7453232278088559411208) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117110136316053) (lf 981891931620196380) (lf 1062964968028782614) (lf 117110136316053)) (node (lf 12416639145) (lf 8043492068447412797464) (lf 12416639145) (lf 12416639145)) (node (lf 14295916741) (lf 693631310643806220) (lf 14295916741) (lf 14295916741)) (node (lf 1711438235534458972) (lf 1062926485121318924) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 121506572230805) (lf 954870334929666092) (lf 1044925280483164196) (lf 121506572230805)) (node (lf 516129) (lf 7527082315773431414812) (lf 516129) (lf 516129)) (node (lf 6241820749) (lf 909817295487451172) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 81373390077966) (lf 3522847) (lf 3522847))) (node (node (lf 1384489) (lf 954873083104755784) (lf 115454224252970) (lf 1384489)) (node (lf 114912455598217) (lf 8855274911780210950174) (lf 114912455598217) (lf 114912455598217)) (node (lf 128658162860194) (lf 15839010924) (lf 128658162860194) (lf 128658162860194)) (node (lf 3391835) (lf 7748542316153569624078) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 106663500726410) (lf 3441009) (lf 945837291111366676) (lf 106663500726410)) (node (lf 128104447385737) (lf 1144026466477916236) (lf 1071972167417741354) (lf 128104447385737)) (node (lf 8634058124478159274122) (lf 9371720700947792756776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803241) (lf 8559928836122088685576) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124955787) (lf 756694357796782104) (lf 945846087204503574) (lf 113810124955787)) (node (lf 11879702673) (lf 6862963493724590800912) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 8043708256622689763380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991730552880) (lf 8560172030501967134728) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 828750302635262088) (lf 927831144039825438) (lf 1062934181702877210) (lf 828750302635262088)) (node (lf 1548349) (lf 8855274908481676066840) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 909815644944941070) (lf 1777753) (lf 1777753)) (node (lf 1056881) (lf 7453232280287582666764) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798358) (lf 1116988376039227438) (lf 8781713118765142343716) (lf 86441664369572614550798358)) (node (lf 1630403) (lf 9371864809538799108124) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 130852689133610) (lf 8523604059) (lf 8523604059)) (node (lf 3522861) (lf 738668407033200654) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 747678904822841364) (lf 40134926082057)) (node (lf 26941055082509) (lf 1117012565295038554) (lf 1044943972181000242) (lf 26941055082509)) (node (lf 121509793849541) (lf 8043708250025619996712) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441600868396) (lf 74769609441288) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 97316511015049) (lf 963859940656201752) (lf 108856349114390) (lf 97316511015049)) (node (lf 33538661720085) (lf 8043699229632225706000) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 8043708259921224646714) (lf 14027432137) (lf 14027432137)) (node (lf 16980582613) (lf 8781596009781667708936) (lf 16980582613) (lf 16980582613))) (node (node (lf 120407194837147) (lf 878301994170105896) (lf 108861986488346) (lf 120407194837147)) (node (lf 12685058205) (lf 9297870667660967264284) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 107762944606230) (lf 14564368537) (lf 14564368537)) (node (lf 3326221) (lf 945832893065084940) (lf 3326221) (lf 3326221))) (node (node (lf 1319071) (lf 837769597188259894) (lf 7305793449980110340134) (lf 1319071)) (node (lf 1630279) (lf 6862963501421172195358) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 945863679390810145) (lf 14966972575) (lf 14966972575)) (node (lf 3178821) (lf 8781397854696597929998) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155085) (lf 878287698908119056) (lf 9932521492) (lf 1155085)) (node (lf 1433647) (lf 6862873421732043227152) (lf 108864805060676) (lf 1433647)) (node (lf 8707854109071898083468) (lf 7527109346167288709164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 7231862342004387381256) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46731190542357) (lf 837759151358033948) (lf 909834881834975254) (lf 46731190542357)) (node (lf 104465954168998) (lf 9150287705672744402968) (lf 104465954168998) (lf 104465954168998)) (node (lf 981902380672499858) (lf 725157614459142152) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16644751542) (lf 7305577262904345001996) (lf 16644751542) (lf 16644751542))) (node (node (lf 15944730714125) (lf 1144006675268616232) (lf 8781397866791225835556) (lf 15944730714125)) (node (lf 12819325111) (lf 8855211860285916020764) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 10335035418) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 129751768203276) (lf 3277083) (lf 3277083))) (node (node (lf 1026919682362613922) (lf 954865386523361338) (lf 111061815083046) (lf 1026919682362613922)) (node (lf 99135754527527676485877768) (lf 7379508364282998194206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810649) (lf 945866981079924810) (lf 1810649) (lf 1810649)) (node (lf 3391821) (lf 1062927584633176078) (lf 3391821) (lf 3391821)))) (node (node (node (lf 918820095555379338) (lf 918823943845543952) (lf 130851816718356) (lf 918820095555379338)) (node (lf 1071953480082833550) (lf 6198817656675055681552) (lf 8707908146763358076998) (lf 1071953480082833550)) (node (lf 131405666967695) (lf 9371756733043346669614) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 8781397851398063046664) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087250813074) (lf 1134996726765027356) (lf 15570108438) (lf 954862087250813074)) (node (lf 12416622745) (lf 7527028270378879615000) (lf 12416622745) (lf 12416622745)) (node (lf 14564368533) (lf 882782501436162060) (lf 14564368533) (lf 14564368533)) (node (lf 14020102025498287898684) (lf 7453178237092054122508) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 121506572181645) (lf 1080958479508570156) (lf 7305793448880598712356) (lf 121506572181645)) (node (lf 466977) (lf 8043600157037493141532) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 1071946882073083940) (lf 6241755165) (lf 6241755165)) (node (lf 3260709) (lf 78068144324622) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241189) (lf 981894680869027912) (lf 409642) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 7600959365160463040542) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 5682227753418909384712) (lf 15638241445) (lf 15638241445)) (node (lf 3408225) (lf 111060204470286) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 581641) (lf 3539313) (lf 9932292116) (lf 581641)) (node (lf 8560118005452542083208) (lf 1117005968225271886) (lf 1071986461069115434) (lf 8560118005452542083208)) (node (lf 59928551710789) (lf 9371729708147047514152) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621449384) (lf 666607513118081032) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 927837190414786698) (lf 783715955561054232) (lf 91262283989014) (lf 927837190414786698)) (node (lf 16174686381) (lf 8043555114444149587984) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 9371783759039157452854) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107185) (lf 7453376393276635529224) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161560200) (lf 981874339568369694) (lf 909811792090644506) (lf 7969822190145161560200)) (node (lf 8389107771) (lf 6346391615862070296604) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 1071945231530573838) (lf 5973385289) (lf 5973385289)) (node (lf 2105585) (lf 91268860657676) (lf 2105585) (lf 2105585))) (node (node (lf 122606218076303) (lf 900818892459933748) (lf 882796790993469478) (lf 122606218076303)) (node (lf 46734412161093) (lf 8043744272225569259548) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 107762944606258) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 7748371179367729233934) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 8781397857995132813332) (lf 110512261243017)) (node (lf 97318390243469) (lf 1117024659922944112) (lf 945866977925742642) (lf 97318390243469)) (node (lf 121509793849485) (lf 6862972516317008347180) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057873101) (lf 945830694041600008) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114908697043081) (lf 1134996726496591896) (lf 129749620178966) (lf 114908697043081)) (node (lf 12416622757) (lf 6198808653873847435288) (lf 12416622757) (lf 12416622757)) (node (lf 14027399313) (lf 9298140900131284402234) (lf 14027399313) (lf 14027399313)) (node (lf 16980287669) (lf 127552476479496) (lf 16980287669) (lf 16980287669))) (node (node (lf 120407060603019) (lf 900827139132686376) (lf 111061009776666) (lf 120407060603019)) (node (lf 16980091037) (lf 6862945485923151052828) (lf 16980091037) (lf 16980091037)) (node (lf 9150562459341049888920) (lf 115459526115350) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3457297) (lf 7748515293456293724172) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 927841589735833654) (lf 8707745999584586399782) (lf 1351843)) (node (lf 5839118407) (lf 7822194193255813709854) (lf 5839118407) (lf 5839118407)) (node (lf 778273) (lf 909835981346619425) (lf 778273) (lf 778273)) (node (lf 3342661) (lf 891790796242894862) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42334217805837) (lf 878294295977984016) (lf 107762072190996) (lf 42334217805837)) (node (lf 61026049810447) (lf 6346382602065745772560) (lf 8560235113882099269700) (lf 61026049810447)) (node (lf 52232104534031) (lf 8043618180232095678508) (lf 52232104534031) (lf 52232104534031)) (node (lf 9298226494919463764140) (lf 8560027915313891016712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1243039680132513813) (lf 918823944650850332) (lf 13153894422) (lf 1243039680132513813)) (node (lf 8120639543) (lf 6346391613663047041048) (lf 8120639543) (lf 8120639543)) (node (lf 46734814781461) (lf 891801246032773128) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070709319761976) (lf 693631310174011404) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 51129237069837) (lf 819749701120606252) (lf 945846087204552740) (lf 51129237069837)) (node (lf 12819292335) (lf 7379481341585722294300) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253801626) (lf 90162772344865) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440925) (lf 6124985643284297842702) (lf 3440925) (lf 3440925))) (node (node (lf 3154452519) (lf 1080966176089964602) (lf 115459861659686) (lf 3154452519)) (node (lf 128106595147973) (lf 6863008537417445982238) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777825) (lf 1062964968028782625) (lf 1777825) (lf 1777825)) (node (lf 3359055) (lf 7748515294555805351950) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1171471) (lf 954870333050617872) (lf 882790193923571734) (lf 1171471)) (node (lf 3288719405) (lf 6862900443329807499280) (lf 8707809069770579001418) (lf 3288719405)) (node (lf 131406606491851) (lf 7600959373956556062766) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773255855) (lf 891787497708011528) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 30238650343447) (lf 774708756708950046) (lf 738675004639838234) (lf 30238650343447)) (node (lf 16711622809) (lf 9371702677753190219800) (lf 16711622809) (lf 16711622809)) (node (lf 8117540287063797563540) (lf 1071933684510367756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153060608667254972) (lf 6125057699778824273932) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8117288054694580748428) (lf 810743601377476654) (lf 107763145932836) (lf 8117288054694580748428)) (node (lf 1564861) (lf 7822257242551085383708) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 141298384584742) (lf 16980353243) (lf 16980353243)) (node (lf 3424553) (lf 945833992576483342) (lf 3424553) (lf 3424553))) (node (node (lf 89462576903014139050622984) (lf 1117002669690388552) (lf 1071964470836232234) (lf 89462576903014139050622984)) (node (lf 8560262142083443753096) (lf 8043708244528061857822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876165) (lf 7305541231908302716936) (lf 1876165) (lf 1876165)) (node (lf 3514795) (lf 115458251046926) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 319511) (lf 3424633) (lf 8707556838504631844884) (lf 319511)) (node (lf 163830319906859) (lf 981901280086278228) (lf 909834881834975282) (lf 163830319906859)) (node (lf 59928551661581) (lf 7527109343968265453608) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 7231790284410349322248) (lf 15906726091) (lf 15906726091))) (node (node (lf 82208726765350394861289480) (lf 837759151089598488) (lf 909818389160312854) (lf 82208726765350394861289480)) (node (lf 8855234388183685070992) (lf 7379481334988652527632) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448785) (lf 7600959380553625829434) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856721) (lf 8781541966586139164680) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50031738724379) (lf 1134996726899245086) (lf 1071941381091901466) (lf 50031738724379)) (node (lf 4094009373) (lf 7379409283991684235292) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 891801246838079508) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 909804095509184524) (lf 3449251) (lf 3449251))) (node (node (lf 999903581619609754) (lf 927840490224205876) (lf 11140415526) (lf 999903581619609754)) (node (lf 178126521466949) (lf 9371927859933582409756) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070935) (lf 127554154201138) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 90169483231246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109962438312073) (lf 3408255) (lf 945837291111530516) (lf 109962438312073)) (node (lf 130303739076749) (lf 1144050655733727352) (lf 13556596786) (lf 130303739076749)) (node (lf 121509793800333) (lf 6862999537914772619308) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 7305604282303086018568) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638256168252850312) (lf 756694358065217564) (lf 108856349179926) (lf 7674638256168252850312)) (node (lf 12148056213) (lf 6862891440528599253016) (lf 12148056213) (lf 12148056213)) (node (lf 50033618231379) (lf 8043735291414593568844) (lf 50033618231379) (lf 50033618231379)) (node (lf 136354744402100) (lf 6124958620587021942796) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 120409073901723) (lf 954855490918711336) (lf 127553684439066) (lf 120409073901723)) (node (lf 4228341791) (lf 8043537106642709839900) (lf 4228341791) (lf 4228341791)) (node (lf 50033349713947) (lf 1318934) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293461) (lf 8707754992490189996044) (lf 3293461) (lf 3293461))) (node (node (lf 160531650773029) (lf 1080963977066709046) (lf 7748524314949199642662) (lf 160531650773029)) (node (lf 117661167575234) (lf 6641611579735509680158) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056857) (lf 1044943976006484038) (lf 1056857) (lf 1056857)) (node (lf 3490121) (lf 1062927584633110542) (lf 3490121) (lf 3490121)))) (node (node (node (lf 86321394720907) (lf 878297594512916496) (lf 8560199058696801173524) (lf 86321394720907)) (node (lf 131403519221927) (lf 7379400270195359711248) (lf 8781695121958818873412) (lf 131403519221927)) (node (lf 100948774286038799349235726) (lf 7822347323339725979692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574767) (lf 747672307753074696) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626131) (lf 954870333855924252) (lf 945866977925742614) (lf 99516339626131)) (node (lf 3825541145) (lf 7379409281792660979736) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530389) (lf 1071945231127920648) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039993) (lf 76969169567756) (lf 2039993) (lf 2039993))) (node (node (lf 85837127663781805736280076) (lf 918828892922937388) (lf 882795691481907236) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 8043564128240474112028) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 882795691481792545) (lf 6241869909) (lf 6241869909)) (node (lf 3408159) (lf 7453151216593801478158) (lf 3408159) (lf 3408159))) (node (node (lf 819750800968704162) (lf 918844286085726280) (lf 129753513033766) (lf 819750800968704162)) (node (lf 128107668906183) (lf 7600896314765679738910) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876163) (lf 14094180434) (lf 1876163) (lf 1876163)) (node (lf 3391829) (lf 7748524301755060109326) (lf 3391829) (lf 3391829)))) (node (node (node (lf 43433863667727) (lf 981891930814890000) (lf 1062934181702746134) (lf 43433863667727)) (node (lf 3288703017) (lf 7895918111459421437968) (lf 127556905664586) (lf 3288703017)) (node (lf 122609439662223) (lf 7527109350565335220276) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788145326) (lf 882780298319118344) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10256777044239291973655) (lf 878300893987373086) (lf 747682203894595610) (lf 10256777044239291973655)) (node (lf 32439015923739) (lf 6862972505321892069400) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441748167) (lf 738678859104550926) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093889002892771967038) (lf 7453223273088327909388) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1302559) (lf 900827139535339566) (lf 8707773020082839044132) (lf 1302559)) (node (lf 1548473) (lf 9150422815860589019164) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 891803990382395425) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 693632410759413774) (lf 3162411) (lf 3162411))) (node (node (lf 101716168335525) (lf 927853684363739212) (lf 1062958370958917674) (lf 101716168335525)) (node (lf 181425459003467) (lf 9150566932148176764958) (lf 181425459003467) (lf 181425459003467)) (node (lf 66528037642313) (lf 5460875831733246869512) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244397) (lf 130851414065166) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 1597579) (lf 3309935) (lf 81367216078868) (lf 1597579)) (node (lf 128105521160359) (lf 1080976071694614604) (lf 13556596778) (lf 128105521160359)) (node (lf 8043708269824413548682) (lf 7600833269868454576168) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361843598065704) (lf 639585917232857096) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113810124972175) (lf 878287699444989976) (lf 882795691481792534) (lf 113810124972175)) (node (lf 7583703057) (lf 8043537100045640073232) (lf 8781713144053909782610) (lf 7583703057)) (node (lf 8781587041621250719886) (lf 7600977391653600460852) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279995991999184976) (lf 1062924286098292744) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 84628054252200188107194376) (lf 900827138461597726) (lf 909811792090578970) (lf 84628054252200188107194376)) (node (lf 104466222637210) (lf 7896026202248525037592) (lf 104466222637210) (lf 104466222637210)) (node (lf 14430134471) (lf 882794047180668942) (lf 14430134471) (lf 14430134471)) (node (lf 1056895) (lf 747674506776330252) (lf 1056895) (lf 1056895))) (node (node (lf 52228882915343) (lf 981880387217866798) (lf 115459727441956) (lf 52228882915343)) (node (lf 1450145) (lf 7600977378459460927516) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 11141390374) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 8781343811501069385742) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 8560027921910960783380) (lf 22541666230281)) (node (lf 24741897609229) (lf 1135024764781297750) (lf 13153894450) (lf 24741897609229)) (node (lf 114912724082885) (lf 7822338313941447966760) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 8781316786604770230280) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79724190736521) (lf 927831143637172248) (lf 11140382742) (lf 79724190736521)) (node (lf 33538661834789) (lf 8043618164838932889616) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 8043699252721969889338) (lf 14027448521) (lf 14027448521)) (node (lf 9445818463007429755056) (lf 8781559980984648679432) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 87421711769747) (lf 810740302842593320) (lf 107762474844186) (lf 87421711769747)) (node (lf 12685107357) (lf 8043492070646436053020) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 91262015512598) (lf 14564384921) (lf 14564384921)) (node (lf 3195149) (lf 882782497342373900) (lf 3195149) (lf 3195149))) (node (node (lf 270365) (lf 1080962877555081268) (lf 1062940778772709414) (lf 270365)) (node (lf 1026932878649893058) (lf 7600815249972386922526) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17114587351) (lf 891820483057057825) (lf 17114587351) (lf 17114587351)) (node (lf 3506497) (lf 7453232281387094294542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10403045515) (lf 734170311808974864) (lf 891794094777843732) (lf 10403045515)) (node (lf 1062952877965025420) (lf 6346364587667236257808) (lf 15838576690) (lf 1062952877965025420)) (node (lf 8707800064226900869260) (lf 6863008545114027376684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 6125057697579801018376) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 115459056894099) (lf 810737553593761820) (lf 130849266090006) (lf 115459056894099)) (node (lf 11437260579666835947558) (lf 7895909108658213191704) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 8043744303020015894674) (lf 88520082333708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114521783) (lf 666609712141336588) (lf 17114521783) (lf 17114521783))) (node (node (lf 8043618171440365453450) (lf 1080956280485314600) (lf 7231871364596804927524) (lf 8043618171440365453450)) (node (lf 4228243487) (lf 7600833263271384809500) (lf 4228243487) (lf 4228243487)) (node (lf 121510733373595) (lf 891801247240732698) (lf 121510733373595) (lf 121510733373595)) (node (lf 3473689) (lf 8781596011980690964492) (lf 3473689) (lf 3473689))) (node (node (lf 810742502202319010) (lf 900827140340645946) (lf 7748542329347709157414) (lf 810742502202319010)) (node (lf 57729259986953) (lf 7822203200455068467230) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827033) (lf 17248600134) (lf 1827033) (lf 1827033)) (node (lf 3260747) (lf 909805195020877838) (lf 3260747) (lf 3260747)))) (node (node (node (lf 112711552868493) (lf 878304191582781456) (lf 8781695095570539806740) (lf 112711552868493)) (node (lf 131404458745999) (lf 8043483056850111528976) (lf 111063962566726) (lf 131404458745999)) (node (lf 114912858300559) (lf 9371909854331165917228) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 7748380183268449107976) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136348821) (lf 1080953531236483100) (lf 1071972167417741334) (lf 117110136348821)) (node (lf 12416639129) (lf 8855148807692109463576) (lf 12416639129) (lf 12416639129)) (node (lf 117112149942421) (lf 738667307118895116) (lf 117112149942421) (lf 117112149942421)) (node (lf 1711438235534458940) (lf 9395421196) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 103914386186381) (lf 963864889196724268) (lf 1062939679261081636) (lf 103914386186381)) (node (lf 499769) (lf 7600869292068403839004) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 945846087204503585) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 693632409685639182) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663461) (lf 954873085252239432) (lf 127550328553514) (lf 26940786663461)) (node (lf 128106595131529) (lf 9150422816960100646942) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 15972810785) (lf 15906709733) (lf 15906709733)) (node (lf 3490139) (lf 8560199055398266290190) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 122889) (lf 3457393) (lf 1044916484389912596) (lf 122889)) (node (lf 6789194545579406164104) (lf 963883580894396494) (lf 14093533226) (lf 6789194545579406164104)) (node (lf 1679437) (lf 6715398561528040243240) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 8707502788712033533960) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198828687) (lf 878294296514854936) (lf 1044925280483049494) (lf 113811198828687)) (node (lf 16174686383) (lf 7527046280379342618640) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 9371873829932193398836) (lf 1712209) (lf 1712209)) (node (lf 111225898279994892218925104) (lf 8707745983091911983112) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 972865490711117960) (lf 954852741804097566) (lf 1071941381091835930) (lf 972865490711117960)) (node (lf 4094124085) (lf 7822320290746845429784) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 945844441963970574) (lf 5973401685) (lf 5973401685)) (node (lf 2105599) (lf 7748380185467472363532) (lf 2105599) (lf 2105599))) (node (node (lf 86441664369572614550798350) (lf 1135002774548742190) (lf 129753378816036) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 8043708243428550230044) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 344097) (lf 6376087583) (lf 6376087583)) (node (lf 3457327) (lf 738668407570071566) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 747678905359712276) (lf 92919001391241)) (node (lf 59926403915789) (lf 1135026963804553306) (lf 1062958370958917682) (lf 59926403915789)) (node (lf 130305886871749) (lf 9371873823335123632168) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639371844329504812) (lf 74770146312200) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114908697059465) (lf 981874339165716504) (lf 111055640805398) (lf 114908697059465)) (node (lf 11363464596172608782372) (lf 9371864802941729341456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948557) (lf 8043735281518988918842) (lf 16174948557) (lf 16174948557)) (node (lf 16980582581) (lf 115457848393736) (lf 16980582581) (lf 16980582581))) (node (node (lf 102814874558611) (lf 837761900606865448) (lf 7748542322750639390746) (lf 102814874558611)) (node (lf 16980091061) (lf 9371657643955939688476) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 108856349040662) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 1062926485121548300) (lf 3375377) (lf 3375377))) (node (node (lf 1319069) (lf 900819991971561526) (lf 7453367402570055188518) (lf 1319069)) (node (lf 47834058006599) (lf 7379472335485979164702) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 1044942876494856260) (lf 17114587295) (lf 17114587295)) (node (lf 3195205) (lf 91268994875406) (lf 3195205) (lf 3195205)))) (node (node (node (lf 24740957921293) (lf 734173610343907344) (lf 7453367392674450538516) (lf 24740957921293)) (node (lf 34637770743847) (lf 9297843639466133225488) (lf 7748542345840383574084) (lf 34637770743847)) (node (lf 1695823) (lf 7600896322462261133356) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 7305649318299359805448) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801155093) (lf 878304192388087836) (lf 945863679390810134) (lf 46732801155093)) (node (lf 1515577) (lf 9297861658262689251352) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 88519813021704) (lf 1744981) (lf 1744981)) (node (lf 17047404726) (lf 7453151215494289850380) (lf 17047404726) (lf 17047404726))) (node (node (lf 33537051025429) (lf 783720904101576748) (lf 91270471270436) (lf 33537051025429)) (node (lf 12819325103) (lf 9297933718055750565916) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 10805788698) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 666610811652964366) (lf 3293467) (lf 3293467))) (node (node (lf 1026919682631049378) (lf 963872585778118714) (lf 8560235097389424853030) (lf 1026919682631049378)) (node (lf 99135754527527676485861384) (lf 7600869293167915466782) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810641) (lf 1044946175029739594) (lf 1810641) (lf 1810641)) (node (lf 3440973) (lf 1071934784022134798) (lf 3440973) (lf 3440973)))) (node (node (node (lf 918828891648401546) (lf 918841536031588368) (lf 738675003700232214) (lf 918828891648401546)) (node (lf 1071961176731410574) (lf 6346391609265000529936) (lf 8781695123058330501190) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 7600878309163263246382) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 91268592222216) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954862087519248530) (lf 1144003926019784732) (lf 15838576662) (lf 954862087519248530)) (node (lf 16711622837) (lf 7600815246673852039192) (lf 16711622837) (lf 16711622837)) (node (lf 14832804037) (lf 891789696731193356) (lf 14832804037) (lf 14832804037)) (node (lf 16980484317) (lf 7748326142271943819276) (lf 16980484317) (lf 16980484317))) (node (node (lf 121508719730837) (lf 1116987276527599660) (lf 7453367401470543560740) (lf 121508719730837)) (node (lf 1056825) (lf 7379535384781250838556) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 11006148641) (lf 8389369885) (lf 8389369885)) (node (lf 3309861) (lf 78068681195534) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241161) (lf 981894683016511560) (lf 909834881834975274) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 8043681222930297585694) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941733) (lf 6051162634893771505672) (lf 1941733) (lf 1941733)) (node (lf 3440993) (lf 8560235084195285319694) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 188431) (lf 3252619) (lf 693635709294297108) (lf 188431)) (node (lf 8560118009301034123400) (lf 1135020366734786638) (lf 15838576682) (lf 8560118009301034123400)) (node (lf 42336231399437) (lf 7896017203845363302440) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992018976014504) (lf 6051198663690790535176) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 927837191354318991) (lf 878297595049787416) (lf 91262820859926) (lf 927837191354318991)) (node (lf 11879653521) (lf 9297933711458680799248) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 9371864823832450269238) (lf 5436465169) (lf 5436465169)) (node (lf 132507192074449) (lf 7748524298456525225992) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 981891931754414110) (lf 945840589646479386) (lf 1269787)) (node (lf 4094074925) (lf 6420178592157042720796) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 10805690382) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 76969169731596) (lf 3252619) (lf 3252619))) (node (node (lf 122608365592731) (lf 900827139937992756) (lf 891803990382428198) (lf 122608365592731)) (node (lf 1459212463857270853) (lf 8855419025868775440412) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 108862456250418) (lf 8523604047) (lf 8523604047)) (node (lf 3424565) (lf 8560027918612425900046) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92369178460297) (lf 3539325) (lf 81367216242708) (lf 92369178460297)) (node (lf 130304007577765) (lf 1135039058432458864) (lf 1044946171204288562) (lf 130304007577765)) (node (lf 130305886871693) (lf 7527055302971760164908) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 1044909887320145928) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114910844559497) (lf 1144003925751349272) (lf 130849266024470) (lf 114910844559497)) (node (lf 12416622741) (lf 6346382606463792283672) (lf 12416622741) (lf 12416622741)) (node (lf 16174948497) (lf 9371927876426256826426) (lf 16174948497) (lf 16174948497)) (node (lf 138555109966036) (lf 8781713103371979554824) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 102815008776339) (lf 918826693899681832) (lf 8560235090792355086362) (lf 102815008776339)) (node (lf 1564735) (lf 7527028272577902870556) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 129749620105238) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 8707745985290935238668) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 963870386754863158) (lf 8781532975879558823974) (lf 1368227)) (node (lf 118211393167559) (lf 7895981169550786134046) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 909835987185123398) (lf 761945) (lf 761945)) (node (lf 3408201) (lf 909805195020812302) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1206988891270283277) (lf 774708755769425936) (lf 8560181044298291658772) (lf 1206988891270283277)) (node (lf 61026049777679) (lf 6420169578360718196752) (lf 8707809066472044118084) (lf 61026049777679)) (node (lf 61028197556239) (lf 7600977387255553949740) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007367613317292) (lf 8707601867903835865096) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 86321931657363) (lf 927831143905607708) (lf 909835981346619414) (lf 86321931657363)) (node (lf 3825639465) (lf 6420178589958019465240) (lf 3825639465) (lf 3825639465)) (node (lf 12544200349672429731860) (lf 909815644542287880) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13872528070709319761976) (lf 738667307118805004) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85835946946058649289785356) (lf 837764099630121004) (lf 1044925280483098660) (lf 85835946946058649289785356)) (node (lf 12819292319) (lf 7527055294175667142684) (lf 12819292319) (lf 12819292319)) (node (lf 990912328639266970) (lf 90170758348836) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473693) (lf 666610812995141646) (lf 3473693) (lf 3473693))) (node (node (lf 3691323431) (lf 1116994973108994106) (lf 8781695105466144456742) (lf 3691323431)) (node (lf 110514274869385) (lf 8043600158137004769310) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 1062964971585765458) (lf 1712289) (lf 1712289)) (node (lf 3440975) (lf 8707745986390446866446) (lf 3440975) (lf 3440975)))) (node (node (node (lf 25840603766799) (lf 963859940119330832) (lf 909811792090447894) (lf 25840603766799)) (node (lf 3288719401) (lf 7379409277394614468624) (lf 8781596046065551425610) (lf 3288719401)) (node (lf 122609439694991) (lf 9371864819434403758126) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788374734) (lf 1044909887320309768) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 47830836387863) (lf 878296495940796446) (lf 7305649328194964455450) (lf 47830836387863)) (node (lf 1531963) (lf 7822194189957278826520) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 10805673996) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 738667308058443788) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615939732) (lf 819750800632234030) (lf 8560181053094384680996) (lf 8117414157133615939732)) (node (lf 1564857) (lf 7896044218846057807900) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 91262820859937) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 1062927584632946702) (lf 3457321) (lf 3457321))) (node (node (lf 89464347826477860678582280) (lf 1135017068199903304) (lf 13153894442) (lf 89464347826477860678582280)) (node (lf 1663051) (lf 8043735266125826129950) (lf 1663051) (lf 1663051)) (node (lf 1876133) (lf 7748263089678137262088) (lf 1876133) (lf 1876133)) (node (lf 3539297) (lf 8781695092272004923406) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 581655) (lf 3449251) (lf 84672327663636) (lf 581655)) (node (lf 163831125213227) (lf 1117009266760155220) (lf 945863679390810162) (lf 163831125213227)) (node (lf 100344827939109294114947140) (lf 7600896320263237877800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 7305577260705321746440) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907356971112272592904) (lf 878304192119652376) (lf 945847186716147734) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 7527055287578597376016) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 7896107285733515526202) (lf 7583965257) (lf 7583965257)) (node (lf 132506789224625) (lf 108860778528776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738740763) (lf 774711505823563816) (lf 10335174682) (lf 50031738740763)) (node (lf 8389107757) (lf 7526983236581629083676) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 909808493555621908) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 945832893065019404) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104910) (lf 954862087988478004) (lf 891803990382493734) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 6346436652957855711262) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 130852689133618) (lf 14967070927) (lf 14967070927)) (node (lf 3375425) (lf 747675606287958030) (lf 3375425) (lf 3375425)))) (node (node (node (lf 900812294652559497) (lf 3441023) (lf 1044916484390076436) (lf 900812294652559497)) (node (lf 130304812884109) (lf 1144052854756982908) (lf 1044950569250865202) (lf 130304812884109)) (node (lf 130305886822541) (lf 7527082324569524437036) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 7453178234893030866952) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7674638256168252833928) (lf 878294296783290396) (lf 111055640870934) (lf 7674638256168252833928)) (node (lf 846777897163456660) (lf 7379400274593406222360) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6107603027) (lf 9371900864724097204300) (lf 6107603027) (lf 6107603027)) (node (lf 138553767657652) (lf 639588115719241740) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 6862900449933387776138) (lf 954870334661230632) (lf 129752707727386) (lf 6862900449933387776138)) (node (lf 8523341883) (lf 6641602571436743295004) (lf 8523341883) (lf 8523341883)) (node (lf 12765570287955625000986) (lf 2105366) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211543) (lf 108861046964236) (lf 3211543) (lf 3211543))) (node (node (lf 160532187643941) (lf 1116992774085738550) (lf 8560181054193896308774) (lf 160532187643941)) (node (lf 117661570228418) (lf 6715398556030482104350) (lf 117661570228418) (lf 117661570228418)) (node (lf 729121) (lf 1062958374515998790) (lf 729121) (lf 729121)) (node (lf 3539273) (lf 1071934784022069262) (lf 3539273) (lf 3539273)))) (node (node (node (lf 95118293049483) (lf 810737552788455440) (lf 8707773011286746021908) (lf 95118293049483)) (node (lf 131403519221903) (lf 7526974222785304559632) (lf 127556503011396) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 7896134299634698403884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 747672308289945608) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108525670547) (lf 963859940924637212) (lf 1071967769371164694) (lf 117108525670547)) (node (lf 8120639529) (lf 7526983234382605828120) (lf 8120639529) (lf 8120639529)) (node (lf 121510330785989) (lf 10805641224) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712016089) (lf 882782497342144524) (lf 16712016089) (lf 16712016089))) (node (node (lf 85837127663781805736230924) (lf 918841537910636588) (lf 891802890870865956) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 8855220867485170778140) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 891802890870751265) (lf 6241869901) (lf 6241869901)) (node (lf 3440927) (lf 7748299121773691174926) (lf 3440927) (lf 3440927))) (node (node (lf 95668787273890) (lf 918844288233209928) (lf 130853024677926) (lf 95668787273890)) (node (lf 119310502125705) (lf 7822257243650597011486) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876131) (lf 17248698450) (lf 1876131) (lf 1876131)) (node (lf 3424597) (lf 8560181040999756775438) (lf 3424597) (lf 3424597)))) (node (node (node (lf 87420906365067) (lf 1080953530431176720) (lf 10334978070) (lf 87420906365067)) (node (lf 3288702993) (lf 8043492064049366286352) (lf 129755928952906) (lf 3288702993)) (node (lf 131405532684431) (lf 7600896326860307644468) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696787118) (lf 891787497708077064) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1253401) (lf 819744752982736926) (lf 7305658335394219212826) (lf 1253401)) (node (lf 11584834534455803985946) (lf 7379481339386699038744) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564384979) (lf 747686058359308302) (lf 14564384979) (lf 14564384979)) (node (lf 17114718431) (lf 7748371178268217606156) (lf 17114718431) (lf 17114718431))) (node (node (lf 17044242358287) (lf 918829992434565166) (lf 111061680865316) (lf 17044242358287)) (node (lf 1548465) (lf 9297996768450533867548) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 891803996489564198) (lf 16980353229) (lf 16980353229)) (node (lf 3195179) (lf 693632411296284686) (lf 3195179) (lf 3195179))) (node (node (lf 92919941079177) (lf 954875282128011340) (lf 1071965570347876394) (lf 92919941079177)) (node (lf 181425459019851) (lf 9298140884738121613342) (lf 181425459019851) (lf 181425459019851)) (node (lf 66528037642281) (lf 639585915353808904) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309933) (lf 693635708220522516) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 1335443) (lf 3375473) (lf 882786895388655636) (lf 1335443)) (node (lf 128104447402121) (lf 1117004868713644108) (lf 1044950569250865194) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 7895981175048344272936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108474212521) (lf 7305550239107557474312) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198713999) (lf 734173610880778264) (lf 891802890870751254) (lf 113811198713999)) (node (lf 11879702701) (lf 6420241635954756255760) (lf 129756465823826) (lf 11879702701)) (node (lf 8781650092566125297806) (lf 8043699249423435006004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991999184944) (lf 9127215112) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 101715094446217) (lf 918823944785068062) (lf 945840589646413850) (lf 101715094446217)) (node (lf 12617998490) (lf 7600896311467144855576) (lf 12617998490) (lf 12617998490)) (node (lf 14967038151) (lf 891790796242821134) (lf 14967038151) (lf 14967038151)) (node (lf 1056893) (lf 747674507313201164) (lf 1056893) (lf 1056893))) (node (node (lf 52231030431771) (lf 981891932828155950) (lf 8781695104366632828964) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 7822338307344378200092) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 108862456250410) (lf 6376087639) (lf 6376087639)) (node (lf 3457325) (lf 84671925010446) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 8781388850795878055956) (lf 40133852274697)) (node (lf 59926403964965) (lf 1144031964036055126) (lf 909835981346619442) (lf 59926403964965)) (node (lf 130306155323595) (lf 8043699242826365239336) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 738665108095549448) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97316511015053) (lf 954852741401444376) (lf 3355787286) (lf 97316511015053)) (node (lf 33538661834773) (lf 7600959357463881646096) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948559) (lf 9371864826031473524794) (lf 16174948559) (lf 16174948559)) (node (lf 679987) (lf 8560235080896750436360) (lf 679987) (lf 679987))) (node (node (lf 87421711769739) (lf 878300894658461736) (lf 7748524308352129875994) (lf 87421711769739)) (node (lf 16980091067) (lf 8855148809891132719132) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 91270269943830) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 891789696731332620) (lf 3244301) (lf 3244301))) (node (node (lf 270361) (lf 1135006073083625524) (lf 1071947978161668134) (lf 270361)) (node (lf 1026937276696404162) (lf 7895963155152276619294) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14967038111) (lf 891820489163980868) (lf 14967038111) (lf 14967038111)) (node (lf 3522881) (lf 7748380186566983991310) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624270987) (lf 878285499884830736) (lf 909808493555761172) (lf 13624270987)) (node (lf 1062952877763625100) (lf 6420151563962208682000) (lf 15972810802) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 7600878308063751618604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 738665108498317320) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 878300893853155356) (lf 409622) (lf 1220629)) (node (lf 12416639143) (lf 8043483061248158040088) (lf 12416639143) (lf 12416639143)) (node (lf 963886882651390098) (lf 88520216551438) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17047683286) (lf 666609713483513868) (lf 17047683286) (lf 17047683286))) (node (node (lf 8043618172539877081226) (lf 1116985077504344104) (lf 7305658340891777351716) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 7895981168451274506268) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066955) (lf 909811792090505242) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 115458116829196) (lf 3490073) (lf 3490073))) (node (node (lf 8412526040113757855906) (lf 918836589504331834) (lf 8707773021182350671910) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 8043564129339985739806) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827025) (lf 945866977925742625) (lf 1827025) (lf 1827025)) (node (lf 3293515) (lf 945833992576712718) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112711552966797) (lf 900809545336029200) (lf 127553281785876) (lf 112711552966797)) (node (lf 855780697969049742) (lf 8855139796094808195088) (lf 8707809067571555745862) (lf 855780697969049742)) (node (lf 131405666967751) (lf 9371927868729675431980) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 8560036922513145774088) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 810733705035423890) (lf 1080971123422527516) (lf 14093533206) (lf 810733705035423890)) (node (lf 16711622839) (lf 9297870665461944008728) (lf 16711622839) (lf 16711622839)) (node (lf 14295916693) (lf 882782497342234636) (lf 14295916693) (lf 14295916693)) (node (lf 1711438235534327868) (lf 6051225687487578062860) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 121506572230797) (lf 981879287706239020) (lf 1071946878650040356) (lf 121506572230797)) (node (lf 499761) (lf 8043591149838238384156) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 1062939679260966945) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 738668406630432782) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174565) (lf 963880282359513160) (lf 129749620244522) (lf 31338833174565)) (node (lf 128107132035209) (lf 9297996769550045495326) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908965) (lf 15973228654) (lf 1908965) (lf 1908965)) (node (lf 3318163) (lf 8707773007988211138574) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 188425) (lf 3482023) (lf 1062930883167830036) (lf 188425)) (node (lf 8560118009301034123428) (lf 981897979403911246) (lf 1071984262045827114) (lf 8560118009301034123428)) (node (lf 44535388921925) (lf 7600842277067709333544) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835670185) (lf 8781289765007005958152) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 783713206245908618) (lf 774708756306296856) (lf 1062939679260966934) (lf 783713206245908618)) (node (lf 11879686313) (lf 7600833256674315042832) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 9371927873127721943092) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107241) (lf 8781532959386884407304) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878685320454292) (lf 954870333990141982) (lf 10335109146) (lf 972878685320454292)) (node (lf 4094124077) (lf 9372062965723380514840) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 1044923633766301710) (lf 5973401673) (lf 5973401673)) (node (lf 2105597) (lf 8707610877302113878028) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550765582) (lf 1144009973803499566) (lf 130852890460196) (lf 86441664369572614550765582)) (node (lf 1728707) (lf 9371873816738053865500) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 1318954) (lf 6376054863) (lf 6376054863)) (node (lf 3522863) (lf 7305649321597894688782) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110511187435657) (lf 3441021) (lf 7748380189865518874644) (lf 110511187435657)) (node (lf 90673421238059478307651596) (lf 1144034163059310682) (lf 1071965570347876402) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 8043735271623384268840) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639378441399271468) (lf 882780298318888968) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114910844559503) (lf 1080953530968047640) (lf 115454224187414) (lf 114910844559503)) (node (lf 11363464596172608782356) (lf 8043708236831480463376) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027432081) (lf 8855419042361449857082) (lf 14027432081) (lf 14027432081)) (node (lf 16711852213) (lf 8707908112678497615880) (lf 16711852213) (lf 16711852213))) (node (node (lf 120407060603027) (lf 878304193193394216) (lf 8560199061995336056858) (lf 120407060603027)) (node (lf 12684992669) (lf 6346436651858344083484) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 108862456250390) (lf 14564270233) (lf 14564270233)) (node (lf 3408145) (lf 9395650572) (lf 3408145) (lf 3408145))) (node (node (lf 1319065) (lf 900827140072210486) (lf 7748515307749944885286) (lf 1319065)) (node (lf 5302198343) (lf 7527046288075924013086) (lf 5302198343) (lf 5302198343)) (node (lf 778333) (lf 13153894433) (lf 778333) (lf 778333)) (node (lf 3227973) (lf 78068681359374) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42333143965709) (lf 878288798419763216) (lf 8707745989688981749780) (lf 42333143965709)) (node (lf 25841409253391) (lf 5829873768000938803216) (lf 8707773037675025088580) (lf 25841409253391)) (node (lf 61028197556295) (lf 7822257251347178405932) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855504637150434525356) (lf 7453223270889304653832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801187861) (lf 900809546141335580) (lf 1044942872669356054) (lf 46732801187861)) (node (lf 3825655861) (lf 9371648634557661675544) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369477) (lf 88519813185544) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 8707529812508821061644) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 810742501865848876) (lf 90163309264932) (lf 51129237069845)) (node (lf 12819325087) (lf 9371720694350722990108) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867210) (lf 10335821850) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375389) (lf 5682263785514463297550) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 981886984287633466) (lf 8707809049979369701414) (lf 1368103)) (node (lf 114912455614661) (lf 7896017198347805163550) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 13556596769) (lf 1810593) (lf 1810593)) (node (lf 3457357) (lf 9529868302) (lf 3457357) (lf 3457357)))) (node (node (node (lf 918828892453707914) (lf 927831143100301328) (lf 84665214124054) (lf 918828892453707914)) (node (lf 1071961176664227982) (lf 6420178585559972954128) (lf 129755660517446) (lf 1071961176664227982)) (node (lf 131405532717255) (lf 9371765740242601426990) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 74770146476040) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087519273109) (lf 756694358199435294) (lf 15972810774) (lf 954862087519273109)) (node (lf 12416524441) (lf 7822176175558769311768) (lf 12416524441) (lf 12416524441)) (node (lf 14832803989) (lf 891801246301208588) (lf 14832803989) (lf 14832803989)) (node (lf 16980484285) (lf 8707556834106585333772) (lf 16980484285) (lf 16980484285))) (node (node (lf 121508719730829) (lf 1135001675037114412) (lf 8560172045895129923620) (lf 121508719730829)) (node (lf 401441) (lf 7527109337371195686940) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 11007172644) (lf 14832853205) (lf 14832853205)) (node (lf 3326245) (lf 891790796242731022) (lf 3326245) (lf 3326245))) (node (node (lf 57728185999397) (lf 1080973872671359048) (lf 945863679390810154) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 7600977379558972555294) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 6124949611188743929864) (lf 15906676933) (lf 15906676933)) (node (lf 3473761) (lf 8707809036785230168078) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 319503) (lf 3375481) (lf 7453178241490100633620) (lf 319503)) (node (lf 8560118009301034107016) (lf 1144027565989544014) (lf 15972810794) (lf 8560118009301034107016)) (node (lf 59928551710733) (lf 9371756729744811786280) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020815994978472) (lf 6124985639985762959368) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 927837191354310794) (lf 810737553325326360) (lf 882796790993436694) (lf 927837191354310794)) (node (lf 16174686377) (lf 9371720687753653223440) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 9371873831031705026614) (lf 5436448841) (lf 5436448841)) (node (lf 132507192074417) (lf 8560181037701221892104) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 32437673631771) (lf 1080953531370700830) (lf 1044919782925025306) (lf 32437673631771)) (node (lf 4094074909) (lf 6641539521041959993372) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 88520618328084) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 882782497342308364) (lf 3350935) (lf 3350935))) (node (node (lf 855771900802187406) (lf 918833290969448500) (lf 909818389160345638) (lf 855771900802187406)) (node (lf 178125984563269) (lf 9150566931048665137180) (lf 178125984563269) (lf 178125984563269)) (node (lf 6375989279) (lf 111055640870945) (lf 6375989279) (lf 6375989279)) (node (lf 3424567) (lf 8707601871202370748430) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109961364504713) (lf 3359103) (lf 882786895388819476) (lf 109961364504713)) (node (lf 130304007577741) (lf 1144046257687216240) (lf 1062960569982206002) (lf 130304007577741)) (node (lf 130306155323533) (lf 7600842279266732589100) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 1062924286098063368) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674566190327676371080) (lf 734173611149213724) (lf 344086) (lf 7674566190327676371080)) (node (lf 12685058213) (lf 6420169582758764707864) (lf 12685058213) (lf 12685058213)) (node (lf 8855378520966094717072) (lf 8855365006862502707272) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 138555109966004) (lf 129751499767816) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 120407194820755) (lf 918841537642201128) (lf 8781596019677272358938) (lf 120407194820755)) (node (lf 4228341815) (lf 7600815248872875294748) (lf 4228341815) (lf 4228341815)) (node (lf 51133398212635) (lf 130852689133590) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522833) (lf 107761535320076) (lf 3522833) (lf 3522833))) (node (node (lf 1351717) (lf 981884785264377910) (lf 107763280150566) (lf 1351717)) (node (lf 963883583378350274) (lf 8043555122140730982430) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761937) (lf 945864778902454305) (lf 761937) (lf 761937)) (node (lf 3424585) (lf 945833992576647182) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1207006484530069517) (lf 878296495001272336) (lf 108861583835156) (lf 1207006484530069517)) (node (lf 91277957943850287122137102) (lf 6641530507245635469328) (lf 8781596042767016542276) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 8855355984270085161004) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 8781388844198808289288) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 927848736091652124) (lf 1044943972181000214) (lf 99516071190675)) (node (lf 3825639449) (lf 6641539518842936737816) (lf 3825639449) (lf 3825639449)) (node (lf 12544200349672429617172) (lf 945844441561317384) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2040041) (lf 747674506507763724) (lf 2040041) (lf 2040041))) (node (node (lf 85837127537679366701088780) (lf 900814494413422636) (lf 1071946878649974820) (lf 85837127537679366701088780)) (node (lf 17114325175) (lf 7600842270470639566876) (lf 17114325175) (lf 17114325175)) (node (lf 999919527894007962) (lf 90163309215777) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 666610813532012558) (lf 3490077) (lf 3490077))) (node (node (lf 3691372583) (lf 1135009371618508858) (lf 127554489745446) (lf 3691372583)) (node (lf 128107132035271) (lf 7379535385880762466334) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 1071972170840522834) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457359) (lf 8781532962685419290638) (lf 3457359) (lf 3457359)))) (node (node (node (lf 43432789811215) (lf 963877532305375248) (lf 945840589646282774) (lf 43432789811215)) (node (lf 3288719377) (lf 7526983229984559317008) (lf 115462277578826) (lf 3288719377)) (node (lf 131405532717199) (lf 9371900848231422787630) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374702) (lf 1071931485487185928) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 47832447000599) (lf 783715955963707422) (lf 8707601877799440515098) (lf 47832447000599)) (node (lf 34638576115755) (lf 7895981166252251250712) (lf 34638576115755) (lf 34638576115755)) (node (lf 47834326425623) (lf 88520215674894) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720445434923434046) (lf 7231862344203410636812) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 8117414157133615939724) (lf 837765199141748782) (lf 8707755005684329529380) (lf 8117414157133615939724)) (node (lf 1564849) (lf 8043618171436002656284) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 882796790993436705) (lf 14832804045) (lf 14832804045)) (node (lf 3506473) (lf 1071934784021905422) (lf 3506473) (lf 3506473))) (node (node (lf 89464347826477860678565896) (lf 1144024267454660680) (lf 945864778902454314) (lf 89464347826477860678565896)) (node (lf 50033081294923) (lf 8043744273325080887326) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 8559919828922833928200) (lf 15369543845) (lf 15369543845)) (node (lf 3211625) (lf 8781713106670514438158) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 581671) (lf 3473785) (lf 6125057704176870785044) (lf 581671)) (node (lf 163831125229611) (lf 1135023665269669972) (lf 1044942872669356082) (lf 163831125229611)) (node (lf 100344237589254090412032012) (lf 8043618178033072422952) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130857723322570) (lf 7453151213295266594824) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 82209907429036952849072140) (lf 900809545872900120) (lf 1044926379994693654) (lf 82209907429036952849072140)) (node (lf 3959857203) (lf 8043591143241168617488) (lf 3959857203) (lf 3959857203)) (node (lf 5436416017) (lf 8043681238323460374586) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464107210014928) (lf 7748542312855034740744) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1270064574955225115) (lf 878296496611885096) (lf 7453367395972985421850) (lf 1270064574955225115)) (node (lf 8389107741) (lf 7600770212876601507868) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 9932382228) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 1062926485121482764) (lf 3514795) (lf 3514795))) (node (node (lf 999903581619609742) (lf 954870335466537012) (lf 909818389160411174) (lf 999903581619609742)) (node (lf 125907840344261) (lf 6420223629252828135454) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 409633) (lf 17114587355) (lf 17114587355)) (node (lf 3408193) (lf 747675606824828942) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597722763) (lf 3473791) (lf 1062930883167993876) (lf 9597722763)) (node (lf 846773498580074636) (lf 5756068777307456864272) (lf 1062964968028782642) (lf 846773498580074636)) (node (lf 130306960629901) (lf 7600869300864496861228) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 8559982879317617229832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403094675) (lf 774708756574732316) (lf 115454224252950) (lf 10403094675)) (node (lf 1499191) (lf 7526974227183351070744) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 8043735292514105196622) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114800343) (lf 8707502790911056789516) (lf 17114800343) (lf 17114800343))) (node (node (lf 8043492070650799079562) (lf 963862690173468712) (lf 130852219371546) (lf 8043492070650799079562)) (node (lf 4228309039) (lf 6862963500321660567580) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955624935450) (lf 738675003700289562) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3375385) (lf 7748542315054057996300) (lf 3375385) (lf 3375385))) (node (node (lf 160532187676709) (lf 1135007172595253302) (lf 8707755006783841157158) (lf 160532187676709)) (node (lf 1646665) (lf 6862972508620426952734) (lf 1646665) (lf 1646665)) (node (lf 663585) (lf 1071965570347876385) (lf 663585) (lf 663585)) (node (lf 3162443) (lf 9529802766) (lf 3162443) (lf 3162443)))) (node (node (node (lf 112711552835723) (lf 878300893047848976) (lf 111060607123476) (lf 112711552835723)) (node (lf 105015105872015) (lf 7600761199080276983824) (lf 8781713136357328388164) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 8043708252224643252268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 7231871349203642138632) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516339658901) (lf 963877533110681628) (lf 13556596758) (lf 99516339658901)) (node (lf 8120639513) (lf 7600770210677578252312) (lf 8120639513) (lf 8120639513)) (node (lf 14832804051) (lf 639588115115261964) (lf 14832804051) (lf 14832804051)) (node (lf 16712016089) (lf 909804095509020684) (lf 16712016089) (lf 16712016089))) (node (node (lf 86322065875085) (lf 927836092177694764) (lf 909817289648783396) (lf 86322065875085)) (node (lf 516153) (lf 9371729701549977747484) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 891802896977936420) (lf 8389369947) (lf 8389369947)) (node (lf 3473695) (lf 8559955861018387841038) (lf 3473695) (lf 3473695))) (node (node (lf 100066833784994) (lf 927851485340483656) (lf 108856349179946) (lf 100066833784994)) (node (lf 128106595147913) (lf 7896044219945569435678) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 15570575464) (lf 1925315) (lf 1925315)) (node (lf 3424599) (lf 8781541969884674048014) (lf 3424599) (lf 3424599)))) (node (node (node (lf 96216999387275) (lf 1116982327450206224) (lf 747687700647411734) (lf 96216999387275)) (node (lf 7583703085) (lf 8855148803294062952464) (lf 8707908153360427843666) (lf 7583703085)) (node (lf 131406606491791) (lf 7896044232040197341236) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 909801896485994504) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 837759151492251678) (lf 8781397861293667696666) (lf 13745439023113)) (node (lf 104466222637210) (lf 7600842268271616311320) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384967) (lf 88520215838734) (lf 14564384967) (lf 14564384967)) (node (lf 17114718399) (lf 8707601870102859120652) (lf 17114718399) (lf 17114718399))) (node (node (lf 34636696870935) (lf 927837191689322542) (lf 8560235096289913225252) (lf 34636696870935)) (node (lf 1548449) (lf 9371783744745506291740) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 909818394999078950) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 7305604285601620901902) (lf 3244331) (lf 3244331))) (node (node (lf 128104447402149) (lf 954875284275494988) (lf 13288128554) (lf 128104447402149)) (node (lf 120410416455883) (lf 9371927861033094037534) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 6051171642093026263048) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342701) (lf 738671705165316116) (lf 3342701) (lf 3342701)))))))
set_option maxRecDepth 524288 in
private def p33981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2c1dd43b987160ee2264c38f0991132e1c784ca88170e342054113835e044a086c1af0219043e0d7810e83bb06d40ee4405871a1012204c38d0811077e0da81de83c306d40f041db836a076a0e4c1b30391072e0d981ca838b06cc0e241c78366071a0e6c1b3039906660d58198833b06ac0ce47038e1a1c0a379c70f0de50fbe0d883ee87cb0e241f252ed835e4dfa972c32f25c91e860fa83710f421dce40e87728f4f0dc42e092ed0f4d4e762bf84408f3b1e741b8539b86e21ea43d3448b88fa0ef2242c03f014a01b2137c48b0b8e1212135c26b06ee09ba9ccc225043920064138800a72f01ac092808ea567312c59f804f151532e61e0839695534acc10e4a9d953a2aa403d8a76996f01dc03c8bc698e731cc65c865b196d2a9e5f58aa6a72b069406582db02091ac635885e2a7271c2c14185ff0d1905e62e985cb065605e29c8c29101710fbe25a829901750fb61f685d107dd4e3e19986f2a71b12ac2b885d68d171c2c345538b896602e29c4c2790d114e1e0d68178a70b0a441225383863e1ba29c0c7590e7d0f962f483e4a6ff0b949b6537d8bde0e92223c5c30b8e111a9bdc5210b4612942eb53798c3219f29bbc393092e108a9a1c5c12686063a9bac1a50622046c0ac53738a2203d40805371834a0c6c026815c8dd71c1c2b286eaa5830e3c06092c0a6df010c202536d8a4a043a1d3c3a3074e17bc2235333a6660e629b5c2dd03ed4da62179367808601aa99fc0cb0ace4cfa9b2c8110e6b1fcc39a5363850a128404f533780824cda9b0c0430082154a9afc5e70bc51e0e2fa878297d315b49a48be90dd532d60d9935697ff15b418f86eb02b22fa641987578fe61d5a5bfcbe917362dfc08e8b2c97d32ffc5f4811919691d8e1ce844a8e431c843b152b5a56a1a325ffc11b022e2ffa96bd2d714d2014c54b52d7809e01445a747518a2a069416f80cb020a1d440ac482b863e15b437392d710554d762fb83a68eeb203c3ba533f834e4cfa9adc04100154d661b881030f421d0e40e8742a6af02fc00553558f420dc29a9c1a7020a028c9a8c743103a1cc260ccc1902b54d3e16f86d1020a20843a3c7f30e8d4d3613c868ca697011c0055349863e05729a3c0c1098d4d162e0809f0e3a1fba9a1c7590fd11cce2e08743103a1fb238ec71d0e651f6e403875990721d6238cc7190fb6135a9a0c3890bde0ea299fc1050ea2057299ec1fd25a54cee308820ea5a706cc96940e581ca1ad236ac5c10daa4ba43f643e587ca0e9299cd32703791cde3908736a5a717d40e5481b834a4b4a38dc3710f421c6c40d86d0a66f030c0055335872e4cce99381ba901b039415e47518ea220b43a046558e3a2032328c6550bb219423dcc81f101e1ee23bcc7210ef14cc614284a10d194cbe18c86eaa65b0c7c2b686d50dd64cae40c9329905a20aa993c76d0f631f9c3d853258bda178a991c39d07d11d263908748a6434ae440c531f808a051a94dc38f25354c76061804500154c6e38685a90bad4c662ba813302ed4bee97a92fa969b4c64189830f16994c6659f831d16f94c5e1b886d325d21e821dec38b07794c262559308a62b30640ae412d826204b40055313808201b2971c5c125c6135a988c5c10df220dc3f44143835a15d40a147938e321e4c158530fa5ba4afa986c1ad064a0d2c1c352eb86a64baa947c38106ea4a3a985c5eb03954c261ce83ea828716742eb4141828600040a052f3871212942ce930325e6175c1ff852707511a9638984b10d494c1e1ce85770885181e30385e2a60b1c4c35253038ade15c41d45301817e039a3cfc79f06e14bfe3408662a5e7129497985d6a5fb141c1f84beb97d601e403b8bc097d72fac03a8c72a5f7078410652f987120e9a97bc6f925bb4b741b852f5836606d410652f387a2120a978c38b00154bbe0208068961f1c143848b0ea5db1c843fa52eb83b20b2a974c71b103530662e08751105a1faa606cc19068e30320aacd7302a91e164168784a5cf18742f152e5835a15fc0338176a5c71fac3f8c82d0fb51c7e38f87f10b814b862e284828fa31fcc3e852df86e24af496ec79d106f20e441b473d904e1cf296dd1850a7645f296cc82d0f254b5e38c88190da14b561478329038208fa969c15d05621d4c3cac81d0f294b462f285e2a59f0ca41478386821706bc08541978356065a6b9c75706e21c7c3d24d719ae235cc1c352cd86960bfa965c38f09c61322964c3f925460872088c1af0a5e0442963c1af02214b161c4838d1e614b0e18f92ba8df71c142c886faa583139c26443b787160eda95fc7050b2a1bea95ec7050df54aee383856d06e205743cf92b9905a1d4295bc70b0d164ad61b8880d101e1e8a315c7070e1618aa412c5f50bc51f4e41c87d28ff320943fc52b3a5460fea3c1c2bb03991c5e38b87828f870ff4951821e8eff20543e147158efe06ec38a87688edf1c5c3b752b1837e4abe3b2877aa55b094410d40d38296034a3b2c8250ec94aae06d800a8e472094391479190061e42954c0a5254f00fc04952a5a53a0e5a951c7810f8f1f9c3e352a188264a7e1fd839b253b1efc3d5c8250f551c46388870d0a0a1b1a94dc4e307514a6611684170296016294bc03f00154a56209839aa52720543bf529184a2087a947c1b504cd4a3624e82830bfe1a2a945c3b507d1) (ReplayFast.packedGroup 6 0x169c0cc54718b460e1a9cac6770cfa4e540ee546f88260fe2a36c03f014a1214035832f02e951ae33a80870ced51a6312945ea7cf16d42dd85bd067a4f9aa33c337059e1e7aa32c56d28c74ca4374546185b21b42a2fc27f0d11055e0278156a80f025404985a706aa501aa2ec1b300154fe621693f8a8b70cc432486f2a8b30a6405e54578a62043aa2ac32d0de5514e2ee8612a6f71a3c9bd938d86b619d29bdc68f0cf13f062b885770991081610282c703bd1c463888fc09b271c446c942b38e220aca986c71127194bce388937a9bbb1c4497941438e22050a3d4c7110f51175e388930c870f1c442eb43098e220e1a183c30706e60c226e2c40d089a101a6d1d43917f934f608c8b7c8e23368c69e86a71bba1c4400e8dc4a6734ce41cc533d8c064cf4316545183fa077aa27c59906924c42a26c59906921e9a652cb8917e2045c6524bab96262edc08d8baaa897029401b5449a87e0562a23d43f02b951160ad934728871c743aa5441a5d21b42a1fc75710661b9aa1ec2df0a3a50ee369868b0caa207aa1cccb3022e2e62a1bd2e90fd550d638f88210da150ce0af80bf01d950c63fa862ca85f011c04b542d804e4d4aa15c24100d150a60da85e2a84f096c3f45425906e1be2a11c1fd007530660d2831b00a63062a10c71d0ebd507e0fe81c8a83b0e5c3d5877aa8370e3c9fd54198c32178a9dcd3b907f1505e4a2894b0cb62482a0ac98f0cb22622a09c38b036a4c92a08c3b50d8d4fee0d993fa8e2b1c5410e540fa6521fa2a06d31926ca4d1aa05c3ff0a9d502641b92bca80f01140cd5405881a1942a01c655107d50060fe81dca7ff0f0499a53fd8c36010c21a8406a7f717c42f153f98c36101a9fbc17302ee0cac07553f58af60c940bb53f38ade154a9f8c32f04894fbe14686a0a7db0d640ce53b3a766086a9f5c44f07f14fa61df83baa7cf1b9c994879ea7cb104c1cd83fb099a14d426453e38bd6082c1ef93d303920ee414993c4a67b088499e5337871e4cda98ec38f26393f061948287070d364e7e08d9304ca0e1a792c41708263c929f0c52b021d4f7e14986a09c7f0f0c71f53dda1820f0485c53db894e0ee29ecc1ff03b94f5e33c829901254f5623e83b90d4a19e29e9c5eb04160f7c30a53b9a7721f229e8c39b099a13229e6d3cd00d50f5e1eb83b8a79f01ac14393cd865e0902270c0c109c2132294dc5f325354cbe1df932ea79707ac6fb53c985de083a9e3c5f307494f1625386a0a7871a043014057872e015c9e0c72b0f654efe1de83bb089a0efc9ded2a507f14eee1458268a7731c5c10d53b7879e0ee29dac1e903754ece1fc865d0c594ec6206862ca75f1d841b847ed8fae1fb29d6d2af04354eae1c485e90bc54a7694e83f8a753089c0df53a7849e086a99ec1e3039138ee1e48e3a856f07f40e242b3a67a07f415b81dd03be0d4c1c341fb856607ec96953a58a6203aa9d1c58106664e1a40cc81904b74ca437341f984b607e40ee443b88760ea29d0c355033d4e7e1139390a72b129c9ca532fa65e0ee29cac29726094e4e20984d307354e460f881baa71f098c0ee538b87720efc1cb538983c2077c12581e30e2a086a9c1c67f0cf14dde10081dca6e71db43c093578376086c341c1e304960772111c683044618b29a7c71f10814d3612b878d0f454d262fb83a8a67f0ef4997c44d07f14cb61ea8036a62b19543f652eb834a4c520aac1a502a90e9e1c483a690571c1c4154be9834a2fa240dc31710354b3e383932ca5871c249a752bb85c64baa5ffc1a5257520e628b933e8ea3159c3a8482d834a2ffa413c1a52585207628b9394902b1c2c9c4480f834e4dca401c56326ed1fee38393828fef1c2499747f38e164d323f3c1a526911f9602093568f530ba496746d38e121b4a0adc1a502b505660d2815882af06940ab415d834a057237cc7050df11bde38286f6813706a404d409d83520272368c7090da11b9638386e4814706a4051409f8352027a343c70b0d0d1a1638586848d1b1c2c3464105834e0412080c1a70201040e0d381028dcf1c1c37346e38e0e1b8a374c7070dd11a2638586888f1f1ea43c7478b8f521e2a3ddc7f30fc91e6e3f987ba8ec31fcc3b0472b8f361caa3a6c7e70e991cee3f3873a8faf203c3eb47cf901e1f3a3c6c80f0f191e1e40787868fbf20743ef47dd903a1f723dbc81d0f6d1e5e40e87968fc720b43f147cb905a1f2a3ccc82d0f311f8641c87e08e97200c3a5473990061ce23fac8150ff51c9e40a87268fdf209c3fb45c18fea17023f6c7ef0b811fae3f685c08fd31fac2e047a58fd217021b8c7a506e11e8e3d183708317068c0c5418d834606320c4c1a3031102860d480a0831f068c0c7537f893a4e4a387c70f271d4df60d89390a6eb06c49c5536d835e4db29b7c38926f94d8e1c6936ea61706cc98546eb86321baa9a3c1a926c54cc62b09374a6331c2c9985309871e4d1a981c38926054c1e2939308a51b06b498c471389564c1a05ec1b1017902de0d880b6817706c405d4175835a05d21d2c389074902e60d880b882e706b40b94171835a05c20bbc1ad02ed101e1c68406833f06ac0cf419b8356066a351c7130d451a8638986a08d3f1c4c34f43a387120e8a1d4c3890751131e1c784c6898b0e3c26244c3871e130a386c70b25190e861c483a08777)) (q (ReplayFast.packedGroup 6 0x6b45bb81ab17c206841b8879f0e8e4ca42dd8cad0ace145c06587a70302040237bc7470e6a146ca9945bb8d5650e42b686e6850306c45528281050a307ca8a8cae849306c40d581a12a2e1bdc08b831114fa09242dd85b50a2e146c28e8bf517da2fec398874510564e6c1408285175254d45fc482b83560b5c3578bd08e8b06ac41a86ab2a6d1cc60d581ad066e0cf45ea86c116fd09260d586f7022e06c453e83112a2e06840d6882b1752009414082db17322dfc65b8bf90e161284663833717aa1b045fd85fd04921cc4051424985b60a0401281ab035a0dfc1c2804b009a052c5d5810504921d140db877526d5331e16d8281004a0dc45cb87352a4d32de0d881ab14fa06842ea83850d4219a49a78bf3012a2f1c24a8cb70672331ca894b99aa2e0b6c0d881ab022e29f41408025062206842ea83850e0a0cf45cb939b06e2052c4218735014616c425092bd17f2195c350482b83561bdc08b81b114fa545c0d081ad29c620ac1af82d105be0b5c5ea8bfb17a254545fc84a10d822dfc3618bf70b221be4420871f0d5a5462415c6f7022e06ac0d68b99066e0cf45ea8b7f2a722ff40d586c110562feaa9ec5c906f21c0aa9cc37f0b9e1bca9a7c5d5070a19ac3504b998dee045ca7181b1035629f40d081ad06fe17542e78385173209dc1428bc717f21a84a9a86570cda19ac5f68bf316fe127c2ca86f3257a54649a74b998dee045c0d58b9917a2545c0d88a7d0342538c18893550e864e6c41a95390d6654ec5fa4b9983421bdc08b94e306224d543a1951701922e64082553b8196008c08255398dee0c4408b81ab2a3254de3738bfcaa6b17541c2860d260954ce013849f2a5f0414a93c14b0145538e0d5870b0e122fe4a8a8bfa97331bdc0d581172a2e06c40118a7c972f009414094e302091bde2e7837f035a1bdc3798b988def06ac0d68b250676545c1899527172e0b7c28e86f68e371474a6146f78e0e06b40d88a65035606842ea871b0bf21b4c40b8823106e4e6c13e8277050a2d245ad8b9527be19ac32b86f716fd1c6e38381ad036229940d085d5070a4c1438d8b94aa4f0c4c38381ab035a2c9419d81b114ca545c0d085d5070a549c5bf8de32a5e4c146ef8b950d020a1437b883b10864ca49cd86e705ae15945b395318d5e2e42a97c1ad03622994a968cdd004e00945c1860f167554b60d881af2a56183c01a552b836206bc01b5529807a009466e5527835606b459295170d822daca92c0f31a75548e0d881ab14e60a145f14b7b835606b45f2811916f534f60d581ad1a7954860d581ad035e2aec08c8ad8aa3b0c7c16f851d050a547439b87492736060c0bf951fa68e052c080471b850a1c6aa8ec8230da1546e5cb811717f5546608b856d17f9545e0d581ad035e2b8c08b8ac68dab0b7c28e86d4aa2b17541c2860b2609544e050871d0f454ebe07982d1275e063a69ecd3d17cd544606c810eaa1f081c0ef803b0c2e0b94a2b542b870a0dfc0d681b1285552a6a8194a8aa1b06940d481a3149e00bc58d4d25803e00746924055834a06a402a550b8aea05daa84c5a70335541e01d80ba89d313a42768386aa0b10b42045503877612941de52b1a5620872a80c329057953fe1988287047d4e4620484a30815180e1e481f12722180c3f78766a9fb129c35154fb87aa0eeaa7cc4cd01d94d76121895a8ed71874205473987124d72069c22501a606fc39c876aa9ef041c01a54f58baa173c22094f3836206b403553ab8baa173c9d585e30bca112aa78c1b103560242a77c1b1035653b62388090a9d714141de54e983d24cd2a73c6d70d6d361e6c383c3199d53960d881ab011d538e3a19354a9c316641a4818ca9bf0c7c37354dd9996003c67b54db86fe0de41804d2b801e34aa398c6d325d21cc2a6bc5e729ad536606580c92671535e36b8616a9ab0f241e08cd2a94712a4a5154d385d20b840ef54d184760732a67c575270d091e1ef83b88487090c1be824680af105402b54cd87020dec17081cb038a17c412254cb807600d429084b3070d532600282950512024aa63c28509421a2a9a8c2df0a3a040c9a880a0a98b01d41a2818e8823103c20887ea842b0b8c14481d90429530e16f86d0a98316b40cf54bf8a4e147c1dd54bd8aaa154c2ce94bb8a020ef211cc5c30b9a121a119c23304720c22a5cc61b27f552de01f825f011e0d540f054b5808e11c420353dba92e4f6c35154b387720ef429083f2a9630a34a3b9497077152be30e8477080d52b6253869ea95707f42f593d90396507c388c1df06a60b843885423806a4dd4a1154a987e60eeaa52d4a52952115422b9226a95348e4228922ea2370d742d6819ca233446488d8681222d529e2b986f2a8a30adc1709450a94b3f347e1844f1f89528e14580870171528633a867d293f0a34982549d87720ef4a45c59b2915526e340862ca93315fc9c3472b8e561ffaa4bc4b10d45525613181e0a43f48ac1e1921ea92715dc1c3444983920ca40e544458892173422254918b521c0aa47c59d0b46132aa46c20703b9522e290930ca91310ac1e88386a90f0d542d3819ea90b0d3c0cf54838b5616b433e5481851e0c8c184547f836206bc0fe8034a8fb0c0409e547b836206bc01a5479a8ee129c351848104de0a642d5808ea8ef129c336828d0d4551d6258869ea8e7) (ReplayFast.packedGroup 6 0x6ac0d68b190692163469e855f17f21b8a58bc095028218840d581ad0236047445b88b917a62dfc2c5833d162e2cac18986e58dca2fe6a128828962f06ac0d781ad15621aac35680ef16422c5c5f3c0cd1a412e560d581ad172a045c5fc4bdf8baa0e1436b8bdba8321a8a5e9c5c906f22ccc3814b9782822e5c6584b99828206ac0d68da2972f06ac0d6951a96d305040d581ad19222f4c08c8b6896fb010c2044b5187d200da599c61926492c6e28284ca903b1864968476b88ee1daa40cc2850d111e961c693fa8ec717542e7838d071211023a4d443014519c62af853e8b63082c0e442db85b62e5a24ac5e705031b5c30842778bce1b5c3094249849e4ee20c3c45504a64ee20bfc2df0a3a4c5a04ac095028306ac0d681411a99025612481ad030e025408e81b10356046c527817f164e1284142870b035e2ac40d095391656157c18986e710661c7c28b85110a3a2c845918b290d5e1afc58b8b7f05ae4f9a124c187035a06ac2e483790b162dfc38181ad030e025408d811d0356173c1248313061a2caca2a8b16849302540c3811d023606ac0d6858b16fe162458f8673162a0ce432b81af1562161c59186bf16520b7c0d88a4f02fe2c9c250828503424adc2fd8b1b076a1b146e181e1003e36120bfc187012a046c08e81ab035a17541c286a102fe162c2c48b7f0cd22c7a0bfc187012a047408d824902fe06ac0d6953916560c4c2af87070342509a124c1ab035e06b4558851b0a3a2c6c1248b2882ff02540d58187023a046c0d685d5070a1a84a9c8b2b06261c1c32b81b1149e06bc55881a10b62125424f8b1f16360a04336824916fe2c54594833d04ee0b7c96f4095830e06c40d581a1035a0dfc2ea85cf070a548404a8b1914e633240bf8b7b05be19c42d884a1092a2f8c5ed86a1050219b4379865716fe2efc69e834704ee0c7c96f4671835602540c39521035a2c640bf8b7b0a3a33242b081a10ce22dfc2c586d58e3e2084a614671830e54840bf8b7b0a3a0b7c66481ab035a025458c8561034219c4a1a46b18e921cdca974671830e05fc5bd81ab035a025447f890106fe173c1c2858917b60a045f186712a7a19bc3798de31bbe34f431285fd1756178c5d081c3048119c62fc80950356061ca90817f16f6147416f81ad16321584a9c8d3d063e16ea140c5d5070a19a4350417f999206ac04a8187035a0a04338817f0b0e162c5ef86bf16fd19c60d58095035a2c640c395210a2e144428d8bdd17be2f5c35f8b7f0492548c33886af0d861aac5e48bd31a7a0c6406482d706862ffa338c1ab036229cc0d68b190baa173c025804f0ec62f62124c5d5070a0922140c1ab036229cc2ea83850942127c5f18bd704931824982417f830e06ac0d68095163215840d0871f0b8220cc3a48187035606b404a8b190ac254840d581b114e606b458c94df17ce1aac3568bdd17920b5ca9d409586fe173c379817f036206b40c3811914b209245bc84a1035602545bf87050b1a54840d08d3d0abe378c6f386811bbe0a0436a8b7a850306c40d68a592a5a3374013802516da183c599417f836206b40c3811914b209245bc84a1035602545bf870502fe1634a9081a106fe173c32b92bd10821bcc69e855f0e3e14745bd883b265221040d081ad0abe1b9c38f83190a2e2d843578b72849306ac0d6809516fe05fc0d88187023229642c695210baa0e140d786a1260a195c2fc92bd107a4ba40c18b7b2a2a1824a948b3283070b7c28e86d2812b06c40d68187023229640d585d5070a060c5bc86a1269e19a45a8809500ea34520c1c1ad030e0464a90818304922dec360952516d109260d881ad023229645a884a10e161634a9081a10a3a09243d2875901e25312124c1ad06fe173c2af86f316f9060e0bf81870b920de438181b1035a046452c84a10e161634a9081a10cae19c43398b7100ee09240c18b7b0d821afc5b48b7501e614449a141838a3a060a124c1ad119a232c2af855b16fa1ac45b94183836206b452c84a1050a1c2c2e981a10baa1c7c3d285c110221f4c39b868b08be02842fc85fb075600841f88b6c82ff06c40d6818702322964a9081ab06c20d240c1817f068a0d045bf8b5116d24d3c3608b7916f612840119350830f06ac0d6824917c2061c657828106920d145bf934f18e10a060d6824916ee06ac5f085d5070a061c65786a12a7250e418f856d0cae06bc58482811962147416f8cc903622a940d0881916fe166495e884110861c7c9cd849504ee32ac3368c70903317541c286a103622a940d58be103424d3c3348c71195609dc2cb84950f4d16ee40c86d2830f06bc1248b09050232c466481ad16ee06c455281ab17c206841bf85cf2a3a1bcca1c4101830e128414287a706e2053c0a987350e8e4d1c0be8100830f0a140c3818503020dc439a87472a3d0a066648249035e2c240d681b1154a06ac5f08bfb05020b6c16882d7183e324464095150d8232bc5bf84a10b3206bc58481ad16ee06ac5f081a10d5e1ab465694390ace145ca134281849232dc5fd8281035e2c240d68b7703622a940d58be103420dc43cf874726522e6460f8025103a16ec6564b99849232dc5fd828103622a94a8a8b99094232ba65bc1ab17c206b41a4834116fe1b046484bfb835a09245bb81ab17c20c5c18f8c810d5a50e25ccc1af1612))) (q (q (ReplayFast.packedGroup 6 0x4040a080ef023604640d58be5162e34f418f8561012a18843748835035a17b447f890117fe2dfc382814f03424e6c0a9834316d1054e38285ed0356240447f81a1070a0de49cd8347177e0764a0c8268829f03bc0a08101023206ac08d81af15b206c45398ba1004a51ec66e410181de05045fc81ab035a2dec08e8b2881df025408080ef028206b45bb81b114ca0a145ca827d169218f431a88e111c6178a0a6c17d030a1ccc08140ef835606b40808b25035e2b1c0d88a6516ee23844718141012a0e0c1c2814f029a05f40778365061e0c345a48b670c721ab45cb851d02a6040c0108025004e2cec0e08b8282a706b4080814d03562c940d88a6500ea2d6c03b8b8d042a2ddc0a08b7f030a0ceca12873e82a3147416f9358829b06b408081af158e06c45328023029903be0d781ad02022b1c0a780ef172e0b7c3848b7703562c9419d81a126aa4ba40d781ad02022b1c077871b172d03be0d781ad02022b1c35686ab16ce2e440778be6829b06b40d8810114ca0534050872d106e1cd45bb81ab164a0cec0d78ac7028205445cb935101e603d40c08b6b17261be43628b7e82a3053c0d6810116ee06ac592833b0342054c6648371061a05420a9c1af035a040456382d702a31ab45b3414f835a04040d58b25028205445bf814f0b5e2ddc5cc83130676025431086e482a306b40d58101164a06c45328151171a054c03a8b5b042b19cca9e4153820206b40a88b8d1732053c2b28b91035605042b48ca50b5e2ddc1898707029a2c9419d81af158e06c453281a1275e2dac3608b9705be1e8c1b8871d0ec202840c78021004e03d45c18b93076a4c1a0a8c1ad02022e640a78565172206ac0a08569194a16bc5bb83130e0e0534592833b035e2b1c0d88a65034201dc9d78b6b0d822e5c16f87a30e3a1f5c050809f0042009c0258b830e264c1c1fa83ab08b5053e5cc81ad02022ddc1898707029a06ac592833b035e2b1c0a080950c4206843748833106a4e6c16882df05ae2dac5cb8b670d822dfc2cc871f0a2e54c20a6c1ad02022ddc0d581b114ca23844718141012a126c2508ca5172a18cc99241018282025431081b103560404a8b811714fa053c1b6814d06be1cc45cb851d02a22e64a8c87fb105e20c43a1871d02a60414081814b002a026a0a9c1410202045c0d581b114fa545c0a7836d029a0d7c04a862102a254645cc87fb10661bdc5f688310caa0ce45e3833717aa00840128ba9042a17e43069319172905460a081012a2e045c0a7836d029a1cc45cb851d035606b419e8b7f06722f1c19b8bd505f206c453e8311012a18842e481a10baa054c5ca84a108462eac3248bf1009e15ac0a888110e6a1f4438f809f0842114c03983f517e619cc2434151836206ac53e84a10b920de40a8881888471284026822f0f121e1439a880901461a3401080250bf208545d441538b920de40a9436d836206ac0a08101022e29f404a81ad0e161c1c5ca8bfd0c7e19045f88071009e33120a9c66b0e05053e0d881ab0282040408b8a7d050a2e5404a81ad04fa2eac31e8635122624542f1414d8356050408081170622545c0d0814d0b6a145c28e8bf5172e20ac9cd8744829b06ac0a08101022e545c04a8621035a053416882df05ae2f545cb8bd10d822dfc3568b992a321fec41488370df216443618bf6829b06c40d581410202045c53e83112a2e025431085d3034206b42ea87a327361e7c1b887870f9e195441a92b90e8e1bdc5f6814d198e054c1b687a72a3215ac0a78567194a04145fa863f00420e745ca83f30bf232421b6c1410202045c0d58bed0622025431085af08b21a245ca836d036206ac0a08101022e29f41889517012a18840d686410c7e2eac5f8804d04624dc4a6c842288b301cc0d581410202045c2e481ad0baa0de432b845917e612241da8bf70b221c0c5bf415383420404188879f029a4e6c41a87a30e3a06c40d58141022e29f404a8621035a054c04f85af009a013c5d58ca50c920db63748b9882a3195c381414d836206ac0a08101022e29f418880950c4206b424d84a1194a2e5431f9465173104060a08095036206ac0d081ad0baa0e140d789d1139e2f845848aa5029a05441b68b970e1214742f68bff16fe0d240808caf0c0e17e45ed41538f461e9c38e8153013d181e3848621259e1b4c65988230c824e6c13e8c5286db050465b8151029a06c455281af161206ac5f089cf13a2025431081a1035a17b45ff8b7f0e0a0db4657828502024e6c2da8517106a32b437486ab19650db604a85ed139e27445ef4151829a06c455281af161206ac5f08141012a18840d081ad06da0b4416f82d716d22e5c64086c116fe166435686af173232b42b6851701961ba45f48833009a013c38f8c53194a12843218cae829b050404a836506ce0c6c0a88317029a0c7c6298c8119661904657860703622a9425081af16124d4c28b851d195a1abc5cb460798a6025431c8c8103622a940d78b09139e27441c18385004200940138c1f193e07060e08607042d32ae374849b281d324614284a125692ffe2e4837928321c0a371c55f0dc52fee250931526312c5e0d581ad02822c5c5fc81192a4206bc35586ad01de2f740658d2097f3050458b9521012a18840d581ad035e232c4668bd316fe2fe435586ad01de2dcc5f38b6097f3) (ReplayFast.packedGroup 6 0x1a29acc1fd271d4d562f3908ca6a70bec10e53518b42066a9a7c01d26871a9c86353178d4e3a0a97bc3c11ca53f7605280010bb211dc2058fdd1efd3e1696892f7014f179c00085d9080e3e146c280c118fe021c05393150026007c00e8e28a62b07740f082e3042d3e1600085d9080e2df42ce80a51f0a01ac63f816b01821542988d16303da450a97bd2d125ee1a9c983c013003a38b297bc4b9000217642038b7d0b3a02947c2806b18fe05ac2a852d1a56a3f82967c037258700d41df81e326692f8e5f1862ca56b00747bc4c7f80023e14036806b065e31fa7f2c6a71f9d3f7600083ff026e02427c2c00116fa04bc0354f7f87fe337269ec0a500022df469e946c873f32ac2e185c70b8a51b47b2839f07d217942204f65814a3d926f3c001014a379c04785ab03360dcc1bb824117fd379e0528f4d094611042e58de707d2098c12e944b279200e27b2d44b0843108401c4f4d814a00049e784849bcf170c2e684809bc700042ec85a10b3e025ca4f867499bb000466e4ddfa8621eba6d1c01d21c93616009801d1c6534f62ba806a9a4300748704cdd814a32ac2d0809099930a2c1844cc7a1b233160078e9c996f4bcca254cab800232aa659c62d0bfe06ea658c681044e18b2657c01d212132ae05292a9012232961ac819a993f078c9e14c9199223e8c00d8f6e9923007400f8f6898ff05d4033857516f9307e085810f0a5e00e260cc5c30b9614225ffc06900da15fc0ba4bfd887e0e1a5fdc59d27e52fe60af80e897ef0a4c14c806c97eb102c203859b0ae215425f9c3df00752fc6194824097d314949634be7835a06c40344819834620625f2c1bf0c5e2f8e3fa876897c309840f04bdf8afe01a25edc34b06112c262148b0897ab11b4a5d4bd387b200da5dfc2ff259a2efa5e8c4fb297e131a5e3c40b272251c25dfc34d03c12eae2ec826103c20d5c33e4b0398fe2f2407a8b02975316840cc4b999f023e142278f7e972f3db47b582fb1ec92e56035832f00d92e4e1ac819e97071ecc1cd4b7f86b61c0a411c72110452dee11e823706112dce254848896d714ec1fd4b6988de102ca4e840696c30f641dc4b5b84a23eda5a6c56f0aee1022595c0c11e992c9602184630852101a58ec56f070d2c661ef83ba962f1b743634b0988660e1a471c55100452336a45840a905b14941db482b851a099a40cc70528991fee0fe942284b70c4c12d414d8a2e05323f3c70b17f51f3e0d48c9082ff069c0bf42db83520b6a3d1c1a3289d1e262b58c18829f0cdc0a74785861a519a1e7c3cf29111e0e18f8be88e8b069c961435f89460d7a0e0c2850381050613c81408e830b8ca66473383664d720abc56b02ad1cc6383882c8e1f128440c46f78ada537a372c52b2a211b5630d9504842717cc27892f88423084c1c082108d63011ca76463d85ca043a31ac61926f518ce114821a8c0f15b43fd45f78ada1f9a2dbc3552a1116d602394ee8b5f17c4a68456986ba53022b2d47f2955157e25a94588aaf0bcca2b45558afa516a22dc5f7074911662c0870e88a706cc3c14423801600dc05f842185de043a1b6c4a901710d9e1c5942886cb1a3c309435f894a4f1a10ac37707020b2a0e0c4a1013e4d9440c41858aae170c2aa41818a3217ec3694151850e099a0a7c30d059e1e8a0a0c65d0d1504067ee8ff5089e3f92078c28906a6076413340ef87020df415e40958b3e1c0a011c1ab035a05040788b7f01de008c08e811b012a22dc45c8bd281e304040a080ef0046046c0d581af035a047455882df0a3a06c45278709012a18840d0858b067a03c4595855f06261ba441988350e3e4e6c24d84a104fa2c745938643175503c6011833d01de162c0808141023606ac0d781ad023a2ac416f81b1149e1c2404a81a101e2157458e863f0c922c9c5d58285061e4bda078c095028203bc011811b023a03c419e858b020206ac0d781ad1562147438481a1262103c60d681b10356293c24d84a1163a18fc593402381de06ac0d68141012a17b4078811911fe24045ff8b7f0b1606c453985610202548428e87090342008c24d86d4804703bc0a080f1023206ac0d680950bda23fc4808bff16fe162c2b081012a420b7c28e870917b2008c0a786330bc5053e0d581b114e606845f195230942053a0a6c0cb020a135c3f88740804706ac0d8802314e503c60a080ef2a4206c40d68a59004606ac0d68141012a17b446588cd17fe2dfc0778b190b1a06c452c81012a420b7c28e87090c420684078815116f205341b3827d167e190c3208b6f195634f20a6c1ad034254840d88a5903562c642c6815116f20d240c0814c82a30a14250814c81e306ac0d68b19028202542f688cb119a2ffc5bf834901de06c452c952102021c240d0855f0aba156c0c28d3d16de2dcc5bc86490d660a1459f8b61062a03c40a84185835a157c2ae8d3d0c7e2dba0a6c14d0b821cdc0504181836206b452c8621034216dc24d8b6f0c8618fc5a68d3d02a74e6c41a86e8829f1ac42e04101829e03bc0a08101023206ac08d8be5120223fc2b080950c4206b42ea83850bda2ffc58b8b7f1a7a162c18f86e9105220dc0a983612a464af430586570d45054e080814101de046c08c81ab17ca2c5c69e831f0ac2025431086e9105220dc0d685ed11fe24045ff8b7f0b16054c1af86f882a7)) (q (ReplayFast.packedGroup 6 0xa6414b8038814f17cc6f3801d014e42e23bfd0bf018641c2053c0a70826379c2ec85e7214e089c8608cb90f5e4a4c3bf87f5043651bc9f5862d049611349c190c4814f379c05390bca093179c82450739d22030c837c5e7222d41b62f391e49dab444c05f90469d6b48cc06191129bcf379c75a8de7003a3b542f985ed21a1401e88390aea003433406090069fbb427406090009ecf4384060900c9dab17cc76a82a9003a379c3538f6720e64fcc8544f67818641da76ac01d1bce1a9c85080c120ed3b1693a80c32261388e00d91ae9bcf00747118de720f5388e7ee83c11d8a388c17d801d1bce029c802841300320e5c84780130f5e08a4949877f043e51bc125844d0bea3b547b392a91c4d40162fa90889ffb1a9c2fa8ffe9fbb00746f385f526a9388e00e8de70d4e388c2fa906c9c47030c7114f75a4e2030c8974de78bda3b147ee82a9014e1a9c00e906f200a0bec7fe92b1044a17e408a80c7036e0e441d58ee30032004c7ba8e37073f379c1cf4ffd8bda3ff2802cec5014e1a9c7ee801d20de17b4802506f844e4dec3b687690f621f1c949935320b6104c841946ea0b7436c0619074a017416c061906e9fbb1a9c76280a7003a40247ee82fb2016403e2f6900ea017089c209908e9fbb3f74060900aa11f087496487810f62420e1d78396a013402406090daa02f405c06080bf2259405e82c80c3202d327664e80c120dd3ffe7ff80c12115403e80780c121c5420682e80c124e541ee2f685f5211d3b162f68ec5003a42ca802d0e3018641ea801d2e903053ff62f390e89fbb3ff408a80c320153b663ee84d49d8b17d435390052106104c08a80a70756006476280c71fba32e43d78013003a1c9c3bf90811ed638ac1fc9299089a0e7c76c4ec59d8a030400e9002a10b1f241fc5083814e00748565079803a426a80cc5e7203141be2f39270a00b401400e906ea0b7179c897500581861a9c7624fdd803a179c8584c9d8bce416a053c0a7193a3ad600e8eb49c8700748414c7f8bce458a053c5f51c8603040618c9d014e007476a8fff20da42040a585e7211a31fc2f6908e9da708a410e4ec5803a42ba721ce43193a00747114c7f845231fa711c5f52115327600e8e23014e327476d82251d8a030c0609071200a179c2f985ed0296430485c90c318ff106c63f93c100b13b16721801d193a42fa748c5e72479327600e8e23014e327476280c301823a4484290a1044a0bec15492b09d8b327400e8e4320ed327600e8e231c863b141128fdd0186030476981bf0eda1ec495882fb193a31fc83c4ed3844a0aa42f385ed201a3b4c8074fdd844a44d40df876d0f623f7463f9122a26b08947ee8ed3224717b487150618bda4182769cc7f0f624142762c01d1c46390c0538ec50552448c0618ed305f617b49f38ee2a247029c721801d1dc144262f685f324a941463c0829f853e0872711c01d214e4144711801d0bce17cc2f690b3045a42c488382a9037e1db43d88c7f2151441e0609002a14317cc80350858be641ca83cc5e720f141de2f990cca0a3007472190aea017402c05f90769fbb179c8704ec59dc203047624f858b56066a7bfc5e722693b7606080bf220d390e00e8e430d4e17cc85c4eb58be617d48424e918be63b72721c5e70d4e029c00e8edb072243049ee85f50bda420c861822d08364cd465c81e303d61ebc85390952526077412586329c47029c00e8ed89c330bec9e44da3806a4dd401d47bb8f7620ca658c5f50bda3bfa64ec5ed20f531fe20d8cb896e7179c88440a78be6029a592c01d20fd13061108068814f029c2fa8cae814f13042f685f50002327405380c301822dcca1593af196e31fc70c8e231b462c943408cb1003a42a2711d007001e386a70cd0512246497c9118de323e531fe2f685f516e6103406083c119721eb43d787b30fde1fd43b7930718fe38640de81f11c46007471b4e23a6f650c270cce190026388a70cc681278618b40f882271c3131fe3b78c7f055206f40df81f11cee089c75a4c7f803a40425b9c0c1075617640008b7d080e3e1463f854700e62dca6d1c01d21a1361600e90a0814f3274260934f014e4962658c22707564dec00c87691f0a1fd49d840a78bda17d49a793af014e103465c87af0fea368c00e90af1962438a66ed241247e32c48f141bd855206f264ec5f50756327466e801925a236147c24de385524fca6c2c0010bea17b4a158cb70bce5092690c6d90d8d32de21985d900023dfc2058475161213642618525196d33762f3934f1a4132762f3934f01863482260c5f5098232ba64dc0c3230913062ec80010756006496884770816361466e84c1260d2c9685c800f1cf513062f383ab0bea00649688d8508ee1764000840b164a33741f683070982503c7c2840d0bda326c748800f21a5326e1e08cb90f661dbca188de305f632741d98c9a9bc744f49cf8e42964b36142fa83ab00324b442ec8b250bda000423b840b0bce378c7c284330aa136162fa83ab00324b447c2934f01863f746c25431803a42daa13c2a9207d503e2ec80010756006496884770816179c9a7940f19ba5096875800f1d65508e2f39282a81f030c94153f385f64f9e11392b0a79f089c9b953c98f0208729d7c01925694ea68fa912505f648929bdc2a927514c5614a9314a6d7029401a535d814a) (q (ReplayFast.packedGroup 6 0x4f9c10e82a90ef63d6470e8cb3081a106c8b38eca993f029c8ff4be3814e4154154908f05f64f9c2f68f5696e70f1c0918b731d222f8c00d91a097c7048c2f6923f014e48a408a8be32466104c00a8fc7216633725f1c123014e48a412d80151f8d2dce00d83c7022a03140918b7317c6327c71e80151d6a17b474a4f4f88f611a41c34f39a0a24ac276ec50708f60ef274ace3d022a06dc09191cf1fde3a5420684151e86458c0078ea89d2b0bec08a8123001e3aa41ee8e95077a0ee428383bf19560e5c7a187af044a4a4c9a94e959baa0004226847b08d24b241c38221044a3d0c052816b00d138f609184131a32483264fcbe3024638f400a8c9e9c7b188408a81b70246005471e91c51fc648048508227001e1dec74f8cb3081a106c8b18f3e9c7b048c80b4be38246029c5f191ba9a3342841138cb30ef52f8e09180a70bda38f40db80151fb647dc8508227001e1dec6598e950eca103420d81bb1e72078c8414b738246508a1e3c01b078e440409180c323a5180e00a8fa6878f0f1c3018d18919b137c1c34603878e180c09180a70c42104c5f18015119a41cc88891031efa179c11390b3196644643b3c77b0ecd23360608413119a2dcc1138edd26f61db43d8850527d20e5a76ec413203232cc28287bf267d2dce5b98f7b21664434341c50507760ef41df844d0d052f8e3018413078e048c05391271efe031400a8edd1f06089c8598cb3226e1dec340876797c62daa1e3c6030246029c06180bf0ece418471e9071002a3ad42f682a9017e030c0db812300023fbc1e3840d082a3d0c00791351d510f1e1fa81230722003c75483dd078e3d360df876d1d8b1ec43e3932f072d0f1e0008221044a3d0c7b280a5090a0f641e34eb58bda482271ec5ed24cd1d9e0618603036e048c31084131d6a00543b390731f8e179c8918cdda3c633743ff8d998ede1c5c5b54767802a104c05f80c302461d9c11381b720c63fcc9bd85e722461db43b492890f8e4a4c3fa93b28ecf030c091920c8d070e5c3d687ef10024f0c34192fe8c071d9c3018d198bda44f2301c767119a180c68c91128c0718843b388cd036e048c00a8d99018e0314762900b1f02441428290b3044e4dec1dd91310eda0efc34087b1072e180c206841b1c7a458c7754ec584b63e1a466c0a722551d9e2f38f5d1d6a030c09185d91e9e00544668767193f17b4939825b1fdd1d9e05f80c3036e176400086211fda089c9bd87670ed21fbc3fa90591fc6448c76286810c0618b474f840d08360f7479f8f651e9a0efc64f81dca0b3030c80bc25b1fe53fb67db90d124013d7675a8123002a3d727a7c0c30246402c12d80151fd93ad60618123014e49a26ccd01704b63e0c0608f4e919b00046cc8eb5119a3f1a7aec0bf0186416412d8f5c824717b4091416782ce0e1a211c4230071459e0008f4d090a51b405285c300d6023c197819b06ee09028b1c001014a3d34a5b808f1f0a4aa2091c1230d4e491289acf4d014a4e5a23cc50708f20ef2897c5ed1f2d43ce2f68fcaa043080ca7b4f8d8bda45da7abc5e724d5377e2f6922c824717d409143c7a73a01a2091c1230d4e2aa2091c3c702464e4c3d787b30ede4a4c3538ddf16d645a26efc6a723d52dae1139356878f0f1c8374aa9803646a2395c62d0e5601621e3cf570d4e0f1a3e0c01b1f5519866ef839a878f029c918425b8bb2000486841238bea029c353913522ba2aa412d9021225e1a9c8a780bf21e6104c5b587c50e961efc3fc87ab0f82200429d86a71ab217e400a9295072e3e3426784d1077e0f1c89183b922ce113434092ff0cc218b43d18219024544d655484130d4e096c00a8001226a02fc8a18b6b0f7e003c3d58cb3072e0884113822d077e39bc78a8faf2896029406a8068a2871a9c88e51358d4e412a659c7ab072e1fe43b28cb2a25f006c8a14aa995523d5c837c6a724753d5e2ec800121a2371268cc5d90002434468c4ed58036467a6e2c0151fc9346600a8f7c95532aa412d86a7014e457491391df1a32006c8ce4d198d4e029c05f800f1cfa089c2fc86210bb2000400a93891f862eac91786811a320774125821b0efa1dec40087f925fe37143164d19814e188405f85f9175648bc3408d950002078c101820103761da43fa862d0592103420d83091e4e05a4052806a95532aa43538d19097204540624d199daa34642ec8001002a23347ab4c7f8e061b22554c0a720ad096e353912f082644d405f8c7f20de14ec5b5906d0f7e1f2400d800f044e1d943d587f90e2e2aa40dd81bf073618bc10d827505aa134412d877103e944d63539048a25f1a9c89786a71b37176400085e7246a366c00a88cd1f9144be053912d8bce48aa891c48b08fa098ca4a938f222e4c54a035117891611f41319495271e501c01883b8a07b179c81e50558bce4152883c5e71ebd43a617d929087bb13fc1ee83baa1b70d4c13350d18b6a2332859c0010916098ca4a847d0b6e025a5d5c5d90002098c23b93951756025c858c5ad033542a62f39174a143089c9a9509b800211bc5b484070b9e1754a15844aa11f179c8fc50839e9a077283dc6cb20ef0d5ca4843db87b641d627f83ba919b52d423883b9119a0ef26f3c5cb0ba21104a3640a78bea029c00e8de70bda430a838c5ed247d390e2f69236814f029c6f38e429973) (ReplayFast.packedGroup 6 0x2c640078e408ecf1ebc7ba45d98ece176486f4b2b848e199c9e94b0388fa091a119c1ff04651d9e00381230012178c31085050bb21d9a388d3d903fe072c38881c8919b18bc40043db97aa030c091800700120c1c2f1850507b60ef4a8184030986008c46648018cae0e547658800900b0d5c1654801a4f61fd636b85050c071b2c363907707791126301909c8467072c0e4844903be0774a698287048a0d4ca7a823288f751bc209847a8fdf422c00a8f928f7318745b447af88264efa3d6c2fb22b11df615186bc88db030c23646e180361dfa331c01b215d0e561ca862f05664612317c0c30c0b048c00480070bc611b6183850507760ef4a81846d0806130c011852711990e561ca924309820e54060904a872b130433187ad072a104c091868320c6483415d845305f6072c110821d03c64b243be877b089a1fbc3fc83b90c5e0efc37086050d9e1ada341d063017e44e21cac6830d02030c06084130a0a0eec1de83bf089a1ebc26184cd253a0e523d7c5050b3a41ac245901320860c1c2a98f63033215c480e82fb02fa2f62341c50508260eec1df86828f5b461406090288cc749dc060905e8983198c26084131d6a0ace09190e71bb6003c756801b23a607ee0fd82b28d07048c34144c18982048c3d08dc920b6006c8e281fb0566003c74f42b3a83e500414382b28f43030c89944c1a1be031c08a84c1000e048c00485e30c421d9e30f848b0e4f00547f54683872e1eb43d787ef0fea4cf2331c663193643e2331c5d922f905be29d92a0824705bc09180a721b105be0b78123218d05be353816f024641f406190e68c5b0d6c339949082df198c316816f02461a9c80786830826346480346638c5a048c7fe462d8bda18b409190ec8c5b05bc2ecc413277e031c08a84c18a0a03120b7c16f024617b4876416f8d4e13040b7825b024618b42fa81230d06401c31085d900020e4484d8fff0e4e428468c82530d021df42068801080e113433144c18bea048c84882a927e642da0b7c123098205bc091908905524fcc856472b9c6603047094727a1ca030480846838bce3d9a316cb2b1ee51306353900882df06dc80281238bea05bc34180a7024645421cfc44d1e9e4b240b584c0824705bc053812301820e7c34185f520450e7e0b780a70bea1a0c7c6816f0d06029c2fa812322ba18b406190f5002a3e3c17d83f501820e443108413215217e40078e4d073e111477c8243029608a45a18c4b064a05c2341c6830bea05bc00a912f0d0617d431681231d6a103420a8123018605bc06085ed1962459c0078e548d0718b476581228c5b00542fa862d02de029c8bc816f0bb200048688f9a8c5b05bc8be462b8da61ee41e541238bea05bc091918488f711349c541f98bd617c42ec81f904c64f521e3c43717f90ce674893ce844717b47a1421b9e5607be1128222837b000405294b72042086c5bd825900d205a41844167814a3d9403583d902cd05be1e38b73037a00540f790f3001e006c0538ddf04b6390c58180c1022a17b40b7421b814a0004954808f08f6066a0b7c25b07224694742816f2712086c7968223882a3b149b9421b836e0e448b180a51bce10347b2863d258505be0db8221044a3cb4000816e83df006c39587270d0600540de8b7301820f1c08a83910ece104c762800f0eda1e043fe87a1044e2dac11181bb037e087410d862d0c5635d481681ef05560ce4340934c8f4318840db80011f5e464473790b323d21a043168221045a3c540b7d163014a379c5ff80691eca05bc1ec84408ecf1cac3938683002a06f41e38115036e3f148cf91e12166089c00792391cfe1a043d08cb30ecd1e86310840d0836458c794472b8d0606f45b980c120da4124402822708263b14007876d0f021ff40dd81bf043a086c5b5862b05aa0aac19c82751aea1e82393c683002a06f412d8fce8d07188400a81bd16e603041e38115036e0e4405391df208a44b47e185e7044e003c00d8e7d233a1a0c913839f08263c9c65992990ef61c9c3b48b6a8d07179c0538d950182411431081150d062eac793922f0836052c340872a960717b48f34805837a366a341c0c10bb232dc69e41bd803606f434185ed193a0f1c5f18b73002a06f440282a9022a03040db800f0a0a2f7c0d7837f03560e0c6c48bbf057a0bec5814bdf822a06dc00092151d6e0bec95883dd0a0a3b7411082252a063d2c1c39163014a2f7a64ecb73037a17b40609068900b17b47fc46838bda476a0dec3c716e62f8c00a80c1022a0e4400086210d06201415493f31f3a096c8cb8413001e3b1472d876d037a06fc0f18221045a3c146f380a517fe00d41bd810e900b048c8158f5304b6327474a8cdc8d07045434182a927e6387c71e8f55216648142098ec50eda20140de81e303ba092c64f92169eab1a0c15493f31c3e3ed4765c4131d6b14149df4e3d8d060aa49f985e72421387e12d8fbe8d0703040918ecb1c7a327475a80c119ba104c68c8683208133763108115036e40e40078d191c3e103420d91671d99327664e84131d8a1e0466e4ecb8c4204540db83910bb242cc84d91071d6b3d547ad8e9588263462748c4131d89327e64f92fe9c7b030412d8f6299bb428481e4c9f889a53aa5f1cb73078e2f8c2f680a724dd2f8e00a80c117c604540db80a70c42327c17d8227001e))))) (q (q (q (ReplayFast.packedGroup 6 0x184258cc2e90d752aa628f86ca84bf0b2412f81e08ff7307c9b54639801e3a4a1cfd1651dea4ff48af4395892a185c25682970d4103169a1801d018a06f6353923082cf14ec90240c58972031406c91ea818b036458c8167072a04540628b2b1552368408a80151f9e3b740de84ef297e003c7a7838716c23a1a0dec007024600242f18da101ae1fec31c9169073e06f4797439f882a08941cf93bf27120a8c36186ba837b06f40078e8682cf036458c8bdf1552036400381230012178c6d080d71632031c06287fb001e3a1c0fd83dd22d22f8c79781671b892f8e1c88415044a0e7c9df938905461b0c35d86b70dda13ca5efc0d91657035c9224b1981b2431a471c5cd28d91fee922861b24751e86a5180388efb0a5405d46058d7a1adc5a686048d0700ec01b82b3852a083a11ac4cd0ef9036606c86a7000e002406b92870c364c9206cc6a724ee1a9c906823505661a9c58c80d9018e03146ed91850552003c756839f1e8e059c00a8ff2873f089420a8f4c85671a9c15940d98246002400380d9046a186c2f142bb84760f1c24240d98d4e036490642358d4e035c94340d98d061a9c1cf80d9163208d400d91d2846b04540c2830700460bec58c80c511c63ab48c29277165600547a381bd1fe503663418115073e061418380230d4e2c6408a80c50246002400393250576114c31c85af044208d426684ef09d603649a987810f62003c00d801507320efc1dc8f4f1c121fec7d3439f8d060bec58c8115018a1a9c06b8dd521021e848c0801b239e2cac7a180151fde0e7c4718ea8873f0f7476e839e965710541128ec51e710e7e000916319560294206839e91c7003c58c47a18246003c00d8ea903f6473a341c6a70d0518e615d84530c721af20b3cedd07ba0f1c0b341d783ae087a181c3790b9e0dfc18188e28d6314ec8e546058a5213ca236c2e10d6d035e06b80c30c0a1e820ffc29117e1035e06b81ff17a9035e0ff91eb01ae1e840ff846d022a431c92191a91b3200543d98fe5001e11c476e8e87077232ac1df8f2f08360e5a236c1ff23521e840ff90c701ae005488e8fcf0d621ec49e741ff8f42001c09180090bc611b435387a103fe474c1edc0171fe611c45df83bc83ff1a9c3d08007024600242f18ddb241a187406b83910002439c00a8ff308e23b741dc83bd0a422cac08a93f3018a0f6c0ff82a30d860e1c27786ba96571e8435380d7241a439c00a8ff322721a0c358932726f51e865958bdf0f422eae85e81cf1da92cae5ef87a11756467a3d0c7a117be2cac06080d7240a4fcc154905e8f432f7c3d08b2a97bf104c75a8b2a876b0ed41234bbf80362002595cb2b177e2f5600d90c6977f2cac00d8b1896572cac8d48b2b0d4e474a595cb2b175748ec06b833923d52cae3538b2b01ad2dce19c920a965749dc19c920c96331a9c8734b038b4a1c0a23dc7b30f9211ea358c0010b6a11c476e83b9077a0efc2908397081a10142a28137070e12cc35846838d060304061901c9003141487343b590021b5c1da88cda0f61b1a400c6d7092a185c14b93c489a3134426787a687b707840ef84711dba097c1dc819b0e061ac436480310c1e0f6a3b3c6d70d910f6e00083da8e571a9c317ce87001e431a1edc3b9296607fe2e685c70956154420240d781ae0f6c0ff93430c5e048c0fd800f0d4e3a1a0fdd47f03f51c86353919e8c5f1a9c8d445d98e42210a260c0171ef10f6e00d934301ad0e5682580bf223908ce004800726be199c33784950dae50420b3cedd00020f740b3420b89de1af20ffc0d70d4e45a206bc23303fe0f6c1ca81230416130406b8fdd1a661c4206bc123001e035c40044c182461d9c7b3420b846607fc1ed83950c42048c7ff917f2292003c728824707be081c10581dd0cda1852105c3df040e077430a8039096a4fba06bc20b07be035c2ec8bf2846707fc1ed83950982195c119801b16323d9a06bc20b2616035c5f944c183fe0e54310823300363d9c9f180110e5508ce0ff801b1ffd07fe1ed83950246000411981ff0c5e23342608d330f71233694091831bae1c448e8462f8c5e07fc11983db072a2c6487041ff919a195c11983db072a1884091862f21c207fc84e48cd84660f6c1ca862f21c2188432b93e3002238ca317c23307b6422a119c3db072a18bc46682331606006c310812300022cac3dc85b5002a3432595c1ff23a12c0e00092811ba21ee2119c01b165618840918001072208cc8e88015001e3e9c5818e649657048c00d876696332c640918009000e178c5958b6b80223ab258cc62127c6004475548cd872a0f6c466862e8ecf003c3b348cd8cae1884091801b001e1d9c9f1880199ae1c4473247679ba247340fd8ea68c5f0f6c1ca917f018e048c00d91490c5e003c728462f87be543a2ecc5570c2d07fe0ff8711039217549ef827687b718bc1ed85d901820e54833462f8246176406083950c4218bc7ff8d17201a1c447ee80110e564f8c00480071656178a317c8010246176406080c3072a188400083910c5e1d9c46682330182048c0048007001e006c2f18b2b1c2d233600a801b1ea242cc80f47678c42409c9f1800f1c4918be832801500363d7c85990308bb318bc2ec80c320fa23342ec8123072a002400385050bc60ef43b38b190cde2da636b86c696330e5428280c30ece) (ReplayFast.packedGroup 6 0x2b42270c1a102ee0c242bd858105ce1ae202ac05d1b1a069c0d081a90346000401f805509c22904055807f15aa086456c832517b6204a270c05504420174023803f1b1a068c17286eb015602b403f802d005e175c07d873d09c205c40b9832b0af607141d1874b11e20e4c47dcbd704322f02270c1a31b1a015402e86eb00fe0b9405585d7007e011c056802f01f61cf4016822101be03840e283a31eea0dcc94681770e9623c41c984e117d923c667382251ab51d2e5ee821917891cf65e1821917b11ca6113822919c91bae02a822100ba00fc6c681a903460afc1928333065629cc540821914de1ca453b857f02e61bac95d8227045207146724729834606a402e8055007e0afc192833315020cac3148f5f0dd7068c0d48d8d14e608645378a7106d60da406380e1257629e453586eb03721c96417879505610afe2de85b906d60da40d481a302e205dc06380df01c215fc2c08a7114f229dc54086290dd620bc3ca87dd0562135c0dc839314d600cc53a405580ba00fc6c681a70352068c02a8a4114da0cbc9728fdb14ed015602e8047007e069c0d180ab0102015419792e517d24fc411f928d0be2047c56f8add1b9e2b8a08fc02d01be072a02ac05d010202b4023803f034e068c569802f00aa03ee2bf8173088603841d3405583460174023803f057e2ebc08f80fb034601545d8411f99c6351c20a84171a864dbc6a440fb99c234c420a84171a524dbc69a4055803a03ec02a83b919d903ee0d381a503461c94394873d0e9603ec08f84f507ee0edc6d9405d9b1a068c572805d1ba600b40178fe301be03840e288f100b623ec5d68bb31a7e0e8c5d783931a0600546944d3f895e1e2c1be80b891f73df41128f8091e301745728dd3005a3f8c06f81c501aa068c7f78d3f11e23e0c47d4d3f834601745728dd31fc603547f7802d01be07141728d8d001632ac47c88ef042a06e42eb8d3f1aae0bec4804fef91e623d4005490191fe24040054fe395ca3fb41958ae51fc63fb61728f5d02e93f8e572833305ca4f842ab86b89ba706a40d18dd31ea229ca7eec1b91ac93e161c98d03049e35da6e9c05d0352068c5368ae51b1a086453780f114d600e4297863d01be3e145384ae98ca212ec6e9405d95ca0b946c681a90346088419792e515d229dc7ed805d1fba172c0b5810e9fbb06a40d1884f109a05d406a800a9fb706a40d181712a1605dc06380df01c229f42c08a7114f22a0402b92cd14e5015e2de85b906d60da42d981a90dce20a441787e10f2a1f7415784d705f60e4c67180570ce12b960d381a9034629045728ae9865e01847c685cd02ed2b960d481a3034e29046c685bf06de0dac1b185b3034200845698f5115b2086456a80f106a60a2c136826715a2195c0e78fdb06120ccc1958ae715ae06e40f98773107a202c95e946915d219ac5724fdb8346069c5698d8d05c2514456b8fc5837234fc17d8d569f1b01849be42319b1a069c0d182311cff086456a481382e24fd4075478b80c639fa118cd8d0f1606a40d181a714820a2ca51804b00c608c456e478b8352068c0d38a4109520dcc1be832f064a0ccc19580b915a62b645738ad700c6086456e8ad50c5203c4136866d15a207143288f8c846316fc1b78369034e06840d180f106a609b4133866d15a20c2432b94d315ca2b5c313945f0372204c3c582309f870d5409593509b9f0fdc6e74f9d806a0b8c7a64f9b86aa065a7c9c3550252065a3fbc7f726561b4a7c6c1b91acd3e160e28f8383723df27c0ccdf002a33827bfc3931da93df66918cf9802a33e25f6cbcb175a2e8c7ad8bec9eeb07741654e43896a390a7b3c393097636aa7b1c0c3098d3d7e17281731ebb172c0874f5b83723ada7abc5810d793d5622c86bc9e9b0cbc184828f1e993d4e0948f51864a4b327a6c29100692fa6197805d02e1205626f84c88f0f0b945f4427f85ca4b1a117c27f0f0e1954117825110292f6e1708bda8bd3039c075857b02ed0f862f483e10c293ce62b7859f070d3c16071810e9dab4494765d2590a76494275bd2db21f13ad68e391ad08363c2a755c50309951ac68e986b1220138ce5a68e329d53129c33693ee87ff15c41ff85529d3f43fc0be90a29d2b023c7c280929cdf0c347374e93896a1a8a742c58102ed39fe2bf81769cdf0b543ce4e5b81be05d272ac5ab010a0662721c299017139061a9828d06111a3e2f2868e9c7b138c2634e338a3e2f1a712c56f0a3e166c1c34e1fa126384e00e91949bbf12a41dc4dd78d6a0cb415e4d3d9a7a4be26eaca090e6618945024dd1a74a1aea6e4c41507f537160da919a9b4305ac2c14d9b8c2e184414b92f49b334e4498d840a901b1adc35a86cb06560b844064d89860e0c041a7813e9aeb001c001815f027d34f61d4948b099134ce171820c9a33177417482ed0c2d345e97c83a50a3e524a66ec22d12ad335e09e85a1028932de8f98255232532ce127825323a132c64c4894d0c4a2632655c1b50015327e127825523d10ed62f383b4829b159c0a647e783521f9a3e7c70b0f9d1e8e38287a28f071c1c3c14c9d8bce539a0a0c49302810d962f28364905b14bc4164c9b82be04f25ffc54b08152ff61c592968e231c5c9a9446f88de0ef2268c5eb0e21103e20784d097e706d45f1c38d26952d8623883bc9657011c868468f8d1e)) (q (ReplayFast.packedGroup 6 0x16e6c6805500ba02c47c9805b00c20d540d38f9b024a019c097800b023e0b1c133412fa51e04b644782191125047e44882191129019e44d889d0015017602a83551b1a069c0d081a91f3a00d452280f1148e08647a98a4a80ab069c02e81a303522904033806315ba018456980b1014a01540af81651112221c6c681a1025e04b45718ad9043208c456a8adf26c60d4c1d3826707ee0b84a288d1d1b2e2b5c1548d6080cf06a40d181a700ba2904444888700aa019c08f8ad3065e0a440a1813115b64dd4022931d196a4e1ca4c857b26922b846d78dd909a6347a0a1c06703fa360c00d8d38823f068c0d3805d1112221c02a8d8d023e04b456c92bb1cfd047e11080671b1a1d040d481a3034e01745208889110e01540d081c506560e9c56a8219025a2b62033c1a3034e01746c68067023e2b4c0a1832506562b6456b821915aa4aec3dd8ad08287015402e81a3034e2224443812d1b1a015402e81a3034e019c08f8ad30e5206a45208889110e068456c821915aa0e9c17082e315ae2b440dc8d6702622b6c9ba812f263a4c7c6b280bf018a4e1ca4c88f10af64d02098c3bf0075047e197823e80cf06a40d181a700ba29046c6829105162b4c56a821915b201540d181a700ba2224443812c80bb01540d082e500ba0584033802d074e152c6c6805500ba019c0af8161023e0afc32281a105ca0e9c01780e101be04240b180d50346175c47d83a30dd6051c2578143012e02e208fc02d01be047c0e285f12709019e02e80df09c24b4c1b485b900ba037c0d181a914e2019c540836b018e13840db82b10f2a20bc3748621109e213402a815f041204b49f8813114d9138602e80df034606a453880671502213c426805502c2057c06384e1025a04c45368719851e08fa270cd8d0b720dac1b481a9034629ac2708a6d0e5206e439286e889c30b9411f837704270a1c7ba406780ba037c02a816102be0b940d481a300ce084c53684e100664b4ca7f823f0a970ddc7ba44e18352068c033821314da01740708a7901be01540b0815f01aa36342df85bd004229d4270873925a60a3c0fe890927e2011495d864914de3e1453b44e1847e090c149828f0c42192453f8a6b26fe29dc2ff881107261e6c1e642138352068c033884f109a01540968131844206a402e81a301be29c402a80d51b1a29cc10c8a6f257629ac0e281b91a4624240228cf880cf017407080df00aa05840b1815f01aa0b946c681a1034600b40178067038a19141d3821302620e8c47d421383420b941d3802f005a04246c686eb095e0e1c109814706963dd2109c54b042613821d1c1a3026201241d188f109c21cf21d3c35319910e8e1d184af074d1916017802d01c2058c0af80c70b7e16f42dc81a30042243402480451c862e745d68bb3177217fc32283cd0e321ed2322c39107262ebc270c4af0885019e9c282910c8a047c11f405d80ba0b949f0405d80ce017402a92ed034613849c3832f11e623d45da8bb3025e130c5db874b89763762270c2e51eb90afe148823e82670b94099406780ba0b94033813382f2043a033c22100ce00bc016805d25da36340d181c5057e0c942708bcb179e2f2410c8bbb29462f341db8132857f017417282be8e7b1cf41c9874a89c30c9411081c5034613843dd8ba089c308840e2821909c21eee0dc8d6c89c3068c5d18b9f174e528c1db8ba502670eb467682251ab9019e02e92ed05ca01540d481a314f6019c53784e106664f840d181a91502213c42681150b720da453c812f14fa243c3dd86e6825f04cc097800a921f16e42d984bb0a7913861a981a3035229ec0d093872932533c72083090af6160453b8a7d14fe0a1c53c84c31502188c574406780ba0b946c681a90346019c15fcf5d270d019e197832514da0864539405d80aa0b94976805d00ce36340d481a3057e2134427812d183e29cc95d821914dd0afe02a82e525da0174033816503420294016802f0162018c2eb830906a6068c6c688fb0e7a0b9415f93e10e950afe0d184cd07260e8c68184e111ee4cdc15f44e1849e07746bb42bf9b561a9c6c84067808206a40d18a6d11e623d45da802f00c64cdc0058bad175e04bc3728bb717660e8c7b3405d80aa4bb417281a90346019c0308a7714f6043c297852b14ea0e8c7b18a79072634a46d584f70776369202ac1a90346017402a82bf09c2243448780a514da0cbc7f6490f80aa0afc2708f5f121b068c06a80df1fde2424197829100c200b49c2823f0be2072a270c2bf00aa01746c681a70352068c4448a4115a60184055832f25ca05c4a858177047e2b740638ae30af616043a0945d15c22b9c2eb80db15b2015c56b42bf80aa01740d381a90346088415f832b09c2221c4448a41014a4aac0b844e18656037c72d81710afe121215fc22100aa01740d381a903460afc0528485148224242bf82e501aa1b942ab817506661ae215fc05500ba363427082e5057e05cc0bb80d501c22424056802f0dd603ec5f98373059524260d481a3109a213c00542bf89c201546c6857b0afe242406a816d0dd60afa484c5cb0c7a1382375c221034600b401781c5074623c4375890d0726241c484800a921b243c486800a8dd7240c482800a89c301740d481a3034e29040558d8d1ea22b6410c8ad506a613841bd8ad704420b2c95d82b71f8a) (ReplayFast.packedGroup 6 0xa2c68380d51661047e1df805506aa065c0cf85c50c7a02fc2e382e50262016c0188d8d034a06a42ff80dd1c8600e206eca6711ce02e49be800b05162d2c09c8b5d04322de202dc05b01ba0d542d5819e81bb016c02a8031034a06a40d18a4f1172543445b802d016602c458880dd0bf217fc59380fb8d464c14333932481bb069401881a300aa06a4527802d162202c4a8680fb0042037408f41338086002a08fc1a503462c442df85bd06de0dac0fa87770f360ec41e540fb80b6015401885bf0b7a0dbc1b581a5034206a40d1802101f600b405980b1023e54345888b23024e14942d18387026607d43bb879b07960eac24184890a12150430e843316f904ce0d281a301bb073c86d81d31629016e02a8031034a06a40d1805b01f6047c017950d0772016c06e81a5034600c402a811f075e2c7a093c6010d862ca2092d2bd1659047e1728355290e067c0cb813111be17143f2863c81f7293ca438a6280b713d41de8055006206940d1805b2a1a2c7c1d680dd9a0e005469640d58496093c0ee8d7a80b713d41de805505ca00c40d281a906aa04c40cf81970b8a18f43f2884b11ae00bc08f88d080ab00c46c681a7034a06a40d18ab1147e0d5402a9487158a067c2b481970b8e16842d58ac71582016c06a8ab500ca2afc9b183f71a6203741de8db281bb069c0d2888309ee4cdc6e340d5834e00c40d281a3156201541aa81971b1a521c5628569033e171c2d5805b008206a451f80b10b422b1c08a8acf0b8a16e41b7836b06c616cc110806f01aa2adc133826d039e0ef432b92bd107620f43f187730a7a12ec56180f100422acc01d81f50bf24c8a06ac1a7034a220c0d18ab1110a086455d8135001501761278d7a80b706940d38ac1159e06a451f8e4301724df4564829505162ad432c867b19e608941148d691bc217c40e44055834a069c01881a9147e068c5588083156e363402a8ab504322aec03e8883110a002c09a830680af0dec1804055834a069c0d48031147e029402a837b00b901560d281a70062068c5588355035228fc05581a106120ca455c8331159a020c05285bd0b720da41b185b305963dd40fe82430c421ba4414882f106e4ba437c9461159e1b045654031834e01541aa805b00ae035400081251f86066c2db81970b8616ac0bb817306f60cbc06080dd059603ec0188af915ee1d2c57a40fb806a076404940319b1a016c02a80d5024a0d540cd85c302ee0cac197837b05960adc0a185ab0b6e0ef42d6832506fa171c0cb8057034e020c7ba9379040e00c435180fb04322bf457f8b01023f0eb46e040fb834e2bec5838b0b0cba379206ac05700b601541aa8d8d034e068406a82e106560c247a980fb052202ac0998127023d04ce0ce85c302ed03ee02b80550656069c0d48d8d1ea60d540d082e1061207147a680fa81ab015c02d8d8d0b720dbc1b58369034e06a401080d502ca073c15b8133066605c40b48a49148a290c5268729037207cca31877082d305c40b4813306f601541aa812e82e305a4099832502ca035402b80551b1a069c0d481d901f601f4096416982660c941be80d500ae016c02a83551b1a069c0d4816901e203ec05c85c7025a049c0ce416980ae016c6d1413381aa015c02d805506aa36340d381a102d205c409382130266047c184413386aa0e041718132842701540b2835503420b1c184820104b23dd20b2c16500aa08261aa82ca823f019c08f828b038b0a2401a416581aa015c02d80551b1a0e041bd82e31b4605a40b241718bd205c20b4c1291025059601a808300fa069c096c067023f047c096800a8267067c2e380b9006903ee5238a450432292a06ac1a100aa0d5402d832f00ba0b2c1978309050e4dda02ec3810e8208fa02bc05506aa068417282cb00ae0cbc18482010425015e02a835505ca017402b805b0596049c0d080d5035203ec42b8caa81f7015402d813306aa0b9402e805705960adc09381a101aa04c40d480fb06660c24655820125e2217c42981b91aba007469140fb9b1a016c02a813306aa0b9402e805705960adc0a1812701f60592099c0df026505961aa82e50262002a07dc38d0bbe176c1c4864d0ca615fc256844280af068402a805b01aa0d54172813100ba06a42db81970336170c2d0817302ee037c070832f098a0b2c02b8bf3056e022495d800b10a621ec42f8f5b10ad015e02a835505ca016c0cd85c302e6037c0bb832505960ccc197837d01c2031c2d585ad0b42171c0cb81a101aa36347ba80930066011c07d820703fa015c0a1865126f21a8a02bc1a915122a4c5488a8d1516015c54a41438e52359c1128cf081ab0b941aa802d01aa065c097c0831ee9035601682e506aa03541d38f7481ab0b941aa837d02c23dd431e80830ba202e202dc05506aa068402d82e50262035405280b1025d04c60da82ca81ab015402d805d05ca0d546c681a1035203540cd819f025205940af929710ca0c2460f828f0512215c10c885a81ab015402d805d05ca0d540d081a90b8a16842d585a70c7a057c06f80e102d2065c2628309252e4aa42ed8873299221dc43d885f050e073425d88531fba215a02ec35501aa049431e85c50335016e02a8355034e06a402d80a5007e211c01a8845001604940cd85ab25764aa202dc05506aa068402e80b100b604be1848165032d))) (q (q (ReplayFast.packedGroup 6 0x6c40d584830cf2092c0ec86150426241443489f113c201dc0e042139b0e53549dc8d0f08a236ea0ecc1e303b24cd49c48d8683770fd42e485d5070a0de424094f104da07740f181bb266a1db43b48d870f8e4a4c1fd821d0a6a0bd401141f58b9e17541c883f50886017c22086430c92191c31d823b044210341bc823103ea054433c844d042635446aa824919f5084e11083f90f7e1d943d581bf046a0e6a0fac5cf0baa0e441fa844300be06c40d58091081a17542e7839107ea1104221823b00be08c4110844d08fa539412593b91aaa07d41094231836206ac1c2837904d2023c1108383070a061c0fa820d0461061e6aa8d6b030e33ea118c5c90baa0fd4243838506f209a41c1837f0462362c6678d7119fe115412a81e9181d08c6118818719b636049da92af274d08c66898ccb19fa09449d693b484270e0c1bf838506f2333c6b88d8729d107d611081f683e708846b181f71ac607d41b38cd50722174c2ea83eb1b6a0f0c99a81e303e207ca0fbc1b1035e4b3a0faccd51ac60e0c1c2820d1afe53a41df83c903e718546e641d38b024e1a0e7c2ef26d9072629493a4838b105494f41a18272043a0b8c529098d05a60ef828903c10596100825903b90506a5388150de504e6292852b098d04d627380ec825f14ac7824127a6820fa2092c5212515047e3518b33260903c62f585b081bb147c2bc8386817f0dd41b982bc8117165438282850cb24b7a044c31b0622312a03fc2eb01be043a03ec2cf053a0aba02ed3c709e5016e070936c80ab4994934853b225500c602a82e500ba0d54165805500ba0d5402d82e5006200b4097403180aa017417281a9034a00c41aa813100b601fc03e800b0dca29840448c1f1eea02fc060808d0b6e066c52f83bd14c6168453284bb076636da044c03100aa017417281a9034a0d54098805b00fe01f400586e514c200cc0ec8a5b012616ac0cd931d017e108c09b92ed07ba299453184bb076236da03ec1cf00aa01741aa805b00e60b9401885bf06de0d8c2d981a503520224045804500fa29547ba8a5f0b6e066c53180330b5a296c53483ad0cbe117c12b878f0fb1035612b878d107e4af203fc84b005a020c0ee405d80b6015401881a50352068c0108a4f1172543445b802d005e029405580ad00ba528c03f8b1f001603540e7938f034a068c58885bf0b7a0dbc1b580dd164e1a8435185e50bf2185c0fa86c30eee2c8c3cd83ad079503760d281a305ca1b9459085bd06de0dac2ff80dd03ea202c3ba870d103e19643698b2d0d822ca206ac35301030b94165405d834a00c40d180550352293c0168b1100b602b4055950d00e636342df85b30042017459380810faa03542fc812701e21a8c5918b1f0cae03ee1d6845e81ab020441e81a3034a00c40108d8d00aa54340d48a4f005a2c4458a85bf0b7a0dbc1b583630b6603541e581dd1a49035617287bd0ef207d40e78251257a201459640818346069401880211b1a015402d950d0352293c056802d1622017459380ab0b7a0dac9748081163e035459686c1165218043694081834a068c45b88b90352293c172808100161b9459080dd01e322dc45c85f901f503763ee87b725d206940d185bf0b7a16e41b583cd0da603145948557018e135206ad2e9006206940d18b1500aa06a4527802d1622016ca8680730b7e16f41b583630b66197c95e883f0fae117c1d68b23024e1b0c3698b2880bb06940d18b150b7e0dbc1b583630b6617fc02e81f504a21a2c403880b106e4ba412881250d820604594405d8bfe1dcc40581410e1a2c7c32b865b20ee2cb202dc055006236342df836f034a06a40d1802100b60174527950d005a390c5888b270bfe035458f836d29460a4458a8b1301ba1dcc405870d0d1a094c1148cde81bb0dbc1b581f503ee093c1128cde81ab17fc0d481a3034a293c2df85bd01aa2cb41ab80dd02821c3458a8657051609b206ec8110f360f2c1d686c5164503562ff80d480bb016c02a82e5006236341b7836b06c616cc0d281a900420d540cf8569032e04c42e385c50b5618f405f811f00ba04d452d8a5f14d200cc528816501aa0374146826d21b6195c0e792bd03ea1de442140d58b7e0dbc1b185b30cb21a2ca0192bc80bb01541aa8197033e171431e80bf290e16ac1de85c705ca04c42b4805b006236340d281a900ba00b472180b926fa0374145867b01e2035446b8b57168a002c10c813916e103561d680d481e3237c5a38b590016086409c8b7481ab06946838dbf01aa19645af405d877e047c1aa819f290e16ac1de8031034a06a45318a5f075a36e401c8d07006236340d281a901e2081c02e8a54823f01541aa819f0b8a521c2d583bd0b42171c1728131032e15a40188d8d034a06a42fc811f005a00cc078884b14c6297c5348a6514b6295421183ad0cbe04e40248dbf1b66296433d83f704320a5c52e8a530c864c1208fc5f900aa0d540cb819f0b8a18f405f94870b560ef42e382e5026215a402d80311b1a16f42dc83630b6606940d4811f026a212c52d8a5f14d20fa40b2816901ba0a34a4f86a30bde50620b4c391018e196495e883b09e21fc426b8a6082cb0b947ba4135805e02e49be88d105162d040058b53043204e45b6411fa90e0d540cf85ab077a171c02d80311b1a06940d4811f14a22ce459b80b9075a) (ReplayFast.packedGroup 6 0x42e175810a804703042728022875f1b1433e43a7800e029c2f143a3827e0c9418042038402080c02443878b020ccc0ba43858b460e9425183688707131c5fd84ca86ff1bb435e437989c6008a1b7c3d91bbe2f4a011c023098d0dae4ed89dd0bc5008e0118d3c86d3008c68b40dd804603721b1c0231c810c260118e328607008c6cc42bb80462f1a157c0231e7109b60118e248493008c5ed424580460aea11ac023078d087601184d0842f008c7a7421380462c220fbc0230f7107d60118b7a83b3008c27441c38046532a0ddc023290106c601183ce835f008c98641ad80464bca0d5c0231bb9061e011931a81e3008c3d4405f80460e1a024c0230611010e01183bd0b3a540c2638bd1163900f6023876a804734ec00e8dc3004600f40d881af0085008e69d8023009206bc01e81b1265a084a011c023008a076401183690186017c01e4043a65a010a011c03d0be600f41c48383036206b41bc8023059609249b481c303ea03c430e85e3030e09b410e850508dd061e69d81ab035a06bc464888301e622da078c1c307060de401182cb046a17241bc85050e061b32011c03d071206d40e185e31a7606c40d6837f070a0de417f802304924da430d84010c3a100c122836b29d606ea02fc5051c79012600a8d08808716d4109403d9a7607dc021861b007a16d400a801b282633f2021c1f70092017c2ea85cf008500f60fb804900be17542e7803d0087010c225403d807a09b469d836300be01240c385d3036217540d780f116a100f6181803d2a560e0c1c292f5055e085a01ec30304da34ec0d881af007a0d8e0078cd28607174c2ea83e9055e06d411a42af83ee186c1c68049086a4eaa0fbc5cf0baa0124221805f055e0c0a02fc36f19d207dc682803f06c6017c5f3436f8b9e1754024804b08860d8e1b18d3a83b3076411a436d808e52ba1b5c04729e10d8e1b180151a090d8e69d85b5003a369a136c01d1a7507de00a8d3a809307dc0248db1018a376a0fbc26d03ee34ec00a8d1484db092413681b1035a4d9c67a404380860c0a136c24906fe0de41808d3b04da005468085b5003a3652136cd8f1b6209241b1804b06fe0e14136861b06d6506c11f436b86c606c40d6836b044a4aca1b5d41b1add09b6025837f070a09141368d3b002a34442da801d1b7909b620d8229189506ee136836b03760074684436b9a760074677436385f63532182c24f12990c0e18194f283eb03040fa4303830e2f9a158c0c9161906269c08188846b08d4697801f1a4d08d600d801d1af908c611292c8843b351468d814b19dd06ee0d881ab035a06ec54e821d186a01345aa421d80ea01e45f741f7808a08720fac1ad035e139407441f3885a4dba024c1c3035606b41bf837906d20c04024813c8387172418141bb836206ac0dd81c303e6014c536807b150d07ce0d881ab035a295403d8a4e838706ac0d6805100ee013c58941bb8376013c1b141bb836206b4547805314bd017e02f800106d5017e12481bb00be08c40d981f7001506ee2e481ab035a173c0028009071e08d202fc38506f217242ea830509020db413681f3046251fc0d985d327b207741f886a303860dbc2f1836b0e06017c22d81f50376342c68982b118e50dbe2ea83850d46174c1f8838903ea27844bd89f103761974689436d836206ac1b68090860b0da428283bd049208c40d985c90baa4c7410e81f7090d07d618281f51b4d0db60228248860b07d46d683c519a1017e1bf838500be18ec12241f7800a17241bf85cf070a0c14122936103ed0dae124821d06d107ce0f9836b1afa0074693436b83e6007c00d8d2e86c706ac0d68b5700ea2c7a0f9c1f304910ade1c5830483e707cc2e48383036206ac2ea8379056e01cc0a883631b1636046ce8487049e0b2c69b82c318da2a6403b8bbc86c70e2c118837f070a0da410e8041048a0c1630c93fa856f07cc11882b706c60c121b4c5c906fe173c1bc83010a9e008a1b1c38b03660dfc1c2821d008209142f89418860b0c140228362860b07cc15b830506c734343538d00860b06c40d5847d01210ade0d881ab070a0de41348d13008a023a10ec1ab035a0dfc1bc80c328f907ce2e4837f0b9e0de415b81f3008a0c142a9802283e708740f942b7843a0e141bc865704d206c40d5808f03e707cc67e423184620e141bf823f036206b4157806a8563113c22a8d08855f0104124c5c90b9e154c0fb4231830e0e141bf8241047e10f4323863b0ba606c42ea81af046233441248037006a081c1b383e8849335e41c181b1070a06bc01b8035041e0f7c00f8da6846b153c09f4231830e0dfc1c28241047e10f4695421d802e00546934213a9ba003400a8ccc830f0dfc1c28187048a18ec2e785d50722110c3d2823e83e7006c67b41bb836206ac0dd4187830e06cc02f8391047653d40f98763104907dea6d802283eb535466c83c31b7507ce1bf837908020c0401141bb97d606ec54d807b14e906ee0d881ab154d061e0c3840d06fe0e1412084350c76191c32181f2830f0e44110840d0b9217542e783f50882110c310823b0c76191c321805f03ea0d9c0dd8d551abe07640c38cfb090611449dc824b0cf107662e481b103561754047809104c612020ddc367009606c40d5942903ee06ec0ec8263011d076632b85d50722174c1f583f50b92)) (q (ReplayFast.packedGroup 6 0x37d2092c04d009e256a069c1b301a615f42c086ed09d1034e19480d10bba06cc35a82ed057a07fc29a80d31b420e62069c3290b96170c0d980d317e208d411f40d381a603440d983290bba1ad417682bd000e15fc07480c703aa172c148828f04fe049401c92c684ff10ec440412581a207540d983290bba1ad417682bd018e07fc1e780d305220a1c147827f0b86172c11a8439034a10341108125087717dc3ab88330ded04962ee80d108760a8c2e68559143e28d438584a108be2894092898d146a17840d98679142a4a9c03c865d17ca3e6221cc5dd087606942ac85e10f06287c51a8881131a1c2c250845f144a10e42258679142a4a9c03c865d1fed10e64a48881146a17744fa80390c2a00a42ff8eae84ff0a3c1438291034a15642ee81b30486188421c8783143e28d444089490e16128422f8a2504fe112c4fa80390c2a00a42ff8df688971734092c277024909fe4c68881146a000c2f08679142a024c03c865d1d81034e1e7857f03fe14d419485cb0b8606cc13f8621046a10e421892d5057e08fc138828701a509fe2bf83cf11ca23ac38380d111b206cc19485dd0d6a0bb415e800701d207fc06385cb0ab2090c5f8843b00ca0a1c1478849118622ec0d484a108be237413f88cf04ee230c42485cd036a049436188d5254e232403c81d11f5909fe45d884911ca17740da83bf005217fc01c86151cce09fc0e888c8879f06cc149864317e107fe1e781ff0afe15c447041ff83660ca406885dd0d6a0bb415e80c703aa156400380030bc20ea41cc816b03fe01ac07488d911a61884325844b0b0e233a1e7c1b3065203442ee86b505da0af406381d50ab2001c00185e1029203a41e78a2d143e15c49818a09073207fc03586210c96112c4fa85878a260e4c40184d70fba1f32225c5cd0b9600bc30483f2873317742f081b30732090a1e7c14903aa0ca42e18007000606cc3c185f70c421d541218bf10e3a07fc1bb8291050e0a4c2b88879130a28a49a3830100e601d40a2819d1225075619485c30ab217742f081b300964b5412182bf047e18841bb8271050e0a4c376864b0afe15c421c843101a607545148a2d10f2261418f84a10dd220c432a86890cae196c3818a2e83ab0ca402592d503660afc1218621047e0ddc138828705261bb42f085dd0c9615fc2b884390862034c0778007018e000c0ea8731129226341e789bf03a2112c180814488bf161c25d850d1db21faa225c0071f8206d435843cf836a08520eac0070b86000c08a811b02320bfc0cd890081a717342e585c311c223ac45d88491186239425086e310621c7432a868926fe1fcc32b865d119e17e446a83f3090e008403980a081a317742f081b30aee15e406981d50096034412183290733192c149823e83ab0f3c2b783990af615e42bb85e100062d342ee81b30896194c27786af2a020ca41ba82cd05d20bac17081d511c223ac44188e908be1b8a2a5c021020507562ac854b0b6228e43848301137e252451681a50ab2001c0da8003036605144eb81d51d6e1ac4188833702b607946b945b18ab20c7c374882f10664ba43ab815b022a0bfc0ea871b1455075608a81b502361ac44d581d51259152e0038003115a22cc18f86e910661d5c0ad811502360bfc03343cf8af615dc0d98621079e13a60ff824289cb06d43368268889715ec2bb83fb03ff000c0d9806b03fe01ba1fdc56f07f60e66003881481a717342e181d881a3034c2bd88bf0aee256c0278855079e15bc4b385e10bba15e4329800300de001c0da80d1082a0fdc8d991f112be528c4a6824f1faa0214479813f02324482068c1b30bc2000c5a685dd0af215dc32983cf01a6256c22584cd0546493c0df876d0e761ec41cc85e10bba15e42bb865300062d341e7857b01a622fc4b7831f099a0a8c2ac84ef0d5e1ba482e896d105e034428c92e929850f3e2bd80d3117e15dc4ad85e1000601bc2b78b4d0546001c0d984ef0d5e0f3c26f84e50836105c826916d23da052c9f3911f05ea0512272c4e508263cda272cf3f0d4e3ca2270c1b30896089422dd203082a47c2225d171082a45ea069c5e10bba15e42bb8653000615ec037856f169a1334151800709de137c22d844b0642051406981b307f6014c268ca011d6e1316112921481a7000c00381450366238475b9069242a3d2c069913c8897116c35784ef0af215ec2ac81b3057a0bac22588eb11d2220c18e86e908bf20bc974871a889706cc27782bd05d2116c07784df0d5e17842ee85790aee194c001857b00de17342ac831b08be0fec0298a07089624d42fc85fd260a281222fca0900a60fea22dc4ef01de1abc1e785e10bba15e42bb8653000615ec03785cd0ab206cc211831b08b6282451c80530c4e28d498285f908be0c8415e8375059a0bac17f88b3022a14740ad93210da5117e2b78579145a15dc50484df0af617840018b4d000e05144eb8ed50236104c775445b8aee15e42bd8423063613bc07784df0d5e17842ee8653000601bc2b78b4d0b9a156400381b30c5218945008a07140a4c142fc844b064205144e38eb7023608b4778444b83660af416682eb114614742dd40ef836603ba211c8eb0c52234a1fdcf4307d71a9c79643cf8b9a170c2ee81d9075215f435a43cd836a0b2c1ab86c68797177435d43c789fe12221d9c2850141) (q (ReplayFast.packedGroup 6 0x464431890122360acc042822508163ada115c1ff0006001c0b181590ae20bd40a2815d03aa3f041e791eb01a71a9c90640d18006001c0a288ed145e276408d81d4811307fc17e831d0e0e0574001800702c605642b882f5028a3f0404480d10bba1ad417680d30ab206cc3738829106a20dc0ea822b139e232c026811910c624041598229044a3adc218918c8567000c2f0920d0a76395420592048457012c2ee86b5036a17840d9833d079e37146c69159045608b4219939b05ba23840f3864d009a250443c860b056510ce19e858b0df10f3e0d9822505f645a20eac1b303a90bf60ae8003000e058c0ac857105ea05140ff8089036623ac4eb8a2d02360756887822521f105760b181590ae20bd4044815d11d6275c0ea8a2c82bb058c0ac857105ea034417e815d139628640eac11b03a90bf6001800702c605642b882f5028a07fc7e085cb0b8606cc46588e103aa0dc411a84331d6e0bf40b3c16724190bf617d822724890756001800702c605642b882f5028a07fc2e585c303aa08d4778415d83fe0c74001800702c605642b882f5028a022406885dd0d6a0bb406985cb0b8615640d986f710661d5c0ad815d018e032c15e837305fa273c45681170226244c0ce83cf06e30dc479143cf80064d7217ec0070006046c2ab806683ff05642b880071f82058c06980d103fe258217ac00700060bd20ffc007000607fc4aa82f5864236220ffc967117e001c00182f50236051425e913882b3058c04480d301a217342ee80030bc20ea42c1806f0ca6056417e895b12de22fc4aa83cf009e215421c862312d60a640ff86a08873498420a9215248a0bec89e854524f9103e9108415246d0f3e069808905fa25bc0b188bf02b22554001806f063e15647918371022a50fc0ad43719e5e0bec778431383660c4c1138f1708263c6a189cef708263bea17ec1630112000c069806f0bc21774329822f83660b74117822d0452456216ec1b31e9613148c6427f82b60bf41148225231905662f085dd01a60224329800302c601bc0688583075206d419083070602150c2a2813b066a0d441a5834d04fe056447588d911a623b446488b71186108c383831d0b32068c13984e11e6a3cb47878f411e860b04207415984fe0c84180834d06a20ddc04480d102c6160c183813b022a06cc2ee86b505da0af4063800301a601bc2e68559063605643a7875905ba0c4c51e891b131a5384039807501722202189c6290e610b76505890712fa53840398075017221aa13fc32106020ddc04480d102c60c1c08a81b30bba1ad417682bd018e178406986530b9a256c4b788bf0e62188c4b586d72609058e04480d10bba1ad417680d30ab206cc195857f0aea0af4063816302d6037c18385e1000610242ee865307520b744aa89c704fe13847a542dd800e13242f085dd0ca60ea416e896f08720f3a16ec5e10bba194c0018409000e13241d481b305ba0f3c1b884e109a10b761898967111e258428b86e7105e1f7416e44398bc2000c20481b3141228b4270822d1d6d0f3e1178f4a86e317840018409036608b43148eb714010cde1b8875702b109fe4eb8629138d08be0d98f03044e3c8a0ffc95b009e106c20b885501720db492841d5836644f487c8227221d02262b985e1000615f420480d1000e13242c0832d01a60a8c2e6855903661ab43768089057a031c07481d5045e07fc09f834f028907fe1bb800300de17741d481b503660c1c75b86b11daa0cdc194827f119610e408e88cf116e07fc1aa8359117623240e888c284ff0c6c08d89c713aa272c0298515072609fc0ae433792b622fc4b0896d12aa0e4c19b422f8ab20344069832d0ae615f42c086ad0b9a1bb404481b3057a031c00380e903aa000c03785e1081217741d484c9036a012418081451d6e1ac476a83cf087208bc21dc95b0726258221cc8d90726234a1e7c0d1000e15cc26485dd0afa0ea42ac80d3065a160435685cd0dda02240d982bd018e03a40ea85e10006102418081451daa06d43588eb7009201bc15185c3079e22fc4658329023a066c45b43cf845e25844b68955066f1454998827f84fe1d4a117c22f02360ca6194822d044a442a194ceef044e3ba213fc7dd25d209fc99c82dd897a1352117c31b138e27544e580530a2a05743a9875525d209fc4968295052e0a2443189d312ee126c313822e84ff0b740f586d283ab259c5158a191402238418d851500a606940ae87530eaa1d5c97487dd0caa135c1c989eb03aa1c2419a837703fe250413d82dd06e107fe01992f483ab06d40d980490da20b744a0829500660a5c1448879042228a44c2849b0bf2189c3f94089800601bc2f084090bba0ea400384c906ea0e0416682e905d60b8415a8301028a02244b388ad1432280447080cb00a63b34767817f88263b22044c00300de06d40d98eb70d62022445f88e91176220c46488cb0e1209ec0f58337061e05fa044c5dd07523b540ea80bd004207fc13f8329140e228c04489c702361d42194c053082a106c44780cb20b909fe4b0805313f907fe76881ff1396046c77841ff800e000c06584d300ce046c77641d5836a1ac40d98eb7006a075442a886b10e22114428831b00a607a441c41d58bba0ea476a81b50d6206cc75b81251da207544e588a71276046c0128dea83ab032c269888b03d2) (ReplayFast.packedGroup 6 0x75604485dd02d715f40b1415592c2033c45f415382a6031c04485cd0b86177400185e10d7a076426f86052475054e04485dd0d7a13bc82541418522090204dc15309de054c04d814102aa0aa426f86a72075055604d91ea82a7026c0a0815302aa057604485dd06fd0556a1391e682a7022400385dd1eae03b20a0c089000e177400185e102a60504076816b02da15fc2ba85810732265c1d484090ca6116c78f41418112054c4ce80070bba1af4376857d0de240fc0a083a92412134c8f841538112177400185e10aee15e42bd856f132e2314090824d129e194c03780531e3d04864d088c5000e000c4c881450236443a04dc0890bba026c2bd8f5681cf1e043a681208137022404d85dd02aa054c35e409b8136055404480e7000615dc2b7815d049a253c037822507f505764d08007000626440a2811b2279026e0aa8153013602242ee81b50bc206cc0ae85770c960a5c35b82f10c16083a0aec15502a60bb2089c1b3064608fa073c15502a602242ee85e102ba075400380890226039c0aa8153013617342e185dd036a000c2f0822b169a15dc35b81d905e20794037806b051e4bd405290690552469400b8fca83cb079415482d8822705740aa8153013602242e685c30bba000c2f081130d7a13bc0ec8b4d0aee192c0ff82d9a09e41747678225082a1cca0ffc2ef000601bc035828f005a4bd2089c09b05de05742e580c70552044c016815502a602242e685c30bba000c2f086bd03b22d342bb864b00d607967968225081e1cca0aec09b052e05540a980890bba06d40d981ff013605540a980890bba182c35b4155813602242ac88c502ba055447582d90bf2182c30688e9119e14640f242d9813605740aa8089052e17740da81b303ff083c17886b683cb0b643fb415d811217742f0815502ba075632581638aee1af20aec089118a0554475831911ca026c2ac81b5036608ac2bb88d302c612641b9837d06f6083c2fc815d036a1a143f9865704d2230a0b1c089000e075404481550bba1af42b781e705ea41a20aac089118a001c2ee80030bc215cc2bc857d0992102447080ed11b20ea437686f103ce051476a90690552134c91f409b8112001c0da80030bc206cc04d85730af215f4264840902a6231445d88e103720b5445f833103ce051446586b1061a07ac0aa815b11ca1f3c42482910dda09020adc33103661904149824082ab0bdc17c415382a60224003857901da1bb483482a92489054e2ee85790afa0ea4044800701da17840018573081213244ce89a102a605144c8811b1daa44e426986ed2035054e2b9832703cd026e0448559000e177400185e103fe0bb45a685770ade054c0aa89a7118a24944cb89a1063e07940f4830703ce045409f83230ca601bc4a782251e82056c1fb8755002e266c38e809b1d7e021442e415582a60bb42b785770bc217740aa81b9049a194c45f896f060e491408a82a90e610576a31880882ab05540ae8163049b0c8c0f3c007000636220b1c5dd00061784329806f1e590576025822502c624720a9c2ed0ade07fc0448007000605140a98925117624b44a0811b223a0556154815c82a7000c003856f028a17842bb80890bba07940f381530ca601bc0aa81b9117e25544b38433063905564a782251e95054e0f381e50ade02242ac8155049a269c4628991063e10e417b8152849b05542bb856f03ca079c18e89d71196273c4e38319034a1c1c2e68559000e000c37487830e6220d4025804f02324e6c4318901049a4df40418976863b000c003856f028a1564186815305f613bc80e41538006001c0a282f9063a1c1c0a944398e0e06943cf93290c0d0c764758a2d034a046c9988d411ae505562bb856f03ca079c0aa8003000e0514044831d134e23ac4eb8a2d08670aa41e7c11b22390c760f381e50006001c2b781450aee02242ac870705ea069418f831d1322268408d8607223a20d417b939a863b1c1c0f581e703ca06d415486e9105220c441a87d30caa4e6c12682f9139e271c4bb82b302a20a1c32b80730d0e274c27289c905ff162417ec48f07ee117217cc2f922390bd600180070ade05142f08b4d0112231447082a92476447429d84df248505560448559066a0dcc1cc804b02aa0bd438382fd118a0c6415481539b3e054a17ec7070ab2069418f815285eb000c0038145011215644d388eb13ae28b418b82a9034a046c6a08d7302b505560018007028a022417a89a711d6275c51683170236353c0aa42f58006001c0a280890ab21c1c41388c511960c6437488352736367c17d8d4a856706d4143826882bb06cc4a488bb02ba1e0c08a82fb00960894496891d06460bfc1bb823e83ff07fc00385dd036a000c2f082b305da15dc2b782f5055243ec8d28145027e194c191834f06010bd60448559000e06d400189a7118a0c7c37488330eae056c0258225129e0e64191814522010bb6044822a856707fc044811505660aa417d830713210ace06380890bba06d400185e10d7a1adc26f8b4d0ade46848cf853b11c226840648557115908ae2ee86bc83ff02242ee81b503fe40b435e84df0d4e40ba0ffc089000e075627780ec82c70c8c1cc415d92921cc445d41598d4e4602068c6a722a502260b181590ae207fc17a815d011203440018007028a3f042f081b303aa08ac4e788cb009a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x127c16b942c8c873e9c65991988c7709541288fbe8c330c841a6804883574fe42f786d5035607ca303c44f04a21f0a302c52d094a017a2afc4db0abe211213dc8b5111e221c3828343257e0c5413d81a325b917de2f086fd0ce917ae4bf8a110cb6285a2f4c5e10006102c5078545294904b60038003025917964d981d112fd0e661cc88988bb3141c1de45d58d6207a475b45d3806a12cc01d45cf8bba1a5430a45c99126009442c45bfa3aa07c48a545bd9376503443045bb8bc21a5433c45b98bc21a5433a45b590a200d449c888b1252000c477809101e601dc6fe45b39272022402f8007000617841de86cd127e0fc42cf85ad12620c04205894109960eb40a380548b630f0c1e290ce8b0f12a4252858390a215fe01389308af724d44a288510bba000c2f0806d123a193c02886271bf115e60da81b31c6a389c0f58e288aef07c484f457593be12cc437456fa62207a40f891a28abf00a444f4559a03e07b4812422f845e256a2a2c9b713420a744e7454383d6393a28bc3f70ce112f60d984bc8a0307ac72f83c11cc113c60f58e1689df393497b8e4a897b12f472444ed85f639e2274c93912620eb449f44db804a00ac433407d861a01f226bc5170a36278a26ac1b51cd912f60da84bc89a3131473d8e7d07823a0a262d21f078a0f2490c44bd9cba07ac74144998366396222dc20b00bd112e49081b9129910e6494802b135910ce4af83ad12c90fee1fd89b501e62442207c3b90bba0e9444c889f1146229c45588a5110e0e4c1d680f921910fee07a80f711f90f4e86490d7079238c21e7c8cf11ba0eb446a43a3819a032446c439991160744449437f917e231445d88e10372054a18dc31106360c5c61d42f78372206a0c5c2f70b32062a18fc297011206d40d9852505de017c34a820e83170bec0c5831d8bb21be218cc1b301be0af217cc00700060c1c1a683a285db001c17642f5800e136c26342ed8a4e148426342a581120eec1dc85a308ce017a126c43d075108ae00384c70b361322105c0070a020ef42ce84ca83cf183c10841e5849e09440e0417f819e0334441416f800617842148407095201aa0b5c5dd03660bac6eb4163800e000c4e78119120105662ee84ab095a18420aac945128e17ec4984141851e4bd2068c0070006064c04b813d069a026e19383008113058c2f081410af217742bb809b02aa194c04481b309da03448a7816b22c903460a081b309be022406881410366058c27684df0bc215e42ee857701360554329808902b205ae04d81550bc2000c0a08b4d0aee02240d9822912b6106c20b916c82c705042bb809b02aa000c2bd806f011206cc77a84df0d4e3bf20aec9d90cbe25da04dc007028215bc40a809a82ab05042bd856f0499026e2f0800302822d342bd856f0112001c0a2809b0242273a0a9c007000606cc0a94141800e0bb42b984c90bc2000c2be84090bba0ea42c0808903660574378814103ce090c0a28eb711c228044b3805306260b720a9ceb703ce0512090c1b322d21eb487c409b800e000c0d981451d6d022604485cd000e17740da80030bc206cc04d862102a605540b189a70242089c4a7824302d615bc2bb857b169a26844cb806b0c460a444d28241260a0c8c4c8814505f644cc8808413224a0e9426e83d3003e01520b5c0890456058e0aa809b0c4202242ee80030bc206cc2be85730af205044cb84090752090c4a7822d062504860aa80890bba04840b18996824302240aa89a7013618842ee81b30c4618a44d2894f05260904197832305f204820aac0890bba079435e84ef03ca05ac0bf815502a60aa4152809b011215642ee86bd09da137c266857b206e40ec209816f1412512446941e582fe05540a982a90136188404480070afa15e42c0814101da0b64763417f82aa054c1548089000e000c2f0817f0afa15cc2bc8581081203b481c417f82aa054c15480890bba000c2f0817f169a1af20bfc0890bba082c81c416b811217740b14155811217740b5809b0c4202242ee815502821af40bf809b0c4205540a0804b02a60aa415285590af607942098a09288e234a0f2c153055213b4277905282ff054c154817f000617845a684ef20bd05fe04d862102aa050417641558136089c0a982a90c4202242ee81b304861ccc0bf896f0c4625ac0f286bd0c421ccc00185e1169a0bd41c8815485eb06cc31082430af622fc2f08003169a1ccc2e682f5024a215414c855f260a0f940aac4ef02a90bd679884f11d9907960d9809b0c42090c113873302a60aa40bf896f054a02242ac82d9045615eca2388be83ab19a4a48417f8136022400385dd000617842b985790b0210241d480ed02aa0b640bf41559d9a106c8264153813618840448007000617840d981e503aa054c2be85730af216040a0840901da090c8f09047044e05520eac1d503ca026c3108089000617840d982f50ae60504204824323c2089c4a742f58112265c04d86210bba06cc4d386230c5226944a7829304820cbc19182f505f315bc35e42f5932223140038003134205141e741e5813618842ee81d503ca0b6478a82270e663c9427683a885b3188411684170e6507960ea809b0c42001c00181b302820bb4266856f0af601bc035829104820c8c0a284ed09be4474912816f2485050600181b30b0201bc03583310281) (ReplayFast.packedGroup 6 0x148c36186ab00be16142d185070b4e166c11585bf057618fc37783a9024e1cf40a986a30c6e4de41a68265028e541c1c3837f03b6136c27882ab8192032c4ce41db81fa160c2da41538c7e069c0ad8007036a000c0d9837704e20a3414c869317ee0c0404b93a30bd2051c0ed805502a61ac438285e5124a0c4449d893512620b5c15545e5836a06cc26d81a50bca115c3b9427b8aae01c40d981b50db619940ad8897111e222c0dc827b051a0a643228035111602240da81b30d9a0e6436c8e4500be4bf42af427b80e2225c0d981b50db6199444582d502b6022435186570c621b3444c86d900be168c2d3827b114918c645a86c30c62164445546678db2017a332c297041d19160ad80890db2017c2c286308c6f4c1437780488c631b6c0da81b30aae04c410a8897116a223c19a835306aa1a8c1078705062a224c4438657111609cc0d192bd05aa4b722dfc5e129421a7a2cac56b09de0f241e191748ad7392c8b781ed22890ac60dc8e1505622e040668abc8563033c15844f19c4213c470a453f9bda37dc6f881eb078237bc1b38df28a7b125c2b186d489f301442b184970c8a200c57987cb0e0a16443f442c5980e2bc460a82c51505126e0d38aed15de2bac5788393075a369222fc2f1039a083a188cc0d06860cfc60942ab892e144c2b186d505561e9a17bc01d1cc10b16028864484ff07a40f58e74838f094412a8f6a834b050c2df8e6a828707a40f58eb081ab0d0c37d409f8e9a13e2038c6ad0d521aac08f86f70bc60ddc138837d05260a3414c86310c6e071c34f8459294e195c33292e70cce01c422f8705013e035461a8c3d1686300c62a8347034a0c5c16a930e81ab15ac0a1830101aa09fa0a1c56b1712321c6138cbb0f9e2aaa06ac14301a909fe63d8c1b19462dbc3e78aa082871c1419e92bf107620dc95c879904fe2cd40a18b6281ab308c5c28c8519420b5419e8310813f01c42b581c70602035404f82f707ee126c5518c7d19522dc41628c1c89370fdc2c58705067a4af441d883725721e6413f87c302862d9213fc30f023609fa17bc7bf00a6014452b8a51037245f204fc2f7013e0cf41a38c70813f1c1495f883b013e4ae45bb8c81195a2a94067937085ef2abc5c68c8b185632fc162c05105ed027e41f871d106e123c162814316762a1404f8c10858b123c5b38a9f18d2027e0298079013d050e0dc8e6f0286354a06ac70501aa2d246298c411812317c0d2833d0b2a1eea06ac58b09361b0c06a87bd058903565458c4d188a300461980790686074406a42c58b160cf495e883b107a1f8c3cb853f07ee30fc6028c37188e0b540e8829d0589126e2c5870509360cf43de92bd10761f8c29f853d07ee317425d8c5a893731445458c3b167e313c286849b0636013c06792ea8f7b162c08d8b3d165e294c0d487bc8f872cec1fb8b3688bf01c42b581db0d86130c3e1830108bd1f0e6148b8b0faa322222fd2d70f86117c62147c38f9a1efc3e183f71736330c17b8c308f7f1efc78d47cd9906323c6358c8d04321f323eacaad18b232f43e7c2d50372033c026881a88bf2a5c5a78c6718ca318c63081a90936033c25d83f71b96117a3e1cb8f198230b417bc0cf05aa0bda3dfcf41044e3bea0edc1db06021efc03887c31926325464c8c49192e31bc10c92d70f9b0fdc78d47c380e21f0c6148c0b1842304c96b829d04323c523e1c0710ad61f0c6538c5918ea0a7410c81b9229d1f0e16792d70f9a07447838ef30f860a740dc8c528f9b30e45af8c770372033c40d47c39e163bcc1fb81b918c11efe0388c171912323c63c8c6b191a4b5c0e883f71e151ef6382833d0f77502473747b98f7215742b18c2e8f73309c2ad8c248c6f15f431b86f28f6f1484291868e8f6b171c2e88508884b109402f47a99ce60e447238dc5036a39d410883ed03d61e961e089308f3f16742d080968f371b2c3648351160507e60fc91228f1f129425980908f07119420345498a923aaa3bcc4fb00bd05a612f816900911ddea3984ca8eeb166c2a947739c121a9c7024771895e193a3b5c5d125c11da6143824127fa08fa3b2c5a127d91c1e28280428677027ca10833a8adb09f42b6870684930c8412447638b3a128c02f47578b460da23aac52915511d4e1b9837d04cd150626484c70a821d4627e805e8e9f0a24106837504cd1d363ef883c8e9710549de47498e920f0471f47499c7644a23a0c3e7006d1cf601d803509660fa239dc13f290a051239cc53527a11cc69fb80e88e5302b404840438086132a2e6c59d090617342a7472584324552386c35d21610c462c58705034a0c4496f4707a6e201343a446f7852e182c08f40fb892203ea378c3410b2e063a081c02705a2146c08144dd89ba17cc1d446eb8c9653fc32746e9a9c21f6ca6346e7871e0e342cf854e8dcb013c0648de88dc7531c9b283b28dbf139c984460d852e1834a4b46d58a260e4c971468d8dbe017a19dc33b031906762d0819c86530ca477390f1045243da2b5c56b0d1a2e1c2ad8b888d1b15742b18b908ad7159c2b5856119751a2e07982d10205145628a94608d0f0bcc29892c68cf712ac02f44a1807e1214197806a81f7163c07d43b389420eca338c67b0ce247ec1168f188cf745dc77c822922a119c611382251e751956056819e8c8f149402f4645819a)) (q (ReplayFast.packedGroup 6 0x1aac343800500da00e42ed81cd00120e241c580eb274603f40dc827b05ae0e4c277802910d906e600480eb0072176c0e6899512b224cc43482b1004a22820a9c2991d26033c2e180cd064e1bcc36d86fd0c6e0d2c1a686cd0b464de2067c071000a0a4c1c6838904c2017c2c0806f0d56002435680ed0ae607241c583e90372054c499893d126e247c13d88bd019e014c76441b9800a01bc1c78389071a26544cf899912a2231c4d18513092e0e4c0298ecb19d64b1479985390f11054e03883890d560024356805f0b0203b41c583e9071a0984149815312c6256415688c1019e414a0a9c0cd00be16042b98071001200141c785db0d5a0a4c0e6838d03720e24130838b07d21aac0a981cb1d6e04fc1a7809a83970b6c4f64153871245ca066c071071a0e2413085db0d5a0a4c0e6838f00120e2c00286d907d207243558153019a017c2b985810dda0514a4f93051daa077414c89a3128625a401c81b90ad50336038838d07120984355815324ba1b640e4807107160e241f481cb00720a6436d8e930dfa18dc35580cd071a098414986ad001200142ef821906a60d5433e859d028e09f44c389a31286280c4b48a1b122a28c413a831505aa125c2b185131031072e038838d071209841c786ab02a6072414980cd0d5a176c0e6838b04120b9c17881cb09dd0bc62c2838f07120bc43538e8885e30e241c581f1078a24f449389371b4a36a4154853c85cf1a9c92942618afa0c0a0a9c6d903920334038838b07120fa42ed86ad0526073413d82d702a60984146829903ba00e42ca415385e60b9c0a942618db24c14376805f0dde1a8c03886ad019a072414982d70bb607341c78009000a177c1c686370dfa09841b183550cfa16740a38eb705b7280c1c98a1a84c3072403885db0d5a0a4c0e682192311072614986ad00e2176c178829708be18dc351826103920782149c2930c824c1216bc27b055a06e44cf839313310ab64b1839312b909ee49e8393126d072e1c4838b078a0f248b5415383be176c0e5838907161cf42ca8153124d086636c8219055a017c06686ad00e20024002827b05ae051c2d685a70d990b5e03886d904320ab402f86e705ad09ee1c7838d04fa061413d42d78b361b32156c0cd0d5a01c400480050ae6160413d814504fb0e3c1c4838b071a3b541e0805484f7268c4e8829d1371086603880cd07160e2436c83e904121cf401c82f305323a4c31b930506e61bfc37686cd00be168c9bc8265043209ec1c483c10032364a13dc38b246108667e48015218108261c4838b09a10336038838b07121b641f486ad132a271406689af053a0c342ed86ab13ca082417882970c6e4c14351864117c2117a104c38b07120fa44ca89af059e0e3c2ed85df071a4b4c49981df0ade0824982863f0c821bb41b5895900be06e42c2915b1aae0ab48b0915f1ab2133c3ca8410841324cc146829912f600e40e88e5c819b01c41c583890db20fa43568995138a0c3417386ab0d821b0c4f289f913d20cf428681c925a624cc066820905260a3414c895903ba25ec01c81b904321c948a081ed1c8d082603886ad132a072449982d50d8627a436089f90b224c1435186410cae256495e8557037220ec0638792819b0e2c1c483e9126627e438285df1142033416d886905323a4ca8393050c6e0994376867d08fe017a0e4c2e70d5a01c42ed8297260a18dc32082c908bd054e0ef838907161654277888d07120e2c262802b125e0a7449540fd8076236c4f288a913fe267c49e887300561b92038c6ad00e21b6c0448007036a03f40e486ab00be03b40a9827b0b4e0824366427b8db6001c0e4808900be1aac07681530666161407580c70bc209ec23c82d707d209f44ce89a9132623e438281a30a7a265c31f844108e6528216bc0890bba0ea431f86f284fb022402f86db08f2054c19986ab045616141f4827d0b46167423982d7060718fc22042d78d9a06d416b821526090b5e0d981b50db619940ad800700061a4c2eb81470d0e00c418882d7129624ec498830312690c465178a01143227ac181c7050a7909f61158585036606d4332815b000e000c2f085bf26f218fc3498363080e18dc366834d0b36051c13e82d7145e280450c891313d61c140d1853c85af06cc76a8eb7037210ec4ab427d929624ec49889390f7223bc49a8513091e1e8a13dc08900be001c0768153066606d400186a30d3e0ddc31f8bf706023a140a3859b05961b320a9c3330112001c00186fd0b3e16b4380845906021a8c31f814717ee05da07ec071036606d436d866502b617740a980fd04fa148c29485310a5a225c447888b07764be444f803b04f509f604486ab00be061c35f86c10dfa16b41de869f0c7e155c093840e81fb06cc0da86db0cca022400380030bc203f436c86ab00be061c35f86c1098e1bf42cf85ad0e020ef4351830307f60df414682990602025c01a81470bd216cc2ea8e3884f706e42ca415380e209ec36c81530d9a06d436d86ab042a001c263808900be1b340d380fd036606d4332815b0bba000c2f093050d4618dc310863f0dde11e41a9834b06aa0ea4093867d0e7a135c2ce847f08e6051ca83838706fe0aac16b891d124a24ec428893f126a24c413e84f885af06d40d984db09e1054e07e81b3036a1b6c332815b0112001c2ee80030bc2) (ReplayFast.packedGroup 6 0x107414c8dff03d638020d2c7cf03490f1e25183c68fb313fc02f47cf8072514c001808f0f7e1f3c49089450cba24e23eac36908851f3e34f82988f9b06cc24d803706f60afa1e3c3c700bd15662ac890b10de01d44bf47c391fe218c03a89768f7f15643dec6fb12fd050e0da81b302850a6620e8e0a834b177430a8039036a06cc14c869f034a461a14cc5dd0c2a000c04788ef10a224840aa82988f4f090c3d3864a8f7703bc35d47b980be149405c80b7052a070a145c1b505151eae15a80488f470e643d147a783660cc415f47a3825a37123ccc5dd1a32366a2c3c6a71cc9056e001815b0c7e01b22c1c6110b05150e01b85dd036a06cc30884b70422161c34f85428dcf08947294103836a00dc0d985dd0c2208444948931111621440aa8945004e4c647338e8310220b0c3a381028a3b06d40d986e685fb14742c482fc8f2f09e414288588f2b257c4b5865912e10c160d98243036a3b047908581060a3c423c9c6b301d11e260da86458c8a3afa155c17f055623123a6c0510626181a39ec1b506b209a22afc1b508f2157c00d8dee8e53177428f86ba852f17740da81b325ea084414b86108e4b26cc4ba865f13811c8e29585dd0a621aea19bc1a9034e2112148c00305220a1c049427384e60cda12ec0030bc209749eb46fb84aa094c6e242ab82fe0aac44b457f8abe21442bf888a8c4f093c49043a38c4e24d20bfc17f0746229a312c00300d2253c4628925134a269c42e804d0c4a181a37bc2e30d95177e01b9503036a06cc22085df0abe1b9e6f793cb1bd915e62bc88a4828706940a1914b03da461a2c0c1b31e023c841138f48824b1604092895a8a87129401b85dd0bc2193c001806d036a06cc10885870abe1b9c2a146e5836a1b92373ce531bee0b647574587894a12a401c858711151b96046826a8dab27dc4f7865b12f11aa60da835927751a7e34f8a330bfe27ca34fc5fd0c0227ba2a1c1b503663a842a18e62828706d40d98e57028639aa2c3c4a30b0e15ea341c5fd287915e60d988ab113e15e44474645802e3c3a219c43312ad190645f894f0192223a313c9450c4e2472092c581024a22fa31bcfe71faa105475f45818c6e01342c0463790920144469463190c20a74431462984de28444dd89d3134a0a74a524623878607a48de4581824a21aa1a7c34f0b01181e0da81b31e1e3bfc0f48df8824b049402988548bd70494a2242f185e221aa2f4c1b503660a54016820c8bcb1b5c10743cf836622fc1e786708bbf06cc49f891d127215e449845d7836a0a3413445d5812615a22e1c04b038116d602886270381160e0da81b30b0516ce49c80fb1261160e1778037042116064b5862312dd15de25a85768afb06cc43a885510de219c2bcc3ad0ce115de2f084a90ae6020c33c4573836a1784254828b0cf10bf617e855d0fd915be23580030bc2024c25a8678815f11ac001825d015e024a2b6c1b5000606cc144820d0e52099a2b0c1b51ed63da41288f768ab3156447b80791099156603d807710b114fe0ed888a8a7b1b6c0da81b30c16199229cc4b5096200e2286c003011e12a404b45018ac2157446944f98d4e3fc227ac80d027913c62ee85e10946129c325428b8516099a26dc3c31261134635d810902d513160da800304d209ac1458090893706d40d9868288f306d42bc849b08f105ee0bd83fb110d126e0f48576891f23dc07a889288f306d40d9857920fe07b4846427f84fe391c0f691548883177430b84b128a510760da81b3083a07b40f88f888877093c12991d4883b06d40d98f9503d23ea21e2c41d036a0f147cf441d836a093c12991a6881f103c6e24411800602b4047440f993e3eba1e2c2511f9903962ee81b30656039415e438981c21af21c3c4b50ce90dfe2ee86b486f306d4231846504d5079e0da81b303cd0d3e313862914690c462548038861b17aca0a865f0cba28da181c46b00bd0bce2ee85e10366106c189853f005221520b1c2e10261046e0b1811b022e244a178ca0912b615b446942e78e161c2451942db836606d42ca82db03e207a48d842db836a06cc74582d78a0213ba032c1b300ca0afa10ccb9704310b561ae8096858b380470581eb1bfd0ac62af8578855b380473584571cc103f627880fd0ab10a6603a8ff482f705ec27a83fb01f22262149c70504fb166429e427b80721a1a13ac5710b36017a130c52d07d108667b88f771ed23dbc3038f6a81ab167c333409f813e0352104c56b1d1607ac72f41f385920b1c02441e19d7208a47cb41cd885a17bc0f985270751072e30283ba825f0bac097403f807e029474a41c982be4bba0dcc091194a024a0a9c38f2831053600081498be60de202cc7230f5601641cd814929f103f60f481f1206101c62b18070819f17142e5940a819b07841074071892e0e4c20e40058db201c41c6838904c2176c3568293039a00241c5800507d207243558153007201b40e5868701d64e8c07e81b9019a077c104892710a624ac44688bd059e009c0a640cd819e170c06683270db601c435683890d56054c1c583e90012001414986f3039200e434380eb071a098403693a301fa06e428981cb0c42176c0e686c10d860d8c1a581dd0c6e09c434994790412249c49b891f0936214c27c82c484130e241c58595041214047454209805200ac42341cb8072))) (q (q (ReplayFast.packedGroup 6 0x1d241e793f31d31126618389c3118a12621e7c3c11d6506760da81b301fa388470e87a51c35032601b85dd036a06cc3ec874f0c2216ec36d92f506ee03bc0ce8703055615641868f60809b02240b9805f095e00dc0d98243077212b400384c70af20f3c02686ab0d5e03242efc6d70fb1032601b808902e606cc12181b50afe18940648e17002e37ea219c5e10006102c203854705ea0224109800709ce1cc2026c1b3048612bc1dc857d006e12b40da81590422177c2bf8155009a10cc74b42f591ae13f417a48d78bc2000c205854703320bb42e88407000e17740d984d9098e148c35d86b501de0cb4a5382bd27fa18fc174928f017219e40d245418ba2001c26c85408f3f000c3cf48d38bba18440da81b3006e08440aa857f1d0505c60b8805e8d4b090c4aa442d8c120fa421686a4875b289c1d689f691a31314467c3530d99205626c805e8cdb177430886170cda203440a8036872b1774308863f072923264be8981072625e2463c05f094e125238ac0030bc2129438a48c5836621cc10988a106e2090c66e48c192fe260c1d68978917b1b6446648b9877618144664309800e000c2f08308916f02242ce85528cf7182436343a98112177497c83a90a4219ea45ac5e10cfa1642459c1b517aa46a2184c4c90612132a454c1b516652286922921505f644f244ec28704d20dcc12048979cca3a9c0f58e508a8315042a384c8880b0d44381425588ca1012129c89704aa094c8cb48979f4a09447da46438cae190c12a8b5a912b12d4049489199663fc2446c241172a090a444d12b110248c2443c4e3098522160428036910712ac1f4488185f647fa42dc85b1e8608948c0485b845221dc77e47d9836606d410845078a0e1f62218c03f25f11096215842484eb186c218842704ea0aea3c1c0470f0520be3e4885a8ad715a44214209841215ac41781f1236121ee7db8015215d21b620d886c90ef08b41138f1c90eb08a49a948738862109c02f4871802a3f4a436d41d0c6520be0f4856a83c3078475e882f1f1521a6112876f0e2e4d5a433c0a50941219601d80bc8e2b2d34293805e8bdb089c38a45db807e176c65542238bda088c79d85ed003a3b8a1f5c03f0e0d088e01f83eb0e0e088a1f5c5ed07d5217e26485351b91216e3d993e490af149413a484f92462484005484d8b2e06323fcc045012d0db621a836c8083010464d4133871a04ca1dbc3bf089a0eda202c47500bd0f4626c84fd098506c63fc803f00020ee42ec81b100be4c0c202425b87a213ec1dd403f8be600fa0fcc25b003607e212dc25b1ed200446fe425b802e005412d47f987a241d23f2d473033216ac1de425b801a38a20fcc015001e3802091d475295a0ee201fc03f10ae048c0b4c01521a500fe01f81230bea45ca053c01b219500fe4278123014e1a9c0b4885b007e2134060924904b649320b4c84f0d4e048c92c80c3224900fe42786a70246216c42690010182388c09186a7018244240539249022a1f942fc81f904be47bc92b82272142003c3bd8e890ff2526c20684171e66029401f9021094205a242dc84f0552048c2f6926127e647d242bc1231fb1214e00d90b8909f048c912484d8246414a3f2c5e70246497234bc6970fca3e8234bccb7049e094c8da40958dae2da4365835701290f5634b8612855f149c157419b86aa066a08fc37d0c12047a12cc4b10c1200120b4c25903e605a21afd4fb07aa0d7c3ab83b886bf0d7c9db408b8352022a3f6c4eb1ba1150e25285428b2309bc3f6409f8b22027a28bc5890a2d20661a48818819f033c2b844e5851a13921d3c009074d0ffe2ce83fe8ec711f41dc45718ae21d8a425c6cb0b4a1b22150c2fb05412126121828f2799211ea5881dc90871b343648c190f6a169c413c52300bd09f64138887113e229c58788b504fa228a311c2d105be26f22cac1551262251c4a282df093a50ea10fc1b503660b6c311859481cf0bec073821e907f27ec483807710d520ee479895f00ee2152415c1b5105520e6270860690570d3441541e183c208941138ebe853306d40d9891d12ae0a6420e82d68e9b000c0368921129a25f43a68858906f1ea473848358bc219e425a8558906700648fe4831901206d412791d923924704113845112bd202637d81b50366202216cc24b081e0b64409882f12b618dc20b841b1fa120be112822d1f750b667fb8fe905b20c12414d18b22f6113c8bb48278346069c443438788d60e1c1814315929a0c544b94825807214e440dc0ad0ae5150e25484a3094e150a152c4ff054910de21b806c903316640c74815836a021c1354813836a1bec75d82511d7920360da81b3051208341ba82689013455c127914a900f253442c805112f9191e01c81c30952191a402c5a300be13fc2404771896a1dc23f2c7e51fad103e0da81b3081e3e62401c32b1cb51fde29084b300bd10ee37d843b241d1fce29186c88fe325cc4cd807b11f11fb6a5283c512fd1fae37d8143127201ec47747e98bba06d40d9821102821b6c30847e584a23ec23f1c1b51f4609447d947df93de19744ef47dd836a380c1288e0082ab1a7c0aa47db802e382a318c97913161804490440f9f1609447c443c5878a103a2bac85d0aea18c4a524303812211fc18147cf836a3ea47fa82511f711efe0da8003012209ac0d981430f7e) (ReplayFast.packedGroup 6 0x336044809f0aa601dc50780cd0317071c0b340cd8112027c2a980bf141e01dc0268007036a17840d9813900be04848878f872202093c4bf826b251e03342dc86750cca44ec0f58938819b022404f85530866001c26580770d8a116c0bf40bf941e027c03b88b305f604740b384331215027e03b804d1166000c2f081b3080e102c04f80bf032e10a4213824306e222844af822d0f5a0ca205fc09f0bc2000c2058077116606d42a3859f0b42166c50b890b077a283444486cd035e19f44bf82190c861bec27b818b1f7d027e2f080030816101c03b804d013e215c0cb83bd0b8a167c44486cd035e19f410c830d017e19ec00183e9035651d205fc3ad0cbe230204fc5e10006102c2038077009a06d42e88429095a109c25583b91112027c135928f0eca19d41ad856d104a4b1a04fc09f0366090c03b85e10cf2253410c845703c1027e0d9824300ee178412586790432115c32e81e112d501de0268307000617840d989c9013e101c205807712ee033410981970852109c05f86a484270c1c4e4809f00061784205807712ee22cc00385470b3e168433e815d120201ec27c41978112001c2a8813900bd02fe11083bd0006178420381b3085212bc21384ab017e15f2066c0030366215c2928275085212bc121886312aa02fe03c81e080ef1784001809f0816101c18389c9009a06d40d9826b0ea61da44aa80770cea0334256885680ef001c00183070eca240404481b30b3e0d6c2a8828b0272218c109887300ee078204fc089017e154c277859f013e03360d786cc813f02fc04485530b3e001c0018307032e027c48040bf800e000c18381971202272402680890366273c1d78525017e1694362805f06c625dc03d831f0e061afc1ba837704a60fdc4e38159095a12bc25580cd0349094e0da82531fd10c7e044852500be17740da85e1036619e418f85bb095a12c44968539083a0e941dc89c305ae382a1b1c007000624044e481b504d64a3c335835b0cae274c35f828b0ada2754220836310c502fe02683af0a4a0c1c0038003032e240405f928f079e4b0408743af800e065c26583ce86c724b403b841d0bfa1b8a0cbc4330fca065c1aa856a851b02242d08552843322cc90b82fb227d06be0da85e104d61d4c94783630ce902fe183809f939217844bb867d02ba01ec7fd404d809a0c1c0448007036a000c2f081af097210cc05f80671392240414689cf0aa613bc105859f139a276407a8511013e25dc33e807b0431027e0da826b0932195c04f89aa851b001c0018307086624044e4828d12ee01ec7df8307000e000c2198901051a14d426589c912ee01ec0da85e11ef23eb4079825113560ebc7fd428d800e000c1838433120206d424c89ab01e6130485240bf835e10cc02688b3000e02fc29a817f086a126422d8dc5058626cc47e811d220a0a347bd445b800e14d426584c90a3e22cc04481b505f644cc7c39101058626cc47e83f708a201dc4d8888910c212bc22d4499836a126221ac5351166001c0da843505f644cc7c39101049e0a344bf44358a6a10cc00392051f7e443c08e890b051b2c6c228888882ff22cc83e82fb216d02fe0d78433009a10d45cb817f09de283c489807710f202fc03d8984817f06d42f0826b017e4e3414540bfa51e06d43a988b3060e06cc146836304ce151496080be89df02243ba417f972e06bc0268089000e06d42f084cb077a154c444859f09de09ac3a9928f02fe19d2277c5e10cfa43bc22b87bc886b06bc219804d116602240da85e1086a154c105859f0b3622242778dc505ea085486d867d091e18ec90b448f891e260a277c1af0866013445981b505f644cc7c39101049e114417a897f0933085486d4435835e10cc02688b3000e06d42f084cb141e22b448980f3136e08543628b1b21b628bc33e898500f6197c5cc82fb1f7910ce0038ba90eed06be02685e1030a02541e787e528e6446c0cb835506b219f421981c702ce22b44db8a2101ee06ba219c095030a0c1c0038003139e019c4e689ab12ee059c07b824f0ac10f3e0c28307000e000c1e7817d939e240421984350a763fcc0be90e6886b3fac0be90de88670254216c0171f0d059e0b3910e879f06140e383cf240a483485b8fbf0a7605f448943cfa21e071e45982fb01931a9c89c4095830a22cc18381b50d6237144e782fb2201013604480030bc2102c026855117ea167c36680c9000617840268bf5081602242a885a1077a167c2e285c7080e22cc0da82150d8e436c216867d061a13e42ac80b9085e025413041af860e178433e90ef038e25fc4bb888908ae2e5a064c0030bc201345fa840b011215442cf80c9035e0f3c33a86cd05c6025424d4425836a47721e7c0030bc2101c0d780370816022402685510b8e032414a80b9086a2fd42cf85bf0c161b1a17ac3fb058605ec58241af8192000c2f0804d081602242a885a10b3e171c20388b30bba06d40d987d90e9e19f43be855909f20c343058799072a1ada064c0030bc201345fa840b011215442cf85c7036a0324a8382150d9905fe1b186cc819315fc01d804d116606d43b980170b0d01362f080030816101c18380890bba06d40d9854705ea017c21281af10e6084c25684af077200dc2198173009a12fc06486150afe06740bf849909de0f3c9d4820912590f3e45981b30f52)) (q (ReplayFast.packedGroup 6 0x6d4001804f019a51cc06480671202034c4d580f3009a09ac4bb85610df605f474f404d860e032406680d3009a02242d1807508c6017c291817b12ee18b4364417b860e03240668089009a168c03a846300be148c0d68003009e001c03380d31386275432b86c90cd2274c13c817a81a7013c1838003000e0324033804d011203340d689c30a3651cc48086c509321b0c4ec897713aa0d1c2cc82df01a6195c95e94411079034e0648307093225dc0da804d011203340d689c30b4601d42ee80030bc20f1c20483a5138e154425f86970726272a064c0cd00ea0134459808901920bec05f801f1112118428340cd80ea013c02681b5019a16ac239826b0316034c0bf418b836a013403a80cd08e609ac2d5804f060e06144bb85610df610940bec24f2169033603a804f009a0c1c0038199019a05f42638715031627340c289c3036a0ec47b780172131062e027819902fe05bc24c80d3891e032445982fb01a505f6027819911660c1c0be81850d4e22cc89c82fb2419061600380030316019a0bec04d009e03340448075013e017c0b9849909120c1c0bf89770006001c03386570bba06d436c86c713aa19a437f89d3059609e4170817b13861c5435d417b893a17eca1e41738db21b2a0b7c3fb02f622aa066c075009a022423788b880eb0134027816f094a12a401b8075036606d43a7857f09aa01340da807504d605bc23384a50952013c4598307093205cc16180cd135505be03a804d0c5a05bc2d1818482df013403a80f58c5a1264366407580ea05bc07a809482df0134044800700ee0e0c3bc848281eb01d4026808901ea06b42d18483054a121a07ac307009a013c03a816f02fa065c45b80070706071c0b388ad144203d40c285ab1225065e003800300ce06142d185ab0317273407a8900830b0224241850703961b1a0bec30702fe25dc85b824f1ef105be03a804d116e0c1c04480070006061c88d876b297e13240b7817f02f905be02688b7000e022403a81870ed652fc264809511660c1c161816f0d8a26ac0c589b682df013c02685a9223622cc04485dd07760bd430283cd02430b8435d4075809a013c459800709521294090807502de1b040b986bf07060bd404a4173806e0c1c003800302fe38e403389c3004e218a0b7c04f009a12a42528037094e17740da85430c221fa42bf812f82aa045e3ed8e6680eb013425388b7000e178433b826f163601d2069c0d3017d03266e280171f7d01d6090804f009a12a42528037116e22cc18380c902ce01d44e788ad13d621e401384ec8193048402684a50bba128c1d284a709520324459830705f6274c08b89c68243171c0cc411da62e3a9a088c05f0a4a038e29886c6809f013c21680be80eb013445b8f7b02ce244c4c2807510f1034e1278f86817f06d4880404f809a22cc1838089000e17740da804f05f6034c08888b7017e273c25484a50946270c1d289c701c6046c465811d0f861d4c0ba80e109923dfc4e5411d860e013c45982fb0222013445b89cf01a602fc25484a713a612942ee84a3074a271c07181170cae001c00189010b1a046c465855d10c60a1438581a9091a02242da8955065e05d40bb80e1009613244e593451daa133c7f9411790c606d413589770f861a5c1298415082607947d6411181c622cc02782fb060e013404480d3000e044409c805f094a270c18483ff138e06d423185dd074a0de44bb86970726272c25f89cd0a1e129c4e984a910c6118400189010f86164c2078117023a17e430a81e30bda503420c87e6823b103c45983070d5e1f3c36f899107820aa47ac41179386274c2ee89d50c2217ec3e7411181a622cc02782fb060e02242ee8551013e017c295853101c6046c46588030d75038e0cc80d39166013c17d804d060e02240da80030bc217142d1859d0b5601dc4e689cf0236232c0698473081209ac4bb80e30976272c07084f3085e05ca071c1b50c862242069c04d00ee025418388b305f616744e780171fd614ec7f940bf8112017c24185250a5e0eea027c04f01a622ca04fc089000617842e385512721013e02688b3060e022400385dd036a06cc09c807700be129425183a5017e154c1bc846308c2038c4e189c712ee013c34b83931396027c4048f8a809f01342318379094612a4183808910c6271c4c889771006232c0b7804f10263c82071cdc5019b007c44440bf809a0224003813900ee017c251830703661324219811b019a02fc08886b301c6200c175950109e2232c45f8423114104464c888f9023a2682066c1b322b102fe00384c91166027e15484e7208501de003948e809b22cc04481b3009a01dc04f80cd022204843d682fb017e0614146822b1216045c46a880301c2266c154904282430444066809f009a0484097818502ce283a097c1b321e222cc1158197025e266a0cbc2a909ce4052090c11100ee03340da81211f0e4404127897f0ea64a3c0cb91390456139c45981b3057a4074154899a832f1a9c459411180ee0444444809f1166065c7c384512265065e17d920508a23efa088c0cd013e082c1de85a7079d033604f8077009a22cc04480cd02220bec9028fbf08a222041dc882d00be0f6400684ec82230334044809f00ee013400380c9027210cc02f8f872266114422a888904320ee41ec8835251e0442064c0c91165) (q (ReplayFast.packedGroup 6 0x208c36940f98b4602242ee81b5036614943c382e500be02b4253933b0071026604c80d380364362065c1551d2d02fe73e82c31c610266044805388d2141a026c053009a006c0bf4097a5761b2204ac4b30b9d019e4a2894b0cb224e202ac32d06fd014e02688b31b8a0bec05f404f8006129c44a404d809a0c1c001804f00aa032c02989d30cd21c3404b4053860e019c044804f00aa1bf402680cb0ade017c3aa89cb0a1626ac4bb833f00e622cc00380030bc219fc13c867908ee22dc4e784c9012a0b0c0e8892d0132218c0428295120216340c780530eba1b6c17492e913aa14544c84099809e013406580550dfe000c04c8e948197032c183804f00aa19cc4e480d3139a163c37e80670d9626ac32b804d00e60224003800312020d0407c818f0ebe1f5c07d89c30a5a1e3c02f40d3860e013c02a8673139219ac4e984930e161bf403389ab0cae01340398089000e000c35f89d505a6032c48080910346165c1a087f71386060428c881710421f4c3ac871f08ba06341fa85370aa6273a065c70d00ab0c1c033804f009a2764366805512ee0994a84830713b201544bb80670d921b3429189ab0686013c32b804d00e622cc0448007000617844808303070e1664043805f257a2724281884117ea1d8404a82c30de1019e0278657009a0c1c00381b50006019c1b080cb13aa034c36285b713b2240402a859912ee4af4132811881970c1c36080cb13b1034e033804f060e1b3c36380d30c5a19a44bb827913a5034e02786cf0d8e1bfc033804d060e06d400180d30596025c171866b125a0a0c4e94067860e046c4ec870d060e046c4ec804f0dfe04c40038003060e240408d89d90d82275438486c5139a013c32b804d00e622cc16682e505c20b8c0338185132224b40ae834512ee19cc33589c913a6124c341415d8b26068c0c7875d0eb21d0c3ce82a7101d046e0278657009a0c1c00381b500061bd402a897704ca032c4ea86c70b6e24042cc8349257a046641e92e905960b9438d80668197013c026830700aa25dc13286db0261015637a804f0cae013418380890bc2092c1a3856f0cfa11dc23f88b700be273c2c592bd107a4ba436c8307009e013423b88b7139e022423f805f08fa001c2ee800313aa1b1c0d6852506d213f44e180671daa01541e0818280a70c1c4d58977068a013c32b804d00e622cc00380030366063c3ae875f0e861e3412b82c103a224b42f492fb0a96019a027c053009e0134001811901961b342d68701098a025a065c0cb00990466029804f009a027c36680cb81a6032a04fc0030e062dfc16a4053809e013404480530d9a18b42d4949106ba1434032c17300bd014e02780d300a60c1c02789cd009a01cc00380031202164c032949113b20d2418e881880cb0c1c02789cd000e000c480859300a60134039833506ee0d5c1a9818f12ee1d8442089d9139a164c95e865b13a62da4a7e4053860e013c4e6804d1166022400381b5000606cc03282c31356085404f80d3030a032c172844d116e0e0c4668131139e14c4343837306a63adc0b3821712ee023c02a8251014a13dc11f81771e8a49d44aa88cb00a608c2069c1b50e1a0d5436386db0595032e00180d3012d027e18388b300ca0b0c4d5804d0112000c2f0809f0196102c2a885a10f3e034e1a984c481970c1c4598065058626ac027804d0112095446686db0a6204c41aa8184813f013c0268089000e131c06980070996151c02680890006178408d4065809e013404480030bc20194065809f0232046e20381b9095e150402f4119809e001c032809f098e013404480d384aa14a4466409f809a013c06585e10112000c2a8809f081622f402f40cb8bc2000c23a840b0b42167c468879e80cb0c1c02789cd009a02240038003012a0e0c2658553051a1e7c48084c501f20d4c4d5404f91660c1c044800700061784027897700ca17142d1859b0b4e0aec48084c506ea0d4c4d580cb01e60b0c44d809525820682065c30700ca16944ec804d00e6001c00185a7120220643b088410692161437c4065860e013c4bb804d011217745bf89d900ca017c06589c901a612d425980ad13a6203432c892d01d318540a140d38196013400181b881970224032805f091a0c1c027897716fe2764382804d00e6001c0018255035a12a425384a30dca154c4e1886313a6271c48089cf03520a142ae83490b32032c44d80d3268a4d1c28c872d13aa1d6436d818d0236232c289805b1395034e4e385dd036a17840d9804b00a21bac44e8954819706a428d80270b821cdc1d94065860e013c4bb8b7f0fe60c1c027897706a6034a027c04f009a092c00185b7012e0324069837506e60c1c003852500ce148c4ea82df0a3e272c48081a30b461b144ec83470e0a023c28680890bc206cc27e88050aa210244e7878b00ca156c07488cb12aa0af408c80cb063609ca069c523036a0b2c170872880eb0b841e5404f84960134183808900ea226c292804f0192169ca84805f06ba034a064c0890006025c28685a300bd013e18389ab11660b0c0274075860e26ac4598089000e000c03a80f30586240438685a701921d44069c30713b2092c0da91dd02ba196c4e484a713a5033600185e10f061194257809281931c3402685e1012a2cac4214075836a4294027d0ef04a242da026c307000e) (ReplayFast.packedGroup 6 0xac1dd85dd036a17840d98615017e033c36d811d00fe128c1d28129025e1b04098867706aa123c34b84d501f21ea2097c6cd0ad205ba094c57f00760ac471887a51c5d04762d48031022f046c366407f8076019405f802b077602242f0805f091219dc360817280cb00ac04481b5095202ec1bb837d042a0c040328031809a001c001859d0b56051a015c04d0112001c2ee85a3005600c403f805f0a46149428f803b022e1ee405d8bf90f75045e01580310112168c03f805f0a4a00ec2ee85230c2e15fc05f9477019e18c473c81b51cda03e61278e10819f06d408b40bf8afe00ec2ee8617036a04ba03fc031005606d4254803903f100c601585dd0b4601340448007036a000c2f081b300621494177805f094e128c05f80c90c22083c1bb837d051e067c180864f027a116403f86b881930bbc96380210946129c087804d0366032403f816102be1c642ee85e10c9e3d52065c5e10bba193c1a78dd48193128c253848d018e0bbc2f48007036a07fc07686ad25aa13c41788125069e191205fc0890b46149402f804d000e000c02d873b097e1424230854e8063168c044803100be129c25480370fb2014e2ee8280804f25e4449802710b100c628f85230ba200c401585dd0b4606d40d984ff0d921224334861104222c6424d4031805617742d1804d0112001c0da80030366521c10a86c302360b8c0a3813d041e1844253850704da122434784590d6900ae0268007036a000c0d98053049600ac10a86c50d86046c07c80bf05c60834098802100622214a25837301924c7c09e850b0a3e13f406794cf018e09f43a28a3b123227cc50e8293140d02fe0da802b0d86085407c80530496168c0268089000e000c0d9807100be147c39482e102620dcc0c882bd011e2fe443240718bba185c01d84a7095205542bf8eb28057168c044802b0c8e00ac01080cb00a6092c03985a3009a022400381b5000606cc05f804f0a7a32e4332805f0d9217e428585250a3e13f433481d5110a512c402879b0d420dcc1fa931f027a188406794cf018e047444f88991162229c16986d31042228c3e88070823b013408a8745123204a44de40bf8056032c2d180890bba02fc02f85230a4a184424d40bf805600840658053049617740268089036a17840d9848d0ba211ac251846909521ed428680370322043ca4880c70ece083c960837d051e04ac242864f024a1bcc178834f1e3e3c3c1288f48812f0b0c2de402b80a617741c285a30112025c01585230d7e017c10b846b094e12a42ef85dd036a18542bf8eb3023202fc17b8e28817f177430a8eb30496074405f8931282e0f047474119935a24a42ff89ba8057032c029824b0bba1b2414b8617005603ce07981551d6503ce02786690d460ddc0ea402b8bba032c14b8617012e014c1258385011215fc08c84a9010a141c08e802b126223bc07985b107a500ae015847901e6240a08ec5dd0c2e06d444f88b10732222c30091b1078646f208cc4391131032e029824b06ea1b6c02b80cb0b46013404480070d9252442b7847700be149427e88850a9e4c7a065c6db06ea177436480cb03aa18443ec40cb8db6177430b809700ae0dd4029824b0b46013404480070d9252440ea856f08ee055402f84fd0a9e4c7c04280878afe0472029c5dd010e25e402980cb012e224c09d81190fb2053c1ba86db0c220754364411992f2168c04480070bba06d4001884f023200ac291805f094e262430a85ff1ccd053e0d992fb052a216401384d4827706d40d982150d8634cc08cc979000e17740da8003109e185c318802b1ccd032e043897900e6013408a81b50042032c442803b112623dc28d812912ea04641a582e3059504a61a080f303121a2a065c021010e01cc2d1804d022a0224292812900be25dc08c84a7094612a44ba898912fa216401c870b050a0ecc0d481cf0e5e1c7406392b9029e055c4b980df1185014e00f8052810f014c00f8087036a057404b80990afe39b204cc1b503661f64144866d0db6083204bc78702cd014e029815d0132014c04680cb08ee17845958087036a025c0b38e61101a15fa065c5a3011206d42a791c309f6085a046c08d009a001c065931e80a7026404489790276025c4ba81671126014c0da90991cc203cc01388f7010a21620b3c5a30112149434392c700be0dd42358c7e8277026404481b50276149410b91c2827702642d185dd036a2214a25850d01921d5c8e1851f011217740da85e116561f5446491b6825301cc2d1804d022a0224292805f0192129c25184a9032204ec09489890072216418089851186140417781bb061617aa0aec5a3011206d40d98087006e00e429282ef0512231c107405786ea015a065c08d05f1025e04487870d86032c283809702370d2c180837b0261032e2ee8465094e11a425485430c221fa42bf80ca812f04640da82150d8603e436285a30112017c285851f09fa046c0ae809706a619b42bf84e501950576026800312f2262c449808f10b20b7c0c8849f004e04c431582e30c61046e039804d022a02240038003010e021405e8979131e23dc4c0931f027a012c03194e10a9e25f4464875b07ea125c2b187cb083d04660da82150d8603e43628073009a045400381b3110a00ec01b931f25760b8c10784a904da262c449898f11ee17e426b82df29c2))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c3813d01c30d2c3aa402f8a1601dc017808906e61bcc1bb8375000a00ac02680070bba06d40d986bb057a2fe4070853301d602e401b820d0f3215fc082835b0d8a1564162853e820b06cc0da837506ee00dc106802b0d920d4c9bc86a3034903ae017804d000e0dcc1ba81b3000a177435d82bd17f2031c03b8377066a00ac08a800300e602443fc80bd06a60d6c1328021093617e41ca827d0c46041439f87470eb220843698a13109a2462070c02b009a0bb429080e101c71fe41a9835b0d990386015837701721b1c1ad83570ab205bc7b986a71ed901de1ae8355000a1b22017c089009a00bc1ae8195022100be0448375000a00bc019805f01c64f84071804d000e000c070813d027e0d2c03b40e386ee013400385dd00061aec0b580df027a04fc12480778b361b2a019c5dd0a561342017c04d0112001c2ee8003005e017c292852b0d7605ac06f80e306a204f2017c3750b8a4b1a002c6ad0d56047404486f3000a00cc296805f04b21b6c015804d036a176436b85f707e2049c1308649087a01dc017814104d60a6c02481950e0203462ac830d1ff501de015804d000e000c0758035293203449ba83770602335a019c0890a5a017c36d802b009a001c0da80030366079c307820f0bb200cc1308377024e03ac21e83012932335a002c089023a1bcc35581b30d5a1b6c02685dd036a178497c80770a62017c04686d7000a055c107828f0c9e053c2214157811214c402f808d0bba4be42f081b302ae110c32782bf04f5055e026814fa866155a09dcffb024300ac0da87f102420aa42259041049e40ca090c1b3231d0236015804d000617845ff40778d5a001c35580eb023a04840e985dd25f200ac1dc80890de61b6c02681b50db21b5c02f849b0fb200142fb8129028209ac09d855503ea02340ca87010fd61efc0338076828300ac02680030326024209dc02b0bee1f641dc804d036a09ac14d8049032a1c043df855900ce01dc49041298bba178403180610c9d04860d986ad000e1aac07585dd25f200ac1dc86db009a02240da82ab0db21b5c02f849b0fb2001407e858501a2067449c888b117624ec4928931128a15fc248851b0ace0c5c38580b700964baa08ec04d0112001c0018333064e04f40a280f58b42199a079cdf91d1a105475140cf8bc219dc1e483c324da087ca0b40c98bc219dc2ee861512621b540a14099a6ca028a047c0cb1e9501de0da8697028601dc70783c9126102362ee92f9000e000c4bc884f11920b6a042c2e3052d01de0a18eb124b6136c936406586ee0df4180403186420c02015c08900ca00ac0d6811b00621814363835702621774252805f0a4e0482038c1b304fe3712032c089005606b436686cb0b521812015c07100561b34032807705de01c401581b503660854363820f0a7a125203bc07100ca00ac04480e300ee046c1728031010901de046807180ca00ac0268007000616a4038807706e60dd41ae8351027a0c64391802b00ca16a4038807706ea0224042c05f06224b1a03bc70300ee1b2c03fc2e5026101de04485310d0e209402f407180ca00ac04481b505de01c40c3853100ee0b2c365407786ae1b2a038c07100ca0bbc316804d000e17740da80030366174425392c7021e01dc1bb835d041e104409e861101c2032203bc06505de174408780710c5a16a4015804d000e06d400182cb0d961c0c2b7819f0192038409e407180ca0bbc2f4862d0b5200ac02680890bba178408d8351080a06ec36581d5060214c42ab8325064e017c0e4864d094615bc09280cb0f11019601581b50366019403b807109520a541078085011e0d4403f408f810a046c046c02b0d9902160da807700ca06cc0388295041e12a401580890062017c58b808900e212a4018805f036a01dc03281b3052a083c015807f06ae05ca03fc1b50596023c365407180ee01c4032802b0776013400381b5000600dc3ec809925ea0a5c1bb837d042a0c0401886cd011e1c0c2b78463033e17340a3407780561b6c37b806480e301942ee807100fe01dc25384a90b0501de0158007098e01dc044881480ff01c4003802b099601342a6807700ca0eec2ee8297093600dc30884a9090219a4363407180e2019401580890bba06d400185e10db614f406784a3095200dc97a814106fa193c03686f3019639a400d8e3680e3019401087d90dae019401087d9000e00ac26380770112177430884a710290196042807f00ca00ac04680710db6033c09883530a1901c60158007010a131c03f811b00620224038408d8056001c04284c700fe046c01881b500ca0134044819105961b6c038c0711029021603f811b036a019401d802b009a001c2ee808501ea4c7c046819105961b6c30b80f30d8d03d6015806500fe046c01880890a9e03d412a4085806201340448007000615fc254808500be051c2a780f588ee22f203fc02b011201fc25486cd02e6061a067c089000e01dc0b8408f81121b3436e818680ff0194015804d0112000c03f808f0322064c36586cd292215bc333407f805618b43664065805603d401d80650afe00ac2ee807f094e033c08e8617025205bc71c4129811216ac346411d819e00ec032802b025e15fc01d81b5056238ac71486271bf9033e03f84a700560eec044811b0062017c24486691a4101fe01d80650afe) (ReplayFast.packedGroup 6 0xac1a6873d098900c60318065036606d401986db0bca00cc044866700c600cc36d802b009a022403a80310ff202141a682f9098a19ac0418116806300cc36d807500aa00ec031802b006220ac1f7857f0ab23842018c0330db601d403b808d0b8a015401d8063000a00ac02680890bba000c2f086150bee01bc180803106fa0c9419186bd01764c04034864d088e0172037c0550076018c0158377069602ec3df853e80ab00cc02a86d700dd0216015804d000617840c980910ff20d3417c84c50b3e51aa037c0890a5a017c01585d907e1015604480330a5a017c04680630db60014015804d000e000c2f081b3006a02142ec807504c2021c037837306ee0d441a5834d26ea22d433e86cd0d46166c186813f1aea015415e813a80df1774001830100620df419283230d7a4dd41ce806e810f00cc36d80890a5a017c0428075011a018c002802b009a17740da85e10ff20294055834d0c320be408982690d7a167ca5087130ca5021636b803280c7001c026800300c6051c01986db0112021403a805e810b1b6401940638066022407a80890066020c36d80630262018404486670065018e02680890066020c01580e3011200cc06a80890066020c01583bd119e018a041c59b104d018e1bb83730006001c026813d00661b6c002802b0bba06d42f081b30cfa020c2ac8f8d0172057c03182bd080e194c45a86a1061a048436b845e810700ac2f0867d06ee3fec01585e10cfa00cc186853d0d46182401d95070afe3842040c02b03663e642078f911f1e113c4bf407580ee00ac2ec8075009901de02680070a9101d60ca8193026215aa030c59f0d9900ce00285dd036a00cc030835508da0b2a030c0050112177435a884b0eaa017a02ac1b3065e018415f4033800a013400385dd000600cc09f814700ae0152019c0050bba00cc002804d000e177400181b30d96046c27a405581ca1ada019c26d0d6900be0d98836800b01340448007000a00bc070810500be00cc03b80550f264c0202ac005005e0224070810500be000c003809b009a00cc09e8077028a1c0c32b850b005606d42f081b300aa1acc3aa80dd0a4e067c10a813100e60dec16682e30de60d9401d8127012e153c07e8071080e0db42aa863f017a157c32081550afe1b9a02ac005005e0224070810500be000c003809b009a00cc09e8077028a1c0c01585dd036a17840cf825d01020dec03a86f30d961edc09386bb0a42153c02a840706da070c31f80bd02aa15fc733801b1c6902062ee8049065a1aea03bc1b50a4a02043654033811200bc070810500be00142ee80770a5600cc35d80df021501de0028089005e0384082805f0666049c22c87030cae142c04d802b00ee1d5406e852709d61a3c9d193fd0106012424d8693010a04a40aa80868107001c02680030112153c0a382cd05c6067c01d8073012e020c23c4097805624e44a38931127e1b4407d87d7103d020e01d81b5036603f403880970afe03fc04180610259025e0da81b3097a1a9c44b4077800a022401780e1020a017c199812708b201dc381809b0056013400385dd00061aec07586c50a42141c3db80b700920474174817903864ff42a78147033e01cc04b808300c2018c3d180ef017e11e2077c93b12620e4c49a40bf872206d40d980fd01fe225c75984d305ae278a04bc04b0c4206d40ad857f11a6040c0aa82b1012e399a05bc02f01c20414381800500560134003838101de0974349849b17f21f6405b80be81d706d436582e1059501de070802f020a022402f870301360014015804d000e000c03b8139028a0ccc22c80eb0d660504024825d033d05062858703005602240da81b3059a0ba417582e106ca1b2c1d485210386082449c8947111624ec498894109221c2436881a70ab61624a1b40eb8112001c017809b009a000c09c814508b20014070810500be1c0c03b802b0bba06d40d986bb0fda149c0ec93a3033e03ac3aa94bf0a561a3ca258085041213a49254139828200bc0708105011204e42a74141800a00bc07081050112049c02f4139800a00bc07081050112017c2ee81b502720dec19682cb0eaa1aea09cc02f01c20414381800303ee00ac2f08407000a022402f80770de6073431f819f005600bc07081050e06178433c80890de61884002805f00ee177412e8083009204e435d8755055e14ac95d868f006e15fc0aa8e8a827317740da81b305d20bac1708613006a0fb41048102823b001c2ee82b50fd901de04d802b009a022400385dd000601dc09e833308b2049c2a793fd023a074c12e87ab0fd9049e00382ed09fa04e426c8532823b0ccc22c86570a1600ac00385dd036a000c2f081b3080e4ff40fb81ab0c7e074c33c87ed04ce0a2c06f827105120f5401a83ed0412165444541058b5a167c03b40e1800a038436440558366015417482bc81c303840178005026201d436380eb8b4e0372070c02f000a02242ee80e100be1b1c06e86bb02c61fcc36340e1805e01dc00280e080ef01340038003027e051c1998300805f00140268089000e000c03b802f00be0414075411180561c944a98ec1044a3ef2082c04d000e000c2cf8351028d03ae425834b028e03862cd86c6805f01dc04483730de600ac02680070006171401784d901d64ff42a780e1028d03ae03b804d005e02241b984eb000e)) (q (ReplayFast.packedGroup 6 0xac02681b5000609ac2eb8191012100b60d981b50422009400285d10b8e00ac0268007000600b40188143109e214449c894504d600cc5bf8091032224b44a5873d05660cf41c08215123a4b1c494830f11160b440454031836606d41088025000a171c0158007000600c44278b7f00cd00c601681b3036a084400285d100561efc038847900821cf41c08215258e00c4255857f1d6612f408c82c309a900c601581b5008209ac39e8291000a171c5bf879506fa013404485dd000617840d984072626193c01886f3276e032c117860700a20894414886e808300ac00185d5061900c6001802b0bc2101c01280050b8e013404485dd2626193c3a6873d16fe0df43ca86f3006100b60d981b50422009400285c70056013400385dd0006178425984af080e0e9402e809f015201e43b8802d061a019c3ca86a9006604f422c8031819620e4117402d8bba00142f081b3036a084401284b3000600ac257840700ba02a403c8771074a0202012c0050b8e00ac2ee81b5000617840d9824b004a15bc027809f012602a4066830d096612bc0568079074a1dc40168031042201fa018c025000a000c125802b0126013c029402d804a0014001824b0056024c05684b3009e15bc2e3809f061a17740f180e8804b092c002802b036a00942dd8031007601040438055005a202403d807703d2477203dc03b000a171c015807b01061564037819e810700142ee84b5052a184436d92f480f700142ee8615096a15fa03bc0050b8e00ac00185e1096612ac2ac8407033e01bc03b402d808200b202ac00500560f5a020c025006200ec015824b000a16ec2e386fb0ac2010418685690e060dd41bb835725ea05bc35f844080831bec018802b0496001401285bb0bba000c2f084b1095a101c1d28054807700142e892c70d0e0bbc22040318056092c00280250b76013400185e1036600ec25a84ad0a721a6c20383e510924c4c01886fb05b100ee01285dd000a0f9c14040318056092c00280250b7643bc00a802d8056092c00280250b763fea012c24b00561784012802f0cf200b2017c005036a06cc25884b50a7200dc1778664805b0f14012824b000a17442e3802b009a06d40d9802d095612bc01b803905de083c0878377042a0a3c0cf870303921564186840f0ac23eac1618110805b009400280890bba1784018802f005a12cc05985d309361f34174837b0db61dc403d40318056009412580050ad20c3401884b707b23fec0da8833049e00648e04031849600ac2b4830d000a171c0cf83730006178420380890bba12cc05983b9074a01e43b886f305b2032c041402d804a00142ee802f09660e94016402f8056092c0da85591ff618ec7d640258496001401581b50366084401780310076010425980250ab21efc2b08945127219743e04025800a010425584b3049600bc01d8031036606d410885d10b8e00ac02685dd0bc2067c2b48375061a4b1c0a1807510a24c4c327891d004a0782020c24b005e00ec01881b3036a084400285d10b8e00ac02084af0afe4b1c3438375033e0692020c02b0772092c017803b006206cc0da82110bba000c2f08407074a010434b8569019e032201dc031036606d410880050ba2171c25884b50afe4b1c343837505ca31fa018c1b3036a084400285d1005617742f086790d221a6433e84b1096a12b42b4857f074a1564963803b00620dec11f402f8496001401585e1010a021c33c84b1095a00ba043c1b51c1e005c735402f80560ee40da85dd074a00bc07c8e6100323802042c6fb0fb901de03b8850810720c49094081828601fe49a891d074613842c0407b8de61ada029c0050966014a03cc005095e17742f081b30f4d01de015802512fe24842e48e9b08a23a92012c02b036a01e44528939004a39ac1278e7680eb06d4135802b000e000c0d98075006e08440a1857f10a224e442780791c1d01d60da826b0056001c00181b300ea08440a188511272213c03c8ffa80eb000c01585e1000a12ac20383bf091a06d40d980210ba60dbc03780f1051e2124107862106f6015c171823f0c5215d4025828501321a22037c005036a06cc1ba837725ea1d0410740658dae0562031c88f10aa009448e40618056013400381b50006178433a86790ea60d6c1808151028e04f498994ce805b000c01585e1080e001425b80ad005a010433a867906b62092020c5dd0c2a00ac0da805d0d2e010450889df127217fc21d87ce808301742ee861500560ee402d8061126223bc1e0807b008101860da826b00560ee403089030fbe01ec7d581eb010101861e085ff008201ec48b405d836a09ac2ee861500560ee44bf898912f224842ff805b8202016c93c845124d9016e22b845524c500c601583b9036600c202ac02b077206d412980410fba1a5c22783c313bd01063f18fde8063078414c40058082015401880050aae1b2a002c08900b600c4084805f00aa010402680070006001402e8061027d0176044805b0062042402f810700e9001601880050bba017202ac0410062001402680070bba000c1728055023604c436383550aae04f402ec0df0711015602a803080b7010401886870d8e1b2c02ac35700fd0106003804d011200c4292805f0b4e000c2cd814700ae04fc1928319000a177402d86bc8077013400392c7021a015c020403380ca) (ReplayFast.packedGroup 6 0x7044314031800a009c017802b096e0f6400185e100521774036864f1dc6007479d402d805e00a40138005005602242ee81b500061784016826b015a02441ac873d05660df4036864f0de6023a016c031005e00a40138021004a00142e8848d005601340018989009e2164049879701461cd4408802d00ae01ac0af804100ea1a240878621070200ca020c02513121e5c42c802b12fe00a400285c7091a013408a830d0082101447b855912ee165c19d4057809e00b4014802510b200142468027004200bc4c4879701461cd440885c7005617742f081b304861884325870f06620c3411f83770e0500b60028027005e00ac25b83e30006024c012897d0bc2101c01485dd00da193c016404f805600944bf802f131200c400185e1080e00a401380050bba12cc05980ad00f21dc41dc83050f121a0402d4031805e000c01585e1080e00a40138025000a17740da83e707ca12dc05980ad00f21dc43c4826b129a0c4c4be402f800600ac2f084070052009c01280050bba06cc25884b50a7200bc34a869b00620e94424804f12fa01b4016c94d06261e22014c025000a06cc025802d00ae00a425a86950d3600c4121880680af009c002802d07ce12b424a4053804a21640d48797004e008400285c7091a00ac37192b70ab20b3c9d08974807700ac00284ad0bc219e4257802510b2262401380210b8e067c3818559061a1b8a016c027000a171c01581b5000617840d9802f005212ac257803700720bbc10783770512024c33c819f0e060342014c02d009600942ee85e1036600a44be86eb007501469c6826a8077012c16e8732805b012c0138025000a171c01585dd036a000c2f081b3081a101c0168079048612dc32586eb07b20cc404986790b2208fc1bb8215033e1c0c4ba8559061a43bc1618faa805b1034014800300561784203804b004e0084002804d022a1774327802d096e04941f1845909c225bc4af885512d600ec0398091076604ac39689670fc2145a01dc025129a000c01585e1081a101c00285c70c6e2e4c41d402d8bc21774206864f0052000c0158407004e009400281b5096602d405683a509c22534135938d04cd00a60258027000a171c0268089000e000c0d986210486032c3798459064e0dcc09286550279009e002802b0bba06d400185e1004e00b425884b5095a1a4434c8407074a00cc036803b0052014420b841b014e3ad2028c0290076001401684b5095a009c34c8691006606cc0da8695042224d44ad822900e100a6002802d096a000c25680270d321a44019806d036606d434a8211096217742f0805110d624d41b580290a39014601d8005005a12d400184ad004e1a64348803300da06cc0da8695042212c42ee83a50056178420383b90626255c48e82f305b500ee002802d096a000c25680270d321a44019806d0056178420381b3036a1a5410884b10bba0e941dc8052805b009c32b8005091a00ac02685dd036a000c2f081b30cf200b43ec874f051217e401d807325ea0dec36d82e902b21844259878f066e0144025931300d62124095862100aa015c34281c110162114801887e80af0b9c002848d005622bc5088a3305fa28a202aca05038221aa028c0050bba17840ac808903661bac3798c9c805b00ac2f080270cea19e41ad80050bba000c0d9802d0aee12cc2578573012a0ee420383a5015201e437580510196014e0298931126a247407984e10ce20f0c79a4051809a001c0018459013604f2016c02d00761a1c00285d1258e015c17582e5021a031c028805388f2003c029405185ce25144288929125a24940d482850f0a4b6403e402d8056178401386750cf20d6c00285c7036a00b45c9849902a20154028888b03b612ac2bd4055800e013401585e10cf200142e38b93000619d41ad81b50ea60c040a38151011217740d9857f00c612ac20380612626193c2a781e10de6008c41f80cb09c21e22028c1b50056178401386750cf20d6c01681510ea6001402680890bba014425593130c9e1bcc0658e0d002e39a2016c02d00aa09dc0da81b300ba475c0f8914c80bb06cc0f481ed23110156016827708f2014e0da801b1cd9014601585e1004e19d42ee861508f23acc34f80510d7e1b0445789bb01ee288a028c69f0bfe1afc360889f135a03dc4f3402d800a009c05780730056178433a86790cae12344a28851050a00b437180a10e5a1cd43e988110d12188402884ab02aa16cc35f893e80a300cc2bd402d90a2251400285dd0bc206cc2bf84ab126a16d403180330c42170c3754027800a171c015804d011217740da80030bc200b401d802700a218541f084b30956101c029826b16fe02440c8873d05660df4989864f0de6032c11780f300c613847a4860700cd014e001802b000a00b42ee802700a2185425984410076009449080930b92021c18680410d7e1b042ac812f1bf90146013802d007617e4002880d00a212cc0414051804a262400285c70056013408a800300de2164049819f0e0623dc2ac830d0dd2263a013c02d007601540128005005601340da8003036612c425a84ad0d361a74018897f0126009c15680332626253400b81e08067000c0d9888c805b0094002802b0bba06d400185e10366084401684b1096a12b41dc83a5080e00c44bf8859124225e4049802905ae016a018c005096a))) (q (q (ReplayFast.packedGroup 6 0x3f3a041c6a700063fcc001801521cd00b63539224800b21c48664003800a14145b0838b07d600d4245861f00060eec76e94eb119a18142968039010644cc38384b90fea00b426f94a9098602241228535012a2eac8cf4095a396006c80490ad21ba3b7c0a5825101cd000e002850507763b74a75848b119a181401c8b6107160fac01a87070182000c30f4083800a141424587f5000a14141dd848b29d6020c466852d005a52a2041c38b000a0fac01a803929d611342828b6109160f7410b861f09be1bb426186bd0a6a0a8c1fe87c50f921e4438b8095003641f48638083216d02561c5800507d600d401c850516c2122c30f8edd07ba53ac1dd87070182085c4668003048a137c261853501120efc789808b0129000e36d84df0dda130c35e83ff057a5404001865081130014a7583dd042e0e2c1f580350e0e030401c850516c20eec245825f02ca07ec044809b06f6187c37784df09861af41ff95010ca1026e0f9820303bd01963fe8064812f0bec83e40938c362caa045c415254a372201dc2a927cd001601680048057186c01d4005800a022c0158fac8117001400b809280531534960400581160014383803f21a6035c01490ec8117001400a8707007e3f6406b8ff90053186c1b34005800a437c393800580520014015c01b1ef100a600b80058126022c015850507760fd4a75950307160fac01a80970d8e14b436682c7005a52a438380c10c7a0b241df844d1fb21d2c0148ec31ff200140fa805327b607cc37794052779026600a90c6805700b40b4850507ea53aca81838b07d600d404b86c707761b3416382c90e0e030c1df844d00524ef420a840d0132014c11c808900561aac32881f5002a3b9204cc01521d9025e2d4866f090d025601691b681273eb400a90a481231f243d983f9076e0e5a001c4b10005023e1c788a8811b10ac26e408b8e0e53ac11987f481131834423408788d24eda042c88311c60fa2041c2fb03ae0a82040c0431e4d01fe01f835e80fb007c00d90ba80f7477c0278f1480f3006c8664077844a372495192ac80db007c03640758036429a01bc38f006d01c620a8b8280df006c770406d803642aa035c01b2191019e00b8fc680cb08b4a4d4041808241f400e912a8083010488e86a700c9008e2f9802280cb00b489c4063844a06fa020d1430081015643487c91b910126103948d07be091c2f38ea90c29010689c912500820154031913322561c1c014850529d600fc060913d0776540c2268053077e1d2c301852d0aae0fcc83e8ef1002a1b6c0028f8704be3b740528049046a1282013c3e7004d0106031838f225600a4020913c80c7007483e405580aa4402020c0410fe901862f9803480bb17cc1af405b8b9617142a983d080af089c3b78717053e06fa02ac01b20f9000e001811e80a7000c0a9405180064d6a027c00317f901360018be28087000c94b40418006207201dc003264900e6001931c806f000c9af400b8006002a01ac0030bc500a628280288067000c5994031882a3b12017c5f503f500b628288872536096c2b883bc805752f4261402981ae010a013c1dd27de09da012c0030265008611292b0800f108401b40058162080401a4003800600b40138005000e12ac2578039095a00a401285c70056178401083770512067c4c4867910b201042ac81c0804300142e380070ba200bc11a8021004e12ac257803700720bbc2568025005617740da85e10366083c024823f0bf2056419a86350c9a09ac3568989008225cc18a8052805f00840168027000a001c25584af006e174401c82ef021e00a402681b30f1207241478240805b009c0028007095612bc01c84ad004a0224310800300421bcc0168289051e32c2016c0890c42000c01086f3004e001400384ab095e00dc01c82ef095a009401581b50bc206cc024824100a232c2010c027000a001c25584af006e00e417781b503660dcc1be8753041e17e401d4003804e001400384ab095e00dc01c82ef005606d400181b301260a24032820e800f009c00285c7005601340448007036a000c2f081b3080e00bc0168031096e00841f38621009e0974019806d01961bcc1968459064e0dec0a2820f0a9e174c09a8c1e809f00c40108621005600bc2f0802d0cf219d41ad8089036a000c3a981510de601b40654031805600bc2f0802d0cf219d41ad802710360012010c02b005e178401686790cea0d6c32b8003080e00a40138005009a001c2ee81b5036612dc1df83e707c60f640188221050e0544019807301221bac0fa805500d61b6c095804f00ae1b2c3da805b0992133402e829d004221bc43e887f10f20fdc90d9235073e17f49994021809a00ac00181b5005e178401686790cea0d6c0188151012206cc2ee828700661bac035812b0cae00a40398055004e0084002848d013a07043968a1114521f4c17f405d8bba17840178031005600b433c82870066192c0268003036a19d41ad8151012206cc375806b0256001c0028027096e0f640fa86db00ae1b2c3da84c90d6601cc32b8029134a070442e405b805600bc2f0802d0cf206cc2ee8031050e00cc375867506b607d402b81b502a201cc32b8029137607044304057804e001417292bb0ba5013e015802f0bc200b433c867506b6177401882870066192c04d81b502a201cc32b802913a6) (ReplayFast.packedGroup 6 0x30c02285cb01150116271808d00c20114218929b095610042618521009d01160308045011a05342f984e32596131c2008547080601d404d83a0813f026404ec0030091026e3fb81b88133007c00180d280e3000c25c93f300be49bc0388064812f2f548ce4095806646fa049c721238a000c83c91b88087010c1c78004810f4d0c87340858bb607ea03cc05900f23dba03fc6810452106c330403d807a01d2032c0651e7901f62f881fa80ef006400a909880d3000c932404d803a425a024d1c3003a429201dc225273200ec3bd402f8022007c00d8076802300441c694b9012601f40178011000601240438017009a3f3a017c5f506be01fa008c011012200bc00186a716d50046048802f00223a1a003c38f007202940348de7010a001a034c069008501ae00f806a812701fc048802f00061a9c1ed4091803e034a045c5c50a42154c443407f803e0044743807f00063a72044c7b10f8e0222037c06f0c65022620a87391b910126024922480b3007402c408780062f7a000c00100e9020e00180d8800b001403a4061871e018203bd08b0006421a03ac077256a01d203fc6a71d5901e60098dfc80ef006403ac08300ea3f82014d12b20ae00a493440758106005486c40718bde0932037c717105d017e17d8020801b00347184059802a003c703405380064362000c001003a431a018c03110d213343e4885e8077105402c4001800a32bc037803f018600049c7803d00a6078ca18804105f600742f690ec800350c40378caf007601c400e80050186010417d83a70c3e0304000800321de437c80990d3089e0aa4009805f1c724ac402d8ee500a202941108f65086e0fa2038c005018601041d3861f003a0bec87790df089e4a6c206843d04623b9201dc005195e01bc1d3861b0186030400e90ed012e00ec809406fa86201bc1318067291a00141c78043271e078c01e8caf0292007486f8ee521d6434c112841527fd01be6578005071e010c038804d00de007477290ef21a6113c02f90b680e30524002403d807a2fca02fc869082a421202ec221046e08f40f99388806321a4038402d801e39f2002c05f005a01740188075012600bc03b800501b2493203acbdf24b10176016805f006201fc03c403180ba00b602f802d00be01d403f803f06be41bc018862e80ff021c23881b0805b0314016407b8e2e428201ec263292a00f423b861d285e04dca41819a80bb01749344075a69e06f202fc05f00ea013403cd277000a490a03bce81001e42fa03ac05f009a00bc395406f803a437a033c013003a38e2015c38d0055017e02f81bd24d1017e9a7805d803a439a013c207004e535a02ac00322f101460528207040a1fea027c50300bd01162a680c3259500c6353800587ea0014018800f0006439a018c0031d5900be017804f247500be017807f008900be017804f0062011442980c50dc10116017804f00620e2c005805100aa011400b8fe480ab013c018911c80a30e2c0058003222a0114033402f80ba0144027802f2351014602a8051018a01d2028c031008201bc1c58051009e46a402780751e5e07bc8b44075809e4892037c04f23d50156027803100060e2c88a91a1243a01bc0fd9401007e17c41258051247e3cac02a807723c501be027800322c201bc03a8fc680df00c4001804f071644540378f2b00a200543bf407580f2478a037c003009e45840f791e2809f1a9c027800580ba1a9c00280030036439a024c6a724b1001600286a70006474a002c6a7000a07ec001918500620104044838b00060364028804903de0192002c6a7007e00c41c580050082011400540058bea001202ac0550771001600180410fde000c224838b007e0144001806f000a07bc43d406f80063ccc78e833904450156a0081fd0f4100c602a8031247501563538031009f000c93b403180ba020c01880550ec60efc0489225018a013c29d808b1e5d0156018808300de015404892470a7600bc03a807b1b9207143e484d30e2e46a4956822108a6412a03dc0c5009e3cba03ac075232101a600080a5047616bc2428069087e0cac06d817480ef0efc43640558062491c041803100de024402a91eb018a013c29d9169235201dc79740558062020c037809100f600c404180c5009e14ec8b480551e5d01ee0b280c50a760eac03d81c50116133426983bf07ba097c81a83b9042e026c15c816d01d902460188003248501e61ee8edd0006059419c825f247e026c10d823510cd01be91280318d4e00c403782b7010600c403785f103f6000c04480d9009e000c8e99289241a3d1c874801b082a1c5c400809080df020c001808901b2013c001804900ca461420a82251d8a3862032c0031e8d0126001920c8063020c018802f0006012406c804f00ca025404c8079000601ba04cc0030cc502560018f0d233201e6114871108f5019600191cf0036438a024c031005e000c03c91ae8063020c001803100ca122c92c928708f61c5c5df804880cb00c404180030112036402783b500064a1c94187af177e104c001914923a23c3474880648093452485091988063020c00191170092048c04480d9009e111404a8099013a216c9a987810e2e11ec0188f42813b090c8a9920908261a0443b8c568133000c8bf927f0672481a04ac00323062dcc942408980064962041c0830132)) (q (ReplayFast.packedGroup 5 0x3e00191fe801b0044007800d00e6014a008c5f50019003e006801101390036022805280130024007800d0bea0182006c00d000600e400b400f8022000c8e185f503f6000c66340098012003c001804522f201140018033012200d2019c033008a01d404780310076000c1c7805a8077000c937805700a100ce01180450006492a017c003006600c4793400f80ca003c001800123fd003e85b85f5005e07ec0078e78805f00440018e128013000c932803b0012000c0009264801317d486f800903f6000c00e8638801b0104006802f009e4d64033404f805e00440434041801a00bc00880230006010402790fd235600fc784803300be000c8ca838f0f0221d404a404f801a00bc0019359198d0106006802f0022000c04990d526b218e2006c02f0bea000c02081fb001901060018016805f00bc03a4017802e3242019c003012d00be001802f011e4e3c00081e311120154000800323fe000c2f6926e805f010402c8033005e2c94027402f8972010402c802f006700cc032c083000601b2019c38f00660264049806b00ca01be00e807080cb0e3c01980651b0901ae001919d237e019603d805080b3008c00180590046000c035403b803e024a003c0070075017e003808880bb001c0374031800e00c202dc0070101002e003800a80a3001c4174043800e2fca01fc0070085009600384c88037001c0124017802e01da004c0110125001e00384b90009001e003801b000e0014004801d007d01260fd802c807f000c8bc80350092000c03c8e9c806b000c8e14009800a000c0db8087000247fc00280c3036e00fc06080870002002401a808b011a010403a800320ae008c15493f300be49bc032805d00b601e474e8051090a220c7b2408d8006186c89591ff20ae378c937408b800a06dc00080032461021e04e80048107000c70f4079801e001a024c03f03f5001e0248011214a0124003803f00e7004c0fd8e38800f43640038079010601ca024c04500f201cc046804580020eac00f8048800f01e485c80c5010a01c400080191eda001c8629359260d001e03c90b9018a02140388001043a430402290bd078200647b690bf0182000c2278013277a38b420a80071db501e69a1802321cd01c65ea9094808b0114043400d801a01e2022c04500e2022c046c0c5010a020c86c408b80e201ca042d0bf000642ea039d0b921921a9c00190cc80e300fc00f90a5000201860fd806680b301348d5400d80e6006402c800c809f0014001914680470524022809f029a138c0118003018610c494d804f00c20004020905722f248c4154807123fd0186255821d010a0fc2027c4e30862) (q (ReplayFast.packedGroup 4 0x402680010006001c006801d00363b5a003c00f0016187c01b40018006000410e800e8007003c008800b000612e40038085004e00b2007c023001e000c1c780070026012c02d80748027004c003800f0016000c91692191e4e48bc9158229083601fca4d84cd0ffa1ffc012805f0e2e489c769854d1111004e001800f000e477a007c023001e001c912400f801e003400e80071db5003e00d8019001e00fc04c8fac801f002c1c780010bea187ca14400d800e027c006800b003a000486180131c5a1594a0090c104960f04436400d803a001c853400b801600440058003000e01d41c7800d0096016a006c00b0006003400391df22ba008c90c802f0056489a006c0070972002c04280030be20122005c00700de000403e9306800f003400e80070065002601e8008800f000c8ff8003001a027c003801500863f82003c069000e027c006800322f2008c001924b198a500403e824b00ba49ba003c09f000612e40078023002e0aa400382fb0066492c018802924c9001e00b82a9054601d4011800f00060e3c01990570016011c925800724c9005e04f80210056008c00780750006492c9328031002d0086011800f000600cc010806324962224937876d00be106c3d89265073615342668024806701d40018017807e3cf2008c0990069) (ReplayFast.packedGroup 0 0xa027c0048001003e000a000c0230006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33981 : (runProg 6 (evenMask 217) (s33981,get4 s33981 0) p33981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h61 h66 h75 h85 h89 h115 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s33981 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R Z7175 u75 75),(R u65 Z28 65)⟩,⟨Z1021,Z4602,(R Z7660 u85 85),Z1021⟩,⟨Z1905,Z5316,Z1905,Z1905⟩,⟨Z2648,Z6735,Z2648,Z2648⟩⟩,⟨⟨Z330,Z4042,(R (R Z7308 u75 75) u85 85),Z330⟩,⟨(R u32 Z1218 32),Z4782,Z7819,(R u32 Z1218 32)⟩,⟨Z2024,Z5603,Z2024,Z2024⟩,⟨Z2841,(R Z6832 u89 89),Z2841,Z2841⟩⟩,⟨⟨Z588,Z4212,(R (R Z7422 u61 61) u125 125),Z588⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z4973,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2226,(R Z6126 u89 89),Z2226,Z2226⟩,⟨(R u123 Z3256 123),Z6955,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z737,Z4394,Z7547,Z737⟩,⟨(R u96 Z1652 96),Z5150,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6434,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3524,Z7074,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3863,(R Z7204 u89 89),Z141⟩,⟨Z1095,Z4674,(R Z7692 u89 89),Z1095⟩,⟨Z1948,Z5372,Z1948,Z1948⟩,⟨Z2734,Z6758,Z2734,Z2734⟩⟩,⟨⟨Z378,Z4084,(R Z7327 u75 75),Z378⟩,⟨(R (R Z1275 u9 9) u17 17),Z4850,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2050 48),Z5717,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2890,Z6857,Z2890,Z2890⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4258,Z7448,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5066,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),(R (R Z6230 u61 61) u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3339,(R Z6978 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z777,Z4450,(R Z7581 u89 89),Z777⟩,⟨Z1759,Z5197,Z1759,Z1759⟩,⟨(R u112 Z2431 112),(R (R (R Z6530 u61 61) u89 89) u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3616,Z7097,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3885,(R Z7234 u85 85),(R u65 Z225 65)⟩,⟨(R Z1143 u85 85),Z4734,(R Z7714 u89 89),(R Z1143 u85 85)⟩,⟨Z1971,Z5438,Z1971,Z1971⟩,⟨Z2775,Z6789,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R (R Z7347 u75 75) u89 89),(R u65 Z441 65)⟩,⟨Z1362,Z4913,Z1362,Z1362⟩,⟨Z2122,Z5822,Z2122,Z2122⟩,⟨(R u123 Z3032 123),Z6897,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z667,Z4294,(R Z7489 u85 85),Z667⟩,⟨(R u32 Z1578 32),Z5092,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2326,(R Z6307 u89 89),Z2326,Z2326⟩,⟨Z3433,Z7011,Z3433,Z3433⟩⟩,⟨⟨Z920,Z4510,Z7601,Z920⟩,⟨Z1821,Z5225,Z1821,Z1821⟩,⟨(R u48 Z2471 48),(R (R Z6597 u61 61) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3663,(R Z7118 u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z287,Z4002,Z7273,Z287⟩,⟨Z1192,Z4761,(R (R Z7762 u61 61) u125 125),Z1192⟩,⟨Z2004,Z5487,Z2004,Z2004⟩,⟨(R (R Z2808 u51 51) u53 53),Z6809,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z498,Z4170,(R Z7377 u75 75),Z498⟩,⟨(R u96 Z1440 96),Z4930,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2169,(R Z6037 u75 75),Z2169,Z2169⟩,⟨Z3158,(R Z6925 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z703,Z4342,(R Z7515 u89 89),Z703⟩,⟨(R u32 Z1629 32),Z5116,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z6369,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,Z7049,Z3465,Z3465⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4560,(R (R Z7635 u85 85) u89 89),(R (R Z988 u67 67) u115 115)⟩,⟨Z1856,Z5263,Z1856,Z1856⟩,⟨(R u113 Z2517 113),Z6673,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3733,(R (R Z7144 u61 61) u125 125),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3827,(R Z7180 u75 75),(R u65 Z32 65)⟩,⟨Z1027,Z4614,(R Z7668 u85 85),Z1027⟩,⟨Z1922,Z5322,Z1922,Z1922⟩,⟨Z2671,Z6741,Z2671,Z2671⟩⟩,⟨⟨Z340,Z4056,(R Z7312 u75 75),Z340⟩,⟨(R u96 Z1232 96),Z4800,(R (R Z7829 u61 61) u125 125),(R u96 Z1232 96)⟩,⟨Z2028,Z5624,Z2028,Z2028⟩,⟨Z2864,Z6841,Z2864,Z2864⟩⟩,⟨⟨Z606,Z4220,(R Z7428 u85 85),Z606⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5007,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R Z2237 u75 75),Z6134,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6962,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z745,Z4406,(R (R Z7556 u61 61) u125 125),Z745⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),(R Z6474 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3533,Z7082,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z160,Z3873,(R (R Z7214 u61 61) u125 125),Z160⟩,⟨Z1105,Z4694,(R Z7698 u89 89),Z1105⟩,⟨Z1954,Z5389,Z1954,Z1954⟩,⟨Z2754,(R Z6766 u75 75),Z2754,Z2754⟩⟩,⟨⟨Z383,Z4096,(R (R Z7333 u75 75) u85 85),Z383⟩,⟨Z1315,Z4868,Z1315,Z1315⟩,⟨(R u112 Z2065 112),Z5725,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 Z2983 122),Z6864,(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z647,Z4266,Z7455,Z647⟩,⟨(R u96 Z1556 96),Z5070,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),(R Z6253 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3376,(R Z6984 u89 89),Z3376,Z3376⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4466,(R (R (R Z7587 u61 61) u89 89) u125 125),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1763 u66 66),Z5203,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2435 112),Z6535,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3620,Z7101,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3978,(R Z7242 u89 89),(R u65 Z238 65)⟩,⟨Z1147,Z4738,Z7734,Z1147⟩,⟨Z1975,Z5453,Z1975,Z1975⟩,⟨Z2780,(R Z6795 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z471,Z4142,(R Z7353 u75 75),Z471⟩,⟨(R u123 Z1404 123),Z4917,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2134 u121 121),(R (R Z5951 u61 61) u125 125),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R u123 (R (R Z3047 u115 115) u121 121) 123),Z6907,(R u123 (R (R Z3047 u115 115) u121 121) 123),(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩⟩,⟨⟨Z671,Z4306,Z7494,Z671⟩,⟨(R u32 Z1582 32),Z5097,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2334,Z6329,Z2334,Z2334⟩,⟨Z3439,Z7027,Z3439,Z3439⟩⟩,⟨⟨(R Z932 u66 66),Z4522,Z7608,(R Z932 u66 66)⟩,⟨Z1834,Z5236,Z1834,Z1834⟩,⟨(R u112 Z2476 112),Z6602,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3670,(R Z7122 u89 89),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4012,(R (R Z7286 u61 61) u125 125),(R Z294 u66 66)⟩,⟨(R Z1196 u85 85),Z4767,(R (R Z7781 u61 61) u125 125),(R Z1196 u85 85)⟩,⟨Z2010,Z5516,Z2010,Z2010⟩,⟨Z2821,Z6813,Z2821,Z2821⟩⟩,⟨⟨(R Z507 u66 66),Z4178,(R Z7383 u75 75),(R Z507 u66 66)⟩,⟨(R u96 Z1450 96),Z4936,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2176 122),Z6062,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3182 u61 61),(R Z6934 u85 85),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z714,Z4352,(R (R (R Z7521 u61 61) u89 89) u125 125),Z714⟩,⟨(R u32 Z1634 32),Z5127,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2362 48),Z6385,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3491,(R Z7055 u75 75),Z3491,Z3491⟩⟩,⟨⟨Z992,Z4568,(R (R Z7639 u85 85) u89 89),Z992⟩,⟨Z1865,Z5267,Z1865,Z1865⟩,⟨(R u113 Z2551 113),Z6714,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3758,Z7148,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3831,(R Z7184 u75 75),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1038,Z4634,(R (R (R Z7677 u61 61) u85 85) u125 125),Z1038⟩,⟨Z1929,Z5335,Z1929,Z1929⟩,⟨(R Z2675 u115 115),(R (R Z6747 u61 61) u125 125),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z4064,(R (R (R Z7319 u61 61) u75 75) u125 125),(R Z348 u67 67)⟩,⟨(R u96 Z1241 96),Z4806,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z5658,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2869,(R (R Z6847 u61 61) u125 125),Z2869,Z2869⟩⟩,⟨⟨(R Z616 u75 75),Z4230,(R Z7435 u89 89),(R Z616 u75 75)⟩,⟨(R u32 Z1522 32),Z5057,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),Z6150,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6967,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z764,Z4426,(R (R Z7567 u85 85) u89 89),Z764⟩,⟨Z1712,Z5173,Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R Z6493 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3559,Z7087,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z186,Z3877,Z7221,Z186⟩,⟨Z1121,Z4708,(R (R (R Z7704 u61 61) u89 89) u125 125),Z1121⟩,⟨Z1958,Z5411,Z1958,Z1958⟩,⟨Z2762,(R Z6770 u75 75),Z2762,Z2762⟩⟩,⟨⟨Z391,Z4110,(R (R Z7337 u75 75) u85 85),Z391⟩,⟨(R Z1333 u58 58),Z4904,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2073 112),Z5744,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2989 122),Z6870,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z652,Z4274,Z7464,Z652⟩,⟨(R u96 Z1560 96),Z5074,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),(R Z6261 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3394,Z6993,Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4478,Z7591,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u3 Z1774 3),Z5214,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2458 48),(R (R Z6566 u61 61) u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3639,(R Z7108 u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z263,Z3986,Z7253,Z263⟩,⟨Z1161,Z4752,(R (R Z7747 u61 61) u125 125),Z1161⟩,⟨Z1990,Z5458,Z1990,Z1990⟩,⟨Z2784,Z6799,Z2784,Z2784⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4152,(R Z7357 u75 75),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z4921,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2141,Z5990,Z2141,Z2141⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z6916 u61 61) u125 125),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z679,Z4320,(R Z7503 u85 85),Z679⟩,⟨(R u96 Z1602 96),Z5104,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2344 u125 125),Z6350,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3452,Z7039,Z3452,Z3452⟩⟩,⟨⟨Z941,Z4536,Z7614,Z941⟩,⟨Z1846,Z5242,Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z6630,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3677,Z7129,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4022,(R (R Z7296 u75 75) u89 89),(R Z299 u66 66)⟩,⟨Z1201,Z4771,Z7797,Z1201⟩,⟨Z2016,Z5537,Z2016,Z2016⟩,⟨Z2828,(R Z6819 u85 85),Z2828,Z2828⟩⟩,⟨⟨(R u3 Z517 3),Z4192,(R Z7399 u85 85),(R u3 Z517 3)⟩,⟨(R u96 Z1457 96),Z4946,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u122 Z2182 122),Z6081,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3203 122),(R (R Z6945 u61 61) u125 125),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z718,Z4366,Z7526,Z718⟩,⟨(R u32 Z1642 32),Z5140,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),(R Z6402 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3509,(R Z7060 u75 75),Z3509,Z3509⟩⟩,⟨⟨Z1005,Z4576,(R Z7647 u85 85),Z1005⟩,⟨Z1869,Z5280,Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z6721,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3762,Z7154,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3859,Z7196,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1044,Z4654,(R Z7688 u89 89),Z1044⟩,⟨Z1942,Z5362,Z1942,Z1942⟩,⟨(R u113 Z2708 113),(R Z6752 u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z4074,(R Z7323 u75 75),Z353⟩,⟨(R u96 Z1247 96),Z4814,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z5701,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2876,Z6851,Z2876,Z2876⟩⟩,⟨⟨Z622,Z4242,(R Z7439 u89 89),Z622⟩,⟨(R u32 Z1532 32),Z5062,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),(R Z6190 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3331,(R Z6973 u85 85),Z3331,Z3331⟩⟩,⟨⟨(R Z772 u75 75),Z4436,(R Z7571 u85 85),(R Z772 u75 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5185,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z6506 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3591,Z7091,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3881,(R Z7230 u85 85),(R (R Z190 u66 66) u67 67)⟩,⟨Z1138,Z4722,(R Z7708 u89 89),Z1138⟩,⟨Z1967,Z5430,Z1967,Z1967⟩,⟨Z2769,(R (R (R Z6778 u61 61) u75 75) u125 125),Z2769,Z2769⟩⟩,⟨⟨Z403,Z4124,(R (R Z7343 u75 75) u89 89),Z403⟩,⟨(R u122 Z1352 122),Z4908,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2083,Z5767,Z2083,Z2083⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6887,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z658,Z4282,(R (R Z7473 u61 61) u125 125),Z658⟩,⟨(R u32 Z1574 32),Z5082,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2306,(R (R (R Z6289 u61 61) u75 75) u125 125),Z2306,Z2306⟩,⟨Z3417,Z7002,Z3417,Z3417⟩⟩,⟨⟨Z894,Z4496,Z7597,Z894⟩,⟨(R (R Z1814 u67 67) u115 115),Z5218,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2464 48),Z6577,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3656,(R Z7112 u85 85),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3994,Z7265,(R (R Z272 u2 2) u5 5)⟩,⟨Z1180,Z4757,(R (R Z7753 u61 61) u125 125),Z1180⟩,⟨Z1997,Z5480,Z1997,Z1997⟩,⟨Z2795,(R (R Z6805 u61 61) u125 125),Z2795,Z2795⟩⟩,⟨⟨Z489,Z4162,(R (R (R Z7369 u61 61) u75 75) u125 125),Z489⟩,⟨(R u32 Z1426 32),Z4926,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 Z2165 122),Z6006,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R (R Z6920 u75 75) u85 85),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z694,Z4332,(R (R (R Z7511 u61 61) u85 85) u125 125),Z694⟩,⟨(R u96 Z1606 96),Z5109,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,(R Z6359 u89 89),Z2348,Z2348⟩,⟨Z3460,Z7044,Z3460,Z3460⟩⟩,⟨⟨Z967,Z4550,Z7623,Z967⟩,⟨Z1851,Z5259,Z1851,Z1851⟩,⟨(R u113 Z2507 113),(R (R Z6649 u61 61) u125 125),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3688,(R (R Z7136 u61 61) u125 125),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z310,Z4030,(R Z7301 u75 75),Z310⟩,⟨(R u32 Z1210 32),Z4777,Z7804,(R u32 Z1210 32)⟩,⟨Z2020,Z5597,Z2020,Z2020⟩,⟨(R Z2836 u115 115),(R (R (R Z6828 u61 61) u85 85) u125 125),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z531,Z4202,(R (R Z7410 u61 61) u125 125),Z531⟩,⟨Z1480,Z4961,Z1480,Z1480⟩,⟨(R Z2212 u59 59),Z6113,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3234 u59 59) u61 61),Z6950,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z723,Z4382,(R (R Z7538 u61 61) u125 125),Z723⟩,⟨(R u96 Z1646 96),Z5144,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z6410,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3515,(R (R (R Z7067 u61 61) u75 75) u125 125),Z3515,Z3515⟩⟩,⟨⟨Z1016,Z4588,(R Z7654 u85 85),Z1016⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5303,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2628,Z6726,Z2628,Z2628⟩,⟨Z3810,(R (R Z7166 u61 61) u125 125),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R (R Z7176 u75 75) u85 85),(R u65 Z29 65)⟩,⟨Z1023,Z4604,(R Z7662 u85 85),Z1023⟩,⟨Z1911,Z5318,Z1911,Z1911⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6736 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z334,Z4050,(R (R Z7309 u75 75) u89 89),Z334⟩,⟨(R u32 Z1219 32),Z4793,(R (R Z7822 u61 61) u125 125),(R u32 Z1219 32)⟩,⟨Z2025,Z5607,Z2025,Z2025⟩,⟨Z2853,(R Z6833 u89 89),Z2853,Z2853⟩⟩,⟨⟨Z590,Z4214,(R (R Z7423 u85 85) u89 89),Z590⟩,⟨(R (R Z1515 u89 89) u125 125),Z4980,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u123 Z2227 123),Z6129,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R Z3261 u125 125),(R (R Z6958 u61 61) u125 125),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z738,Z4398,Z7548,Z738⟩,⟨(R u96 Z1653 96),Z5152,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2399,(R (R Z6445 u61 61) u125 125),Z2399,Z2399⟩,⟨Z3525,Z7075,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3864,Z7206,(R u3 Z146 3)⟩,⟨Z1099,Z4678,(R Z7693 u89 89),Z1099⟩,⟨Z1950,Z5382,Z1950,Z1950⟩,⟨Z2748,Z6759,Z2748,Z2748⟩⟩,⟨⟨Z379,Z4086,(R Z7328 u75 75),Z379⟩,⟨Z1307,Z4851,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5718,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2891,Z6858,Z2891,Z2891⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4260,Z7449,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5067,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),(R Z6237 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3372,(R (R (R Z6981 u61 61) u85 85) u125 125),Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4452,(R Z7582 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1760 u66 66),Z5198,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2432 112),(R (R (R Z6532 u61 61) u89 89) u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3617,Z7098,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R (R (R Z7237 u61 61) u85 85) u125 125),(R u65 Z227 65)⟩,⟨(R Z1144 u85 85),Z4735,(R (R (R Z7717 u61 61) u89 89) u125 125),(R Z1144 u85 85)⟩,⟨Z1972,Z5442,Z1972,Z1972⟩,⟨Z2776,(R (R Z6792 u61 61) u125 125),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z450 65),Z4134,(R (R Z7348 u75 75) u89 89),(R u65 Z450 65)⟩,⟨Z1374,Z4914,Z1374,Z1374⟩,⟨(R Z2130 u121 121),Z5846,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u123 Z3035 123),(R (R Z6900 u61 61) u125 125),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z668,Z4296,(R Z7490 u89 89),Z668⟩,⟨(R u32 Z1579 32),Z5093,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2328,Z6309,Z2328,Z2328⟩,⟨Z3434,Z7017,Z3434,Z3434⟩⟩,⟨⟨Z922,Z4514,(R (R Z7604 u61 61) u125 125),Z922⟩,⟨Z1822,Z5226,Z1822,Z1822⟩,⟨(R u112 Z2472 112),(R (R Z6598 u61 61) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3665,(R Z7119 u89 89),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z288,Z4006,(R (R Z7277 u61 61) u125 125),Z288⟩,⟨Z1193,Z4762,Z7770,Z1193⟩,⟨Z2006,Z5493,Z2006,Z2006⟩,⟨(R (R Z2810 u51 51) u53 53),Z6810,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z501,Z4172,(R Z7378 u75 75),Z501⟩,⟨(R u96 Z1444 96),Z4932,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2170 122),Z6041,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z6927 u75 75),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z704,Z4344,(R Z7516 u89 89),Z704⟩,⟨(R u32 Z1630 32),Z5118,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2359 48),Z6370,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,(R (R Z7052 u61 61) u125 125),Z3467,Z3467⟩⟩,⟨⟨Z989,Z4562,(R (R Z7636 u85 85) u89 89),Z989⟩,⟨Z1857,Z5264,Z1857,Z1857⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R Z6686 u61 61) u125 125),(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3735,Z7145,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3828,(R Z7181 u75 75),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1031,Z4618,(R Z7669 u85 85),Z1031⟩,⟨Z1923,Z5326,Z1923,Z1923⟩,⟨Z2672,Z6742,Z2672,Z2672⟩⟩,⟨⟨Z341,Z4058,(R Z7313 u75 75),Z341⟩,⟨(R u96 Z1235 96),Z4802,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2029,Z5627,Z2029,Z2029⟩,⟨Z2865,Z6842,Z2865,Z2865⟩⟩,⟨⟨(R Z612 u75 75),Z4222,(R Z7429 u85 85),(R Z612 u75 75)⟩,⟨Z1519,Z5008,Z1519,Z1519⟩,⟨Z2242,Z6138,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6963,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z747,Z4410,Z7557,Z747⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),(R Z6478 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3534,(R Z7083 u85 85),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z161,Z3874,(R Z7215 u85 85),Z161⟩,⟨Z1107,Z4698,(R Z7699 u89 89),Z1107⟩,⟨Z1955,Z5392,Z1955,Z1955⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z6767 u75 75) u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z385,Z4098,(R (R Z7334 u75 75) u85 85),Z385⟩,⟨Z1324,Z4871,Z1324,Z1324⟩,⟨(R u112 Z2067 112),Z5727,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z2984 122),Z6865,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z648,Z4268,(R (R Z7460 u61 61) u125 125),Z648⟩,⟨(R u96 Z1557 96),Z5071,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),(R Z6254 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3380,(R Z6985 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4470,Z7588,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z5211,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z6541,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3632,Z7103,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z247,Z3980,(R (R (R Z7247 u61 61) u89 89) u125 125),Z247⟩,⟨Z1148,Z4740,(R (R Z7740 u61 61) u125 125),Z1148⟩,⟨Z1976,Z5455,Z1976,Z1976⟩,⟨Z2781,Z6796,Z2781,Z2781⟩⟩,⟨⟨Z472,Z4146,(R Z7354 u75 75),Z472⟩,⟨(R (R Z1407 u75 75) u89 89),Z4918,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2135 u121 121),Z5958,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R u123 (R (R Z3049 u115 115) u121 121) 123),Z6908,(R u123 (R (R Z3049 u115 115) u121 121) 123),(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩⟩,⟨⟨Z676,Z4310,Z7497,Z676⟩,⟨(R u96 Z1599 96),Z5098,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2336,(R (R Z6345 u61 61) u125 125),Z2336,Z2336⟩,⟨Z3446,(R (R Z7030 u61 61) u125 125),Z3446,Z3446⟩⟩,⟨⟨(R Z933 u66 66),Z4526,(R (R Z7611 u61 61) u125 125),(R Z933 u66 66)⟩,⟨Z1843,Z5237,Z1843,Z1843⟩,⟨(R u112 Z2477 112),Z6603,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3672,(R Z7123 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4014,(R (R Z7289 u61 61) u125 125),(R Z295 u66 66)⟩,⟨(R Z1197 u85 85),Z4768,Z7782,(R Z1197 u85 85)⟩,⟨Z2013,Z5520,Z2013,Z2013⟩,⟨Z2822,Z6814,Z2822,Z2822⟩⟩,⟨⟨(R Z509 u66 66),Z4182,(R (R (R Z7387 u61 61) u75 75) u125 125),(R Z509 u66 66)⟩,⟨(R u96 Z1451 96),Z4943,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 Z2178 122),Z6063,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3184 u58 58),Z6938,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z715,Z4354,Z7522,Z715⟩,⟨(R u32 Z1637 32),Z5133,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),Z6386,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3493,(R (R Z7056 u75 75) u85 85),Z3493,Z3493⟩⟩,⟨⟨Z993,Z4570,(R (R (R (R Z7642 u61 61) u85 85) u89 89) u125 125),Z993⟩,⟨Z1866,Z5269,Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z6716,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3759,(R (R Z7151 u61 61) u125 125),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3832,(R (R (R Z7187 u61 61) u75 75) u125 125),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1039,Z4638,(R Z7678 u85 85),Z1039⟩,⟨Z1930,Z5339,Z1930,Z1930⟩,⟨(R Z2676 u115 115),(R Z6748 u75 75),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z4066,(R (R Z7320 u75 75) u85 85),(R Z349 u67 67)⟩,⟨(R u96 Z1242 96),Z4808,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z5662,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2870,Z6848,Z2870,Z2870⟩⟩,⟨⟨Z617,Z4234,(R Z7436 u89 89),Z617⟩,⟨(R u32 Z1523 32),Z5058,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),Z6154,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6970 u61 61) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z765,Z4430,(R Z7568 u85 85),Z765⟩,⟨Z1723,Z5178,Z1723,Z1723⟩,⟨(R u48 Z2408 48),(R Z6494 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3564,Z7088,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z187,Z3878,Z7223,Z187⟩,⟨Z1133,Z4710,(R Z7705 u89 89),Z1133⟩,⟨Z1959,Z5420,Z1959,Z1959⟩,⟨Z2763,(R Z6772 u75 75),Z2763,Z2763⟩⟩,⟨⟨Z392,Z4114,(R (R Z7338 u75 75) u85 85),Z392⟩,⟨(R u122 Z1348 122),Z4905,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2074 112),Z5745,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2991 122),(R (R Z6873 u61 61) u125 125),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z653,Z4276,(R (R Z7467 u61 61) u125 125),Z653⟩,⟨(R u96 Z1561 96),Z5077,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2292,(R Z6266 u75 75),Z2292,Z2292⟩,⟨Z3395,Z6994,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4482,Z7592,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u3 Z1783 3),Z5215,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2460 48),Z6569,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3641,(R Z7109 u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z267,Z3988,(R (R Z7256 u61 61) u125 125),Z267⟩,⟨Z1164,Z4753,Z7748,Z1164⟩,⟨Z1992,Z5459,Z1992,Z1992⟩,⟨Z2785,Z6800,Z2785,Z2785⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4154,(R (R (R Z7361 u61 61) u75 75) u125 125),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z4922,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2145,Z5994,Z2145,Z2145⟩,⟨(R Z3077 u59 59),(R Z6917 u75 75),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z680,Z4322,(R Z7505 u85 85),Z680⟩,⟨(R u96 Z1603 96),Z5105,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2345 u125 125),(R Z6353 u85 85),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3454,Z7040,Z3454,Z3454⟩⟩,⟨⟨(R u3 Z942 3),Z4538,(R (R Z7617 u61 61) u125 125),(R u3 Z942 3)⟩,⟨Z1847,Z5247,Z1847,Z1847⟩,⟨(R u112 Z2483 112),Z6633,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3680,Z7130,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z300,Z4024,(R Z7297 u75 75),Z300⟩,⟨(R u32 Z1203 32),Z4773,Z7798,(R u32 Z1203 32)⟩,⟨Z2017,Z5543,Z2017,Z2017⟩,⟨Z2833,(R Z6820 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z518,Z4194,(R Z7400 u89 89),Z518⟩,⟨(R u96 Z1458 96),Z4951,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2184,Z6085,Z2184,Z2184⟩,⟨(R Z3208 u125 125),Z6946,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z719,Z4370,(R (R Z7530 u61 61) u125 125),Z719⟩,⟨(R u96 Z1643 96),Z5141,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),(R Z6404 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3510,(R Z7061 u75 75),Z3510,Z3510⟩⟩,⟨⟨Z1010,Z4578,(R Z7648 u85 85),Z1010⟩,⟨Z1870,Z5287,Z1870,Z1870⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6722,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3763,(R (R Z7157 u61 61) u125 125),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3860,Z7197,(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4656,(R Z7689 u89 89),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1943,Z5364,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6754,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z374,Z4078,(R Z7324 u75 75),Z374⟩,⟨Z1250,Z4816,Z1250,Z1250⟩,⟨(R u48 Z2045 48),Z5709,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2878,Z6852,Z2878,Z2878⟩⟩,⟨⟨Z628,Z4246,(R Z7440 u89 89),Z628⟩,⟨(R u32 Z1533 32),Z5063,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),Z6198,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,(R Z6974 u85 85),Z3333,Z3333⟩⟩,⟨⟨(R Z773 u75 75),Z4438,(R (R (R Z7577 u61 61) u85 85) u125 125),(R Z773 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5186,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z6510 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3613,(R (R Z7094 u61 61) u125 125),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3882,(R Z7231 u85 85),(R (R Z191 u66 66) u67 67)⟩,⟨Z1140,Z4726,(R (R (R Z7711 u61 61) u89 89) u125 125),Z1140⟩,⟨Z1968,Z5432,Z1968,Z1968⟩,⟨Z2770,Z6784,Z2770,Z2770⟩⟩,⟨⟨Z404,Z4126,(R (R Z7344 u75 75) u89 89),Z404⟩,⟨(R u122 Z1353 122),Z4910,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2084,Z5797,Z2084,Z2084⟩,⟨(R u122 (R Z2996 u121 121) 122),Z6888,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z660,Z4286,(R (R Z7478 u61 61) u125 125),Z660⟩,⟨(R u32 Z1575 32),Z5083,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2313,(R (R (R Z6290 u61 61) u75 75) u125 125),Z2313,Z2313⟩,⟨Z3418,Z7004,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4498,Z7598,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5222,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),Z6578,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3658,(R Z7113 u85 85),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z275,Z3996,Z7266,Z275⟩,⟨Z1181,Z4758,Z7755,Z1181⟩,⟨Z1999,Z5481,Z1999,Z1999⟩,⟨Z2796,(R Z6806 u85 85),Z2796,Z2796⟩⟩,⟨⟨Z491,Z4164,(R Z7370 u75 75),Z491⟩,⟨(R u32 Z1430 32),Z4927,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2166,Z6014,Z2166,Z2166⟩,⟨(R u123 (R u122 Z3082 122) 123),(R (R Z6921 u75 75) u89 89),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z695,Z4334,(R Z7512 u89 89),Z695⟩,⟨(R u96 Z1607 96),Z5110,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z6361,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3462,Z7045,Z3462,Z3462⟩⟩,⟨⟨(R Z984 u115 115),Z4554,(R (R Z7626 u61 61) u125 125),(R Z984 u115 115)⟩,⟨Z1852,Z5260,Z1852,Z1852⟩,⟨(R u113 Z2509 113),(R (R Z6650 u61 61) u125 125),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3708,Z7138,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z320,Z4032,(R Z7302 u75 75),Z320⟩,⟨(R u32 Z1212 32),Z4778,(R (R Z7807 u61 61) u125 125),(R u32 Z1212 32)⟩,⟨Z2021,Z5599,Z2021,Z2021⟩,⟨(R Z2838 u115 115),(R Z6829 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z535 u9 9),Z4204,(R Z7412 u89 89),(R Z535 u9 9)⟩,⟨Z1483,Z4968,Z1483,Z1483⟩,⟨Z2217,Z6114,Z2217,Z2217⟩,⟨(R Z3236 u59 59),Z6951,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z724,Z4384,Z7541,Z724⟩,⟨(R u96 Z1648 96),Z5145,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),Z6413,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3517,(R Z7070 u85 85),Z3517,Z3517⟩⟩,⟨⟨Z1017,Z4590,(R Z7655 u85 85),Z1017⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5304,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2645,Z6731,Z2645,Z2645⟩,⟨Z3813,(R (R Z7169 u61 61) u125 125),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3824,(R (R Z7177 u75 75) u89 89),(R u65 Z30 65)⟩,⟨Z1024,Z4606,(R (R (R Z7666 u61 61) u85 85) u125 125),Z1024⟩,⟨Z1919,Z5319,Z1919,Z1919⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6737 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z335,Z4052,(R Z7310 u75 75),Z335⟩,⟨(R u32 Z1221 32),Z4794,Z7823,(R u32 Z1221 32)⟩,⟨Z2026,Z5617,Z2026,Z2026⟩,⟨Z2861,(R Z6834 u89 89),Z2861,Z2861⟩⟩,⟨⟨Z591,Z4216,(R Z7426 u85 85),Z591⟩,⟨(R (R Z1516 u85 85) u125 125),Z4996,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u123 Z2229 123),Z6130,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6959 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z739,Z4402,(R (R Z7551 u61 61) u125 125),Z739⟩,⟨(R u96 Z1655 96),Z5157,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,(R (R Z6446 u61 61) u125 125),Z2401,Z2401⟩,⟨Z3528,Z7078,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z158,Z3866,Z7209,Z158⟩,⟨Z1101,Z4686,(R (R (R Z7696 u61 61) u89 89) u125 125),Z1101⟩,⟨Z1951,Z5383,Z1951,Z1951⟩,⟨Z2749,Z6760,Z2749,Z2749⟩⟩,⟨⟨Z380,Z4090,(R (R (R Z7331 u61 61) u75 75) u125 125),Z380⟩,⟨Z1312,Z4854,Z1312,Z1312⟩,⟨(R u112 Z2061 112),Z5720,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2892,Z6859,Z2892,Z2892⟩⟩,⟨⟨Z645,Z4262,(R (R Z7452 u61 61) u125 125),Z645⟩,⟨(R u96 Z1548 96),Z5068,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),(R Z6241 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3373,(R Z6982 u89 89),Z3373,Z3373⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4454,(R Z7583 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1761 u66 66),Z5200,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2433 112),Z6533,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3618,Z7099,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3974,(R Z7239 u89 89),(R u65 Z231 65)⟩,⟨(R Z1145 u85 85),Z4736,(R (R (R Z7726 u61 61) u89 89) u125 125),(R Z1145 u85 85)⟩,⟨Z1973,Z5443,Z1973,Z1973⟩,⟨Z2778,Z6793,Z2778,Z2778⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4138,(R (R Z7349 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R Z1382 u59 59),Z4915,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2131,Z5879,Z2131,Z2131⟩,⟨(R u123 Z3044 123),(R Z6901 u75 75),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z669,Z4298,Z7491,Z669⟩,⟨(R u32 Z1580 32),Z5094,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,⟨Z3436,Z7018,Z3436,Z3436⟩⟩,⟨⟨(R Z930 u66 66),Z4516,Z7605,(R Z930 u66 66)⟩,⟨Z1828,Z5228,Z1828,Z1828⟩,⟨(R u112 Z2473 112),(R (R Z6600 u61 61) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3666,(R Z7120 u89 89),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z289,Z4008,Z7279,Z289⟩,⟨Z1194,Z4763,(R (R Z7775 u61 61) u125 125),Z1194⟩,⟨Z2007,Z5498,Z2007,Z2007⟩,⟨Z2815,Z6811,Z2815,Z2815⟩⟩,⟨⟨Z504,Z4174,(R Z7379 u75 75),Z504⟩,⟨(R u96 Z1445 96),Z4933,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2171,Z6045,Z2171,Z2171⟩,⟨(R (R Z3180 u58 58) u61 61),(R (R (R Z6931 u61 61) u75 75) u125 125),(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z705,Z4346,(R Z7517 u89 89),Z705⟩,⟨(R u32 Z1632 32),Z5119,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),Z6373,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3488,(R Z7053 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z990,Z4564,(R (R Z7637 u85 85) u89 89),Z990⟩,⟨Z1860,Z5265,Z1860,Z1860⟩,⟨(R u113 Z2549 113),(R (R Z6697 u61 61) u125 125),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3739,Z7146,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3829,(R Z7182 u75 75),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1036,Z4626,(R (R (R Z7672 u61 61) u85 85) u125 125),Z1036⟩,⟨Z1924,Z5328,Z1924,Z1924⟩,⟨Z2673,Z6743,Z2673,Z2673⟩⟩,⟨⟨Z346,Z4060,(R Z7314 u75 75),Z346⟩,⟨(R u96 Z1236 96),Z4804,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,Z5631,Z2030,Z2030⟩,⟨Z2866,Z6843,Z2866,Z2866⟩⟩,⟨⟨(R Z613 u75 75),Z4226,(R Z7430 u85 85),(R Z613 u75 75)⟩,⟨(R u32 Z1520 32),Z5014,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),Z6142,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6964,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z748,Z4414,(R (R Z7560 u61 61) u125 125),Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5167,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),(R (R (R Z6489 u61 61) u85 85) u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3540,(R Z7084 u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z184,Z3875,(R Z7216 u89 89),Z184⟩,⟨Z1114,Z4702,(R Z7700 u89 89),Z1114⟩,⟨Z1956,Z5396,Z1956,Z1956⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6768 u75 75) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z4102,(R (R Z7335 u75 75) u85 85),Z386⟩,⟨(R Z1329 u58 58),Z4875,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u112 Z2070 112),Z5733,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z2985 122),(R (R Z6868 u61 61) u125 125),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z650,Z4270,Z7461,Z650⟩,⟨(R u96 Z1558 96),Z5072,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),(R Z6257 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3392,(R Z6987 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4474,Z7589,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z5212,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z6546,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3633,(R (R Z7106 u61 61) u125 125),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z261,Z3982,Z7249,Z261⟩,⟨Z1159,Z4749,Z7741,Z1159⟩,⟨Z1977,Z5456,Z1977,Z1977⟩,⟨Z2782,Z6797,Z2782,Z2782⟩⟩,⟨⟨Z475,Z4148,(R Z7355 u75 75),Z475⟩,⟨Z1413,Z4919,Z1413,Z1413⟩,⟨Z2136,(R Z5966 u75 75),Z2136,Z2136⟩,⟨(R u123 (R (R Z3051 u115 115) u121 121) 123),Z6909,(R u123 (R (R Z3051 u115 115) u121 121) 123),(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩⟩,⟨⟨Z677,Z4314,(R (R Z7500 u61 61) u125 125),Z677⟩,⟨(R u96 Z1600 96),Z5100,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2339,(R (R Z6346 u61 61) u125 125),Z2339,Z2339⟩,⟨Z3447,(R Z7037 u75 75),Z3447,Z3447⟩⟩,⟨⟨(R Z934 u66 66),Z4530,Z7612,(R Z934 u66 66)⟩,⟨Z1844,Z5239,Z1844,Z1844⟩,⟨(R u112 Z2478 112),Z6606,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3674,(R Z7124 u89 89),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4016,(R Z7293 u75 75),(R Z296 u66 66)⟩,⟨(R Z1198 u85 85),Z4769,Z7783,(R Z1198 u85 85)⟩,⟨Z2014,Z5524,Z2014,Z2014⟩,⟨Z2823,(R (R Z6817 u61 61) u125 125),Z2823,Z2823⟩⟩,⟨⟨(R Z510 u66 66),Z4186,(R (R (R Z7391 u61 61) u75 75) u125 125),(R Z510 u66 66)⟩,⟨(R u96 Z1452 96),Z4944,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u122 Z2179 122),Z6065,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z3201 122),Z6939,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z716,Z4358,Z7523,Z716⟩,⟨(R u32 Z1638 32),Z5138,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),(R (R Z6397 u61 61) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3495,(R (R Z7057 u75 75) u89 89),Z3495,Z3495⟩⟩,⟨⟨Z999,Z4572,(R Z7644 u85 85),Z999⟩,⟨Z1867,Z5272,Z1867,Z1867⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6717,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3760,Z7152,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3854,(R Z7190 u85 85),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1040,Z4642,(R (R (R Z7681 u61 61) u85 85) u125 125),Z1040⟩,⟨Z1931,Z5346,Z1931,Z1931⟩,⟨(R Z2677 u115 115),Z6750,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R Z351 u67 67),Z4068,(R (R Z7321 u75 75) u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1244 96),Z4811,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z5679,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2872,Z6849,Z2872,Z2872⟩⟩,⟨⟨Z618,Z4236,(R Z7437 u89 89),Z618⟩,⟨(R u32 Z1530 32),Z5059,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),(R (R Z6166 u61 61) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3322,(R (R Z6971 u85 85) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z766,Z4432,(R Z7569 u85 85),Z766⟩,⟨(R (R Z1733 u33 33) u50 50),Z5183,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R Z6498 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3566,Z7089,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3879,(R (R Z7227 u85 85) u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨Z1134,Z4714,(R Z7706 u89 89),Z1134⟩,⟨Z1960,Z5422,Z1960,Z1960⟩,⟨Z2764,(R Z6773 u75 75),Z2764,Z2764⟩⟩,⟨⟨Z398,Z4118,(R (R Z7339 u75 75) u85 85),Z398⟩,⟨(R u122 Z1349 122),Z4906,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u112 Z2076 112),Z5746,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z6874,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z656,Z4278,Z7468,Z656⟩,⟨Z1572,Z5079,Z1572,Z1572⟩,⟨Z2295,(R Z6273 u75 75),Z2295,Z2295⟩,⟨Z3397,Z6996,Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4490,Z7593,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1796,Z5216,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z6570,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3653,(R Z7110 u85 85),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3990,Z7259,(R (R Z268 u2 2) u5 5)⟩,⟨Z1167,Z4754,Z7749,Z1167⟩,⟨Z1993,Z5473,Z1993,Z1993⟩,⟨Z2786,Z6801,Z2786,Z2786⟩⟩,⟨⟨Z486,Z4158,(R Z7362 u75 75),Z486⟩,⟨(R u32 Z1424 32),Z4923,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2159 u58 58),Z5998,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3078 u58 58),(R Z6918 u75 75),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z692,Z4326,(R Z7506 u85 85),Z692⟩,⟨(R u96 Z1604 96),Z5106,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2346 u125 125),(R Z6354 u85 85),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3455,(R Z7041 u85 85),Z3455,Z3455⟩⟩,⟨⟨(R u3 Z944 3),Z4542,Z7619,(R u3 Z944 3)⟩,⟨Z1848,Z5253,Z1848,Z1848⟩,⟨(R u112 Z2485 112),Z6634,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3683,Z7132,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z308,Z4026,(R Z7299 u75 75),Z308⟩,⟨(R u32 Z1206 32),Z4774,Z7799,(R u32 Z1206 32)⟩,⟨Z2018,Z5558,Z2018,Z2018⟩,⟨(R Z2834 u115 115),(R Z6823 u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z519,Z4196,Z7402,Z519⟩,⟨Z1466,Z4959,Z1466,Z1466⟩,⟨Z2189,(R (R Z6098 u61 61) u125 125),Z2189,Z2189⟩,⟨Z3211,(R Z6948 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z720,Z4374,Z7533,Z720⟩,⟨(R u96 Z1644 96),Z5142,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),(R Z6405 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3512,(R Z7063 u75 75),Z3512,Z3512⟩⟩,⟨⟨Z1014,Z4582,(R (R (R Z7651 u61 61) u85 85) u125 125),Z1014⟩,⟨Z1871,Z5293,Z1871,Z1871⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6724,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3764,Z7159,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3861,(R (R Z7201 u61 61) u125 125),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4662,(R Z7690 u89 89),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1945,Z5365,Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z6755,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z375,Z4080,(R Z7325 u75 75),Z375⟩,⟨Z1255,Z4817,Z1255,Z1255⟩,⟨(R u48 Z2047 48),Z5711,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2885,(R (R Z6855 u61 61) u125 125),Z2885,Z2885⟩⟩,⟨⟨Z634,Z4254,(R (R (R Z7443 u61 61) u89 89) u125 125),Z634⟩,⟨(R u32 Z1534 32),Z5064,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),Z6201,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,(R Z6975 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z774,Z4442,(R Z7579 u89 89),Z774⟩,⟨Z1749,Z5193,Z1749,Z1749⟩,⟨(R u112 Z2429 112),(R Z6518 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3614,(R Z7095 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3883,(R Z7232 u85 85),(R Z192 u67 67)⟩,⟨Z1141,Z4730,(R Z7712 u89 89),Z1141⟩,⟨Z1969,Z5434,Z1969,Z1969⟩,⟨Z2773,Z6785,Z2773,Z2773⟩⟩,⟨⟨Z405,Z4128,(R (R Z7345 u75 75) u89 89),Z405⟩,⟨(R Z1354 u89 89),Z4911,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u57 Z2089 57),Z5801,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z6889 u85 85),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z665,Z4288,(R (R Z7482 u61 61) u125 125),Z665⟩,⟨(R u32 Z1576 32),Z5089,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2318 u61 61),(R (R (R Z6292 u61 61) u75 75) u125 125),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3424,(R (R Z7008 u61 61) u125 125),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4502,Z7599,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5223,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2467 48),Z6582,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3660,(R Z7114 u85 85),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z281,Z3998,Z7267,Z281⟩,⟨Z1184,Z4759,(R (R Z7758 u61 61) u125 125),Z1184⟩,⟨Z2001,Z5482,Z2001,Z2001⟩,⟨Z2797,(R Z6807 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z492,Z4166,(R Z7373 u75 75),Z492⟩,⟨(R u32 Z1431 32),Z4928,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2167,(R (R Z6026 u61 61) u125 125),Z2167,Z2167⟩,⟨(R u123 Z3086 123),(R Z6922 u75 75),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z697,Z4336,(R Z7513 u89 89),Z697⟩,⟨(R u96 Z1608 96),Z5111,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z6365,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3463,Z7046,Z3463,Z3463⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4556,(R (R Z7629 u61 61) u125 125),(R (R Z985 u67 67) u115 115)⟩,⟨Z1853,Z5261,Z1853,Z1853⟩,⟨(R u113 Z2510 113),(R (R Z6652 u61 61) u125 125),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3710,Z7139,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z328,Z4034,(R (R (R Z7306 u61 61) u75 75) u125 125),Z328⟩,⟨(R u32 Z1215 32),Z4779,(R (R Z7811 u61 61) u125 125),(R u32 Z1215 32)⟩,⟨Z2022,Z5600,Z2022,Z2022⟩,⟨(R Z2839 u115 115),(R Z6830 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z565,Z4206,Z7414,Z565⟩,⟨(R Z1490 u61 61),Z4969,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u123 Z2218 123),Z6118,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 Z3254 123),Z6952,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z735,Z4386,(R (R Z7545 u61 61) u125 125),Z735⟩,⟨(R u96 Z1649 96),Z5146,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z6414,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3519,(R Z7071 u89 89),Z3519,Z3519⟩⟩,⟨⟨Z1018,Z4594,(R Z7656 u85 85),Z1018⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5305,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2646,(R Z6732 u75 75),Z2646,Z2646⟩,⟨Z3816,(R Z7173 u75 75),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R Z7178 u75 75),(R u65 Z31 65)⟩,⟨Z1025,Z4610,(R Z7667 u85 85),Z1025⟩,⟨Z1920,Z5321,Z1920,Z1920⟩,⟨Z2670,Z6739,Z2670,Z2670⟩⟩,⟨⟨Z336,Z4054,(R Z7311 u75 75),Z336⟩,⟨(R u96 Z1229 96),Z4799,(R (R Z7826 u61 61) u125 125),(R u96 Z1229 96)⟩,⟨Z2027,Z5620,Z2027,Z2027⟩,⟨Z2862,(R (R (R Z6838 u61 61) u89 89) u125 125),Z2862,Z2862⟩⟩,⟨⟨Z605,Z4218,(R Z7427 u85 85),Z605⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5004,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u123 Z2232 123),Z6133,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6960 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z740,Z4404,Z7553,Z740⟩,⟨(R u96 Z1658 96),Z5158,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R Z6458 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3531,(R (R Z7081 u61 61) u125 125),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z159,Z3868,Z7211,Z159⟩,⟨Z1102,Z4690,(R Z7697 u89 89),Z1102⟩,⟨Z1953,Z5385,Z1953,Z1953⟩,⟨Z2750,(R Z6765 u75 75),Z2750,Z2750⟩⟩,⟨⟨Z382,Z4094,(R (R (R Z7332 u75 75) u85 85) u89 89),Z382⟩,⟨Z1313,Z4860,Z1313,Z1313⟩,⟨(R u112 Z2064 112),Z5724,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 (R u49 Z2913 49) 57),Z6863,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z646,Z4264,Z7454,Z646⟩,⟨(R u96 Z1549 96),Z5069,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),(R Z6242 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3375,(R Z6983 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4462,(R Z7584 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1762 u66 66),Z5202,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2434 112),Z6534,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3619,Z7100,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3976,(R Z7240 u89 89),(R u65 Z233 65)⟩,⟨(R Z1146 u85 85),Z4737,(R (R (R Z7729 u61 61) u89 89) u125 125),(R Z1146 u85 85)⟩,⟨Z1974,Z5446,Z1974,Z1974⟩,⟨Z2779,(R Z6794 u85 85),Z2779,Z2779⟩⟩,⟨⟨Z459,Z4140,(R (R (R (R Z7352 u61 61) u75 75) u89 89) u125 125),Z459⟩,⟨(R u123 Z1395 123),Z4916,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2133 u121 121),Z5883,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R u123 (R (R Z3046 u115 115) u121 121) 123),(R Z6905 u85 85),(R u123 (R (R Z3046 u115 115) u121 121) 123),(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩⟩,⟨⟨Z670,Z4302,Z7492,Z670⟩,⟨(R u32 Z1581 32),Z5096,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2332,Z6317,Z2332,Z2332⟩,⟨Z3437,(R (R Z7021 u61 61) u125 125),Z3437,Z3437⟩⟩,⟨⟨Z931,Z4518,Z7607,Z931⟩,⟨Z1830,Z5230,Z1830,Z1830⟩,⟨(R u112 Z2474 112),Z6601,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3668,(R Z7121 u89 89),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z293,Z4010,(R (R Z7282 u61 61) u125 125),Z293⟩,⟨(R Z1195 u85 85),Z4764,Z7777,(R Z1195 u85 85)⟩,⟨Z2009,Z5502,Z2009,Z2009⟩,⟨Z2816,Z6812,Z2816,Z2816⟩⟩,⟨⟨(R Z506 u66 66),Z4176,(R (R (R Z7382 u61 61) u75 75) u125 125),(R Z506 u66 66)⟩,⟨(R u96 Z1446 96),Z4935,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u122 Z2172 122),Z6061,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R (R Z3181 u58 58) u61 61),Z6932,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z706,Z4350,(R Z7518 u89 89),Z706⟩,⟨(R u32 Z1633 32),Z5122,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),Z6381,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3489,(R Z7054 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z991,Z4566,(R (R Z7638 u85 85) u89 89),Z991⟩,⟨Z1863,Z5266,Z1863,Z1863⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R Z6698 u61 61) u125 125),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3756,Z7147,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3830,(R Z7183 u75 75),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1037,Z4630,(R Z7674 u85 85),Z1037⟩,⟨Z1925,Z5332,Z1925,Z1925⟩,⟨Z2674,Z6744,Z2674,Z2674⟩⟩,⟨⟨(R Z347 u67 67),Z4062,(R Z7315 u75 75),(R Z347 u67 67)⟩,⟨(R u96 Z1238 96),Z4805,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z5646,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2867,Z6844,Z2867,Z2867⟩⟩,⟨⟨(R Z614 u75 75),Z4228,(R (R (R Z7433 u61 61) u85 85) u125 125),(R Z614 u75 75)⟩,⟨(R u32 Z1521 32),Z5055,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2247 48),Z6146,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6966,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z749,Z4418,(R (R Z7563 u61 61) u125 125),Z749⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5171,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),(R (R (R Z6490 u61 61) u85 85) u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3543,Z7086,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z185,Z3876,Z7220,Z185⟩,⟨Z1119,Z4706,(R Z7701 u89 89),Z1119⟩,⟨Z1957,Z5398,Z1957,Z1957⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6769 u75 75),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z389,Z4106,(R (R Z7336 u75 75) u85 85),Z389⟩,⟨(R Z1330 u58 58),Z4878,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2071 112),Z5743,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2988 122),Z6869,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z651,Z4272,Z7462,Z651⟩,⟨(R u96 Z1559 96),Z5073,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),(R Z6258 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3393,(R (R (R Z6991 u61 61) u89 89) u125 125),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4476,Z7590,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u3 Z1772 3),Z5213,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2456 48),(R (R Z6565 u61 61) u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3635,(R (R Z7107 u85 85) u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z262,Z3984,Z7252,Z262⟩,⟨Z1160,Z4751,Z7743,Z1160⟩,⟨Z1989,Z5457,Z1989,Z1989⟩,⟨Z2783,Z6798,Z2783,Z2783⟩⟩,⟨⟨Z478,Z4150,(R Z7356 u75 75),Z478⟩,⟨(R u32 Z1414 32),Z4920,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2138,(R Z5982 u85 85),Z2138,Z2138⟩,⟨Z3052,Z6912,Z3052,Z3052⟩⟩,⟨⟨Z678,Z4318,(R (R Z7501 u85 85) u89 89),Z678⟩,⟨(R u96 Z1601 96),Z5101,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2342 u125 125),(R (R Z6347 u61 61) u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3451,Z7038,Z3451,Z3451⟩⟩,⟨⟨Z936,Z4534,Z7613,Z936⟩,⟨Z1845,Z5241,Z1845,Z1845⟩,⟨(R u112 Z2480 112),(R (R Z6625 u61 61) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3675,(R (R (R Z7127 u61 61) u89 89) u125 125),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4018,(R (R Z7295 u75 75) u85 85),(R Z298 u66 66)⟩,⟨(R Z1200 u85 85),Z4770,(R (R Z7790 u61 61) u125 125),(R Z1200 u85 85)⟩,⟨Z2015,Z5531,Z2015,Z2015⟩,⟨Z2827,(R (R Z6818 u85 85) u89 89),Z2827,Z2827⟩⟩,⟨⟨(R Z511 u66 66),Z4190,(R (R (R Z7394 u61 61) u75 75) u125 125),(R Z511 u66 66)⟩,⟨(R u96 Z1456 96),Z4945,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2181 122),Z6066,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3202 122),Z6941,(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z717,Z4362,Z7525,Z717⟩,⟨(R u32 Z1639 32),Z5139,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),(R (R Z6398 u61 61) u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3496,(R Z7059 u75 75),Z3496,Z3496⟩⟩,⟨⟨Z1004,Z4574,(R Z7645 u85 85),Z1004⟩,⟨Z1868,Z5277,Z1868,Z1868⟩,⟨(R u113 Z2554 113),Z6718,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3761,Z7153,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3858,Z7194,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1041,Z4646,(R (R (R Z7684 u61 61) u85 85) u125 125),Z1041⟩,⟨Z1934,Z5351,Z1934,Z1934⟩,⟨(R Z2678 u115 115),Z6751,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z4070,(R Z7322 u75 75),(R Z352 u67 67)⟩,⟨(R u96 Z1245 96),Z4812,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z5686,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2873,Z6850,Z2873,Z2873⟩⟩,⟨⟨Z621,Z4238,(R Z7438 u89 89),Z621⟩,⟨(R u32 Z1531 32),Z5060,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),(R Z6170 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3328,(R Z6972 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R Z771 u75 75),Z4434,(R Z7570 u85 85),(R Z771 u75 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5184,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6501 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3575,Z7090,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3880,(R Z7228 u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨Z1137,Z4718,(R Z7707 u89 89),Z1137⟩,⟨Z1966,Z5423,Z1966,Z1966⟩,⟨Z2768,(R Z6774 u75 75),Z2768,Z2768⟩⟩,⟨⟨Z401,Z4122,(R (R (R (R Z7342 u61 61) u75 75) u85 85) u125 125),Z401⟩,⟨(R u122 Z1351 122),Z4907,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2079,Z5764,Z2079,Z2079⟩,⟨(R u122 (R Z2994 u121 121) 122),(R (R Z6877 u61 61) u125 125),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z657,Z4280,Z7470,Z657⟩,⟨(R u32 Z1573 32),Z5080,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2304,(R Z6278 u75 75),Z2304,Z2304⟩,⟨Z3399,(R (R Z7000 u61 61) u125 125),Z3399,Z3399⟩⟩,⟨⟨Z883,Z4494,(R (R Z7596 u61 61) u125 125),Z883⟩,⟨(R Z1812 u115 115),Z5217,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2462 48),Z6573,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3654,(R Z7111 u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3992,(R (R Z7264 u61 61) u125 125),(R (R Z270 u2 2) u5 5)⟩,⟨Z1173,Z4755,Z7750,Z1173⟩,⟨Z1996,Z5477,Z1996,Z1996⟩,⟨Z2787,Z6802,Z2787,Z2787⟩⟩,⟨⟨Z488,Z4160,(R Z7364 u75 75),Z488⟩,⟨(R u32 Z1425 32),Z4924,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2162 u58 58),Z6002,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 (R u122 Z3080 122) 123),(R Z6919 u75 75),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z693,Z4330,(R Z7508 u85 85),Z693⟩,⟨(R u96 Z1605 96),Z5107,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2347 u125 125),(R Z6357 u89 89),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,(R Z7042 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u3 Z953 3),Z4546,(R (R Z7622 u61 61) u125 125),(R u3 Z953 3)⟩,⟨Z1850,Z5258,Z1850,Z1850⟩,⟨(R u112 Z2487 112),Z6638,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3684,Z7133,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z309,Z4028,(R Z7300 u75 75),Z309⟩,⟨(R u32 Z1209 32),Z4775,(R (R Z7802 u61 61) u125 125),(R u32 Z1209 32)⟩,⟨Z2019,Z5571,Z2019,Z2019⟩,⟨(R Z2835 u115 115),(R Z6825 u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z522,Z4198,Z7406,Z522⟩,⟨Z1477,Z4960,Z1477,Z1477⟩,⟨Z2204,(R Z6106 u75 75),Z2204,Z2204⟩,⟨(R (R Z3233 u59 59) u61 61),Z6949,(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z721,Z4378,Z7534,Z721⟩,⟨(R u96 Z1645 96),Z5143,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z6409,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3514,(R Z7064 u75 75),Z3514,Z3514⟩⟩,⟨⟨Z1015,Z4586,(R Z7653 u85 85),Z1015⟩,⟨Z1873,Z5298,Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z6725,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3794,Z7163,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3862,Z7202,(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4666,(R Z7691 u89 89),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1946,Z5368,Z1946,Z1946⟩,⟨(R (R Z2731 u85 85) u125 125),Z6756,(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z377,Z4082,(R Z7326 u75 75),Z377⟩,⟨(R u57 Z1261 57),Z4833,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u48 Z2048 48),Z5712,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2887,Z6856,Z2887,Z2887⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4256,Z7445,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5065,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),(R (R Z6229 u61 61) u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3337,(R Z6977 u85 85),Z3337,Z3337⟩⟩,⟨⟨(R Z775 u75 75),Z4444,(R Z7580 u89 89),(R Z775 u75 75)⟩,⟨Z1750,Z5194,Z1750,Z1750⟩,⟨(R u112 Z2430 112),(R (R (R Z6529 u61 61) u89 89) u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3615,(R Z7096 u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R Z7233 u85 85),(R u65 Z221 65)⟩,⟨(R Z1142 u85 85),Z4733,(R Z7713 u89 89),(R Z1142 u85 85)⟩,⟨Z1970,Z5435,Z1970,Z1970⟩,⟨Z2774,Z6787,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z437 65),Z4130,(R (R Z7346 u75 75) u89 89),(R u65 Z437 65)⟩,⟨Z1360,Z4912,Z1360,Z1360⟩,⟨Z2110,Z5818,Z2110,Z2110⟩,⟨(R u123 Z3031 123),Z6896,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z666,Z4290,(R (R Z7485 u61 61) u125 125),Z666⟩,⟨(R u32 Z1577 32),Z5091,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2319 u61 61),Z6293,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3432,Z7009,Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4506,Z7600,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z5224,Z1818,Z1818⟩,⟨(R u48 Z2469 48),Z6585,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3661,(R (R (R Z7117 u61 61) u85 85) u125 125),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z283,Z4000,(R (R Z7271 u61 61) u125 125),Z283⟩,⟨Z1191,Z4760,Z7759,Z1191⟩,⟨Z2002,Z5483,Z2002,Z2002⟩,⟨Z2807,Z6808,Z2807,Z2807⟩⟩,⟨⟨Z497,Z4168,(R (R (R Z7376 u61 61) u75 75) u125 125),Z497⟩,⟨(R u32 Z1432 32),Z4929,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u122 Z2168 122),Z6029,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z3092 122),(R Z6924 u75 75),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z702,Z4338,(R Z7514 u89 89),Z702⟩,⟨(R u32 Z1628 32),Z5114,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z6366,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3464,Z7047,Z3464,Z3464⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4558,(R (R Z7634 u85 85) u89 89),(R (R Z986 u67 67) u115 115)⟩,⟨Z1854,Z5262,Z1854,Z1854⟩,⟨(R u113 Z2516 113),(R (R Z6670 u61 61) u125 125),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3719,Z7141,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z329,Z4038,(R Z7307 u75 75),Z329⟩,⟨(R u32 Z1216 32),Z4780,Z7818,(R u32 Z1216 32)⟩,⟨Z2023,Z5602,Z2023,Z2023⟩,⟨Z2840,(R Z6831 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z567,Z4210,Z7419,Z567⟩,⟨(R (R Z1513 u85 85) u89 89),Z4971,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u123 Z2223 123),(R Z6122 u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3255 123),Z6954,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z736,Z4390,Z7546,Z736⟩,⟨(R u96 Z1650 96),Z5147,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z6418,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3521,Z7073,Z3521,Z3521⟩⟩,⟨⟨Z1019,Z4596,(R (R (R Z7659 u61 61) u85 85) u125 125),Z1019⟩,⟨Z1899,Z5306,Z1899,Z1899⟩,⟨Z2647,Z6734,Z2647,Z2647⟩,⟨Z3817,(R Z7174 u75 75),Z3817,Z3817⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33981 ok33981)
