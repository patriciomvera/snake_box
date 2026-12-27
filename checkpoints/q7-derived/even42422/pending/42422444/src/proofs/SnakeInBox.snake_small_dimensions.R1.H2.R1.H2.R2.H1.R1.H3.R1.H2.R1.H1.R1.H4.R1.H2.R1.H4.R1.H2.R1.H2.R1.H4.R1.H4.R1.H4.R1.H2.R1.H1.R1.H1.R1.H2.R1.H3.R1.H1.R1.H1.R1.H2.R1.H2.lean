import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s12029 : Store4 := (node (node (node (node (node (lf 90117) (lf 128106595147973) (lf 3244363) (lf 90117)) (node (lf 152837888065566) (lf 7986667591) (lf 1117002666804314179) (lf 152837888065566)) (node (lf 8560118009301034107016) (lf 16443547845) (lf 108862791794726) (lf 8560118009301034107016)) (node (lf 1531963) (lf 1135045111048782010) (lf 1531963) (lf 1531963))) (node (node (lf 110512261243017) (lf 120410416455883) (lf 3178857) (lf 110512261243017)) (node (lf 14899470478) (lf 16711885013) (lf 76974940848136) (lf 14899470478)) (node (lf 12819226791) (lf 128108608430249) (lf 134153572876356) (lf 12819226791)) (node (lf 12819325087) (lf 3227907) (lf 12819325087) (lf 12819325087))) (node (node (lf 94568470151309) (lf 1695823) (lf 711647910458277904) (lf 94568470151309)) (node (lf 161631296618535) (lf 14832853149) (lf 134149546344456) (lf 161631296618535)) (node (lf 20535754804) (lf 16175136944) (lf 127556905664586) (lf 20535754804)) (node (lf 11953868503918762827842) (lf 3293463) (lf 11953868503918762827842) (lf 11953868503918762827842))) (node (node (lf 10035389090457605734408) (lf 16174948559) (lf 1116979577060089886) (lf 10035389090457605734408)) (node (lf 92919941079177) (lf 1585318752055656528) (lf 107761669537806) (lf 92919941079177)) (node (lf 135802102669479) (lf 140204310323415) (lf 135802102669479) (lf 135802102669479)) (node (lf 1468220762757849154) (lf 3309863) (lf 1468220762757849154) (lf 1468220762757849154)))) (node (node (node (lf 2483101701) (lf 114912455598217) (lf 3391829) (lf 2483101701)) (node (lf 14563877001) (lf 1108007568621101254) (lf 1080977167783411779) (lf 14563877001)) (node (lf 1417261) (lf 16577798375) (lf 134151559610406) (lf 1417261)) (node (lf 137451705696443) (lf 139105067245789) (lf 137451705696443) (lf 137451705696443))) (node (node (lf 109962438312073) (lf 14631420107) (lf 3244397) (lf 109962438312073)) (node (lf 29139809902597) (lf 16711884953) (lf 91268592222216) (lf 29139809902597)) (node (lf 855780697969049742) (lf 9150634525732254580904) (lf 127556637229126) (lf 855780697969049742)) (node (lf 17114325175) (lf 3318163) (lf 17114325175) (lf 17114325175))) (node (node (lf 1171471) (lf 114912858300615) (lf 954842291477438480) (lf 1171471)) (node (lf 100067236446375) (lf 1826911) (lf 91268860657676) (lf 100067236446375)) (node (lf 7852171301) (lf 16846348531) (lf 135255500439656) (lf 7852171301)) (node (lf 117111747322053) (lf 3277083) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 936845489248256140) (lf 14027432081) (lf 1080956277062393896) (lf 936845489248256140)) (node (lf 128105521160359) (lf 1810649) (lf 1163278) (lf 128105521160359)) (node (lf 1107989974287311014) (lf 2039929) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1035945575865450695) (lf 3277107) (lf 1035945575865450695) (lf 1035945575865450695)))) (node (node (node (lf 4630814725) (lf 128107668906121) (lf 3408225) (lf 4630814725)) (node (lf 1270046982769180682) (lf 135254830145734) (lf 1144031961552699459) (lf 1270046982769180682)) (node (lf 12684992677) (lf 16577781927) (lf 134151559610406) (lf 12684992677)) (node (lf 16980091067) (lf 139104597278908) (lf 16980091067) (lf 16980091067))) (node (node (lf 5033287691) (lf 5167947789) (lf 3228023) (lf 5033287691)) (node (lf 1315079681447600132) (lf 8255135819) (lf 108860778528776) (lf 1315079681447600132)) (node (lf 16174686383) (lf 876619) (lf 137452242026566) (lf 16174686383)) (node (lf 1564857) (lf 3178761) (lf 1564857) (lf 1564857))) (node (node (lf 9961593105864873598986) (lf 122609439694991) (lf 1134986279256612880) (lf 9961593105864873598986)) (node (lf 1384489) (lf 14967070927) (lf 111060070252556) (lf 1384489)) (node (lf 12685058213) (lf 9298276040563618382004) (lf 2048122) (lf 12685058213)) (node (lf 116561924391109) (lf 3227941) (lf 116561924391109) (lf 116561924391109))) (node (node (lf 1745049) (lf 1531287651155116117) (lf 1116988373153112110) (lf 1745049)) (node (lf 101716168319113) (lf 23757406274) (lf 127552879132686) (lf 101716168319113)) (node (lf 12416639145) (lf 1121531563521802424) (lf 12416639145) (lf 12416639145)) (node (lf 126458200178887) (lf 3178821) (lf 126458200178887) (lf 126458200178887)))) (node (node (node (lf 40134926016521) (lf 58829174317131) (lf 3228003) (lf 40134926016521)) (node (lf 120958896808076) (lf 14564384969) (lf 7379508364282998194206) (lf 120958896808076)) (node (lf 1433647) (lf 62129453998121) (lf 111063828348996) (lf 1433647)) (node (lf 16980091053) (lf 3162371) (lf 16980091053) (lf 16980091053))) (node (node (lf 80999653353768227677749252) (lf 112713566560397) (lf 3187075) (lf 80999653353768227677749252)) (node (lf 125356406538405) (lf 8389369941) (lf 1114120) (lf 125356406538405)) (node (lf 11879653521) (lf 1639378441600843852) (lf 1654858) (lf 11879653521)) (node (lf 565315) (lf 3293455) (lf 565315) (lf 565315))) (node (node (lf 113261375783055) (lf 5436416017) (lf 810734798842003486) (lf 113261375783055)) (node (lf 57727112241161) (lf 17114587351) (lf 135249326424076) (lf 57727112241161)) (node (lf 450599) (lf 69827109511255) (lf 450599) (lf 450599)) (node (lf 1630279) (lf 3162407) (lf 1630279) (lf 1630279))) (node (node (lf 116560313417880) (lf 134705007206597) (lf 927841584031490102) (lf 116560313417880)) (node (lf 6789194545579406164104) (lf 16242229476) (lf 108862657576996) (lf 6789194545579406164104)) (node (lf 12416622745) (lf 69827377979483) (lf 12416622745) (lf 12416622745)) (node (lf 57729259986953) (lf 3211591) (lf 57729259986953) (lf 57729259986953))))) (node (node (node (node (lf 548869) (lf 110514274869385) (lf 3293515) (lf 548869)) (node (lf 1253401) (lf 12618104422856315822150) (lf 1144024264971190339) (lf 1253401)) (node (lf 1425580) (lf 16443547813) (lf 111061815083046) (lf 1425580)) (node (lf 1007675) (lf 1144052310303523002) (lf 1007675) (lf 1007675))) (node (node (lf 92369178460297) (lf 119860593524939) (lf 3211625) (lf 92369178460297)) (node (lf 14899724447) (lf 14564368537) (lf 76974940848136) (lf 14899724447)) (node (lf 11745419407) (lf 128108474212521) (lf 135253084520516) (lf 11745419407)) (node (lf 17114325179) (lf 3252619) (lf 17114325179) (lf 17114325179))) (node (node (lf 112160656195725) (lf 44535523139655) (lf 756683906732064784) (lf 112160656195725)) (node (lf 161631833489447) (lf 14832804045) (lf 137448081276936) (lf 161631833489447)) (node (lf 20535787572) (lf 16174940336) (lf 135253487173706) (lf 20535787572)) (node (lf 11953832472922519257092) (lf 3326231) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 79724190736521) (lf 14027448465) (lf 783718698635870248) (lf 79724190736521)) (node (lf 128104447402149) (lf 1827037) (lf 108861181181966) (lf 128104447402149)) (node (lf 135802505322663) (lf 140204310192311) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211393167559) (lf 3326247) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 4630585349) (lf 128107668906181) (lf 3359063) (lf 4630585349)) (node (lf 118759605084296) (lf 122060287959238) (lf 1117005965339246659) (lf 118759605084296)) (node (lf 3020201997) (lf 15638257863) (lf 135251071254566) (lf 3020201997)) (node (lf 12685107381) (lf 139105000128732) (lf 12685107381) (lf 12685107381))) (node (node (lf 1006739467) (lf 1679437) (lf 3342701) (lf 1006739467)) (node (lf 1315079681447624741) (lf 1794139) (lf 91268592222216) (lf 1315079681447624741)) (node (lf 11879702701) (lf 9150666052579047833768) (lf 1622086) (lf 11879702701)) (node (lf 12819226783) (lf 3326211) (lf 12819226783) (lf 12819226783))) (node (node (lf 43432789811215) (lf 114912858300559) (lf 963849490866397200) (lf 43432789811215)) (node (lf 126455515512999) (lf 6376087639) (lf 107761535320076) (lf 126455515512999)) (node (lf 12416622757) (lf 2007157) (lf 137454523727976) (lf 12416622757)) (node (lf 125907840344261) (lf 3293467) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 936845489248256136) (lf 14027399313) (lf 1116985074618228776) (lf 936845489248256136)) (node (lf 128104447402121) (lf 1777873) (lf 134149948997646) (lf 128104447402121)) (node (lf 135252682399910) (lf 66528440393833) (lf 135252682399910) (lf 135252682399910)) (node (lf 117661570236615) (lf 3309875) (lf 117661570236615) (lf 117661570236615)))) (node (node (node (lf 1122313) (lf 8560262142083443769540) (lf 3473761) (lf 1122313)) (node (lf 1270064574955225098) (lf 5973401685) (lf 1117024657037197379) (lf 1270064574955225098)) (node (lf 11611185293) (lf 15503777959) (lf 108864805060676) (lf 11611185293)) (node (lf 12685058221) (lf 140204578889951) (lf 12685058221) (lf 12685058221))) (node (node (lf 614411) (lf 114912724082885) (lf 3252619) (lf 614411)) (node (lf 125905692598437) (lf 138003542139083) (lf 108860778528776) (lf 125905692598437)) (node (lf 11879686313) (lf 8255266891) (lf 127556637229126) (lf 11879686313)) (node (lf 1564849) (lf 3244301) (lf 1564849) (lf 1564849))) (node (node (lf 113811198828687) (lf 8191291231262545068174) (lf 1143993478645571600) (lf 113811198828687)) (node (lf 26940786663461) (lf 17114587355) (lf 127552744914956) (lf 26940786663461)) (node (lf 16443154597) (lf 9150688575524852891828) (lf 16443154597) (lf 16443154597)) (node (lf 125358017413317) (lf 3260709) (lf 125358017413317) (lf 125358017413317))) (node (node (lf 1482909) (lf 134704738771141) (lf 1144009971319988270) (lf 1482909)) (node (lf 128105521160357) (lf 1892581) (lf 91270471270436) (lf 128105521160357)) (node (lf 12416639129) (lf 1121531562716496056) (lf 12416639129) (lf 12416639129)) (node (lf 1646665) (lf 3293509) (lf 1646665) (lf 1646665)))) (node (node (node (lf 40134926082057) (lf 99740291179273090748661770) (lf 3260771) (lf 40134926082057)) (node (lf 1302559) (lf 16711885015) (lf 8855247890182446678046) (lf 1302559)) (node (lf 11879702695) (lf 66527500509225) (lf 9002920942854914785348) (lf 11879702695)) (node (lf 16980091037) (lf 3187075) (lf 16980091037) (lf 16980091037))) (node (node (lf 81000834017446539126980612) (lf 121509793849485) (lf 3219847) (lf 81000834017446539126980612)) (node (lf 125356406571173) (lf 14832853205) (lf 134149546344456) (lf 125356406571173)) (node (lf 16174686377) (lf 1639378441197944876) (lf 134153975529546) (lf 16174686377)) (node (lf 581699) (lf 3326223) (lf 581699) (lf 581699))) (node (node (lf 113261375897743) (lf 7583965201) (lf 954849988058832926) (lf 113261375897743)) (node (lf 57727112224777) (lf 14967038111) (lf 137448349712396) (lf 57727112224777)) (node (lf 7986405415) (lf 69826975031351) (lf 7986405415) (lf 7986405415)) (node (lf 12027664488512367419458) (lf 3211559) (lf 12027664488512367419458) (lf 12027664488512367419458))) (node (node (lf 5838921759) (lf 14832804037) (lf 1080963973643788342) (lf 5838921759)) (node (lf 8560081976655523119240) (lf 16443580645) (lf 111061680865316) (lf 8560081976655523119240)) (node (lf 12416524441) (lf 1144052860663513306) (lf 12416524441) (lf 12416524441)) (node (lf 57729259970569) (lf 3260743) (lf 57729259970569) (lf 57729259970569))))) (node (node (node (node (lf 141841429250052) (lf 128106595147913) (lf 3342667) (lf 141841429250052)) (node (lf 1261056277933662216) (lf 135804250415303) (lf 954876376337989699) (lf 1261056277933662216)) (node (lf 1523884) (lf 15369543845) (lf 127554489745446) (lf 1523884)) (node (lf 16845873339) (lf 2072701) (lf 16845873339) (lf 16845873339))) (node (node (lf 109961364504713) (lf 13826097355) (lf 3309929) (lf 109961364504713)) (node (lf 122058542669966) (lf 16711885001) (lf 78074452492296) (lf 122058542669966)) (node (lf 12819226767) (lf 9150666052579048063176) (lf 111063962566726) (lf 12819226767)) (node (lf 12819292335) (lf 3260675) (lf 12819292335) (lf 12819292335))) (node (node (lf 112161729937549) (lf 43435743043599) (lf 783705504496336912) (lf 112161729937549)) (node (lf 161631833538599) (lf 16980353229) (lf 78074720927756) (lf 161631833538599)) (node (lf 20535787574) (lf 16577896691) (lf 137452510462026) (lf 20535787574)) (node (lf 11953868501719538221060) (lf 3424537) (lf 11953868501719538221060) (lf 11953868501719538221060))) (node (node (lf 97316511015049) (lf 14027432137) (lf 819747495654899752) (lf 97316511015049)) (node (lf 97318121824393) (lf 1827033) (lf 111060204470286) (lf 97318121824393)) (node (lf 135252682408119) (lf 9372063017957968232630) (lf 135252682408119) (lf 135252682408119)) (node (lf 127007486189767) (lf 3162419) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 2483134469) (lf 119310502109321) (lf 3318163) (lf 2483134469)) (node (lf 3959676957) (lf 135254830153943) (lf 1144027563506122819) (lf 3959676957)) (node (lf 11879686309) (lf 15638257831) (lf 137450094542886) (lf 11879686309)) (node (lf 12685107373) (lf 139105000128700) (lf 12685107373) (lf 12685107373))) (node (node (lf 106507) (lf 44535388921925) (lf 3285391) (lf 106507)) (node (lf 1315075283132653572) (lf 6241869899) (lf 107761266884616) (lf 1315075283132653572)) (node (lf 11879702697) (lf 9150666052578913616040) (lf 134153707094086) (lf 11879702697)) (node (lf 17114325167) (lf 3350935) (lf 17114325167) (lf 17114325167))) (node (node (lf 9961448981879765196810) (lf 122609439695047) (lf 981863889644314640) (lf 9961448981879765196810)) (node (lf 126456052383911) (lf 8523604047) (lf 108861046964236) (lf 126456052383911)) (node (lf 134702591025317) (lf 66528305913909) (lf 1998964) (lf 134702591025317)) (node (lf 125908377247941) (lf 3178789) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 936845489248239752) (lf 16174948497) (lf 900815587818102830) (lf 936845489248239752)) (node (lf 97318121808009) (lf 122060556402896) (lf 135249460641806) (lf 97318121808009)) (node (lf 3825639449) (lf 136905775554793) (lf 3825639449) (lf 3825639449)) (node (lf 126457663258823) (lf 3326259) (lf 126457663258823) (lf 126457663258823)))) (node (node (node (lf 22541666230281) (lf 8560262142083443753096) (lf 3162467) (lf 22541666230281)) (node (lf 1270064576834289674) (lf 5973286937) (lf 1144046255204073539) (lf 1270064576834289674)) (node (lf 12684992653) (lf 66528037642313) (lf 108864805060676) (lf 12684992653)) (node (lf 16980091061) (lf 1148555360443547838) (lf 16980091061) (lf 16980091061))) (node (node (lf 1155085) (lf 114912724082829) (lf 3277175) (lf 1155085)) (node (lf 98967590600869) (lf 138003676356811) (lf 111059801817096) (lf 98967590600869)) (node (lf 11879686289) (lf 8389533803) (lf 135253218738246) (lf 11879686289)) (node (lf 1515697) (lf 3211535) (lf 1515697) (lf 1515697))) (node (node (lf 95668115996815) (lf 999913480378695822) (lf 756688304778575896) (lf 95668115996815)) (node (lf 22542605918217) (lf 14967070879) (lf 1146892) (lf 22542605918217)) (node (lf 1098981675520925860) (lf 9298276040562678857908) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 125358554284229) (lf 3309861) (lf 125358554284229) (lf 125358554284229))) (node (node (lf 1745053) (lf 14564368581) (lf 1135006070465912884) (lf 1745053)) (node (lf 128104447385737) (lf 1990885) (lf 91270471270436) (lf 128104447385737)) (node (lf 16711622839) (lf 1121530463204868280) (lf 16711622839) (lf 16711622839)) (node (lf 57729259987013) (lf 3342661) (lf 57729259987013) (lf 57729259987013)))) (node (node (node (lf 9740205152083120300036) (lf 99740291233316286277107722) (lf 3309923) (lf 9740205152083120300036)) (node (lf 253967) (lf 14564384921) (lf 8855401025763917086774) (lf 253967)) (node (lf 11879702671) (lf 1621357445551554600) (lf 127556503011396) (lf 11879702671)) (node (lf 12819325111) (lf 3195139) (lf 12819325111) (lf 12819325111))) (node (node (lf 112711552868493) (lf 121509793800333) (lf 3416479) (lf 112711552868493)) (node (lf 1368103) (lf 14832853197) (lf 137448081276936) (lf 1368103)) (node (lf 16174686353) (lf 1974385) (lf 135253487173706) (lf 16174686353)) (node (lf 614467) (lf 3440913) (lf 614467) (lf 614467))) (node (node (lf 1187857) (lf 14027448525) (lf 963857187447791646) (lf 1187857)) (node (lf 97318121824421) (lf 17114587343) (lf 90169483231246) (lf 97318121824421)) (node (lf 974903) (lf 1684412239320891446) (lf 974903) (lf 974903)) (node (lf 1468216364308684866) (lf 3227943) (lf 1468216364308684866) (lf 1468216364308684866))) (node (node (lf 152835740385304) (lf 16443416773) (lf 981894675969933379) (lf 152835740385304)) (node (lf 8560118005452542083208) (lf 15638241477) (lf 127554355527716) (lf 8560118005452542083208)) (node (lf 16711622825) (lf 1144052860663513274) (lf 16711622825) (lf 16711622825)) (node (lf 114912455614661) (lf 3293511) (lf 114912455614661) (lf 114912455614661))))) (node (node (node (node (lf 872488965) (lf 128107132035269) (lf 3457359) (lf 872488965)) (node (lf 12416393353) (lf 135804653068487) (lf 963883575726948419) (lf 12416393353)) (node (lf 1523886) (lf 1099005867796758692) (lf 1359910) (lf 1523886)) (node (lf 16845889723) (lf 8389615733) (lf 16845889723) (lf 16845889723))) (node (node (lf 109962438246537) (lf 14631403723) (lf 3178861) (lf 109962438246537)) (node (lf 1351717) (lf 14564270233) (lf 90169080578056) (lf 1351717)) (node (lf 105015105872015) (lf 8855486620552901755048) (lf 111063962566726) (lf 105015105872015)) (node (lf 12819292319) (lf 3293443) (lf 12819292319) (lf 12819292319))) (node (node (lf 112161730035853) (lf 12322848423588720623686) (lf 927820693310562320) (lf 112161730035853)) (node (lf 100617059377319) (lf 14832738461) (lf 78074720927756) (lf 100617059377319)) (node (lf 1482805) (lf 16846332147) (lf 1900648) (lf 1482805)) (node (lf 11953868503918561476612) (lf 3244315) (lf 11953868503918561476612) (lf 11953868503918561476612))) (node (node (lf 936828446616682632) (lf 16174948557) (lf 900812289283219496) (lf 936828446616682632)) (node (lf 101716168335497) (lf 1827025) (lf 127552879132686) (lf 101716168335497)) (node (lf 135252279746726) (lf 9372063017957162926262) (lf 135252279746726) (lf 135252279746726)) (node (lf 127008023060679) (lf 3195187) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 4630618117) (lf 128106595131529) (lf 3375457) (lf 4630618117)) (node (lf 3959676939) (lf 135254427492550) (lf 1144030862041055299) (lf 3959676939)) (node (lf 11879686285) (lf 16577781959) (lf 127554489745446) (lf 11879686285)) (node (lf 12685107357) (lf 139104999932092) (lf 12685107357) (lf 12685107357))) (node (node (lf 122891) (lf 5167996997) (lf 3482023) (lf 122891)) (node (lf 1315079681179164676) (lf 6376087627) (lf 107761266884616) (lf 1315079681179164676)) (node (lf 11879702673) (lf 1007723) (lf 135253218738246) (lf 11879702673)) (node (lf 1564861) (lf 3449251) (lf 1564861) (lf 1564861))) (node (node (lf 9961593097067841052682) (lf 113813078204559) (lf 1080943082922860560) (lf 9961593097067841052682)) (node (lf 126456052433063) (lf 14967070935) (lf 108861046964236) (lf 126456052433063)) (node (lf 16443187381) (lf 9298276040563618513108) (lf 2015350) (lf 16443187381)) (node (lf 1026937276964864197) (lf 3195173) (lf 1026937276964864197) (lf 1026937276964864197))) (node (node (lf 1286297) (lf 1744981) (lf 963865983540813870) (lf 1286297)) (node (lf 128104984289445) (lf 876611) (lf 137448483930126) (lf 128104984289445)) (node (lf 12416639157) (lf 136905641107641) (lf 12416639157) (lf 12416639157)) (node (lf 126458200129735) (lf 3350935) (lf 126458200129735) (lf 126458200129735)))) (node (node (node (lf 40133852274697) (lf 1663051) (lf 3195235) (lf 40133852274697)) (node (lf 12684861581) (lf 14564384981) (lf 1144052852273938499) (lf 12684861581)) (node (lf 846773498580074636) (lf 66528037642281) (lf 111063828348996) (lf 846773498580074636)) (node (lf 12684992669) (lf 140204243140798) (lf 12684992669) (lf 12684992669))) (node (node (lf 24740957921293) (lf 121509793849541) (lf 3342711) (lf 24740957921293)) (node (lf 125355869667493) (lf 6241869909) (lf 127552476479496) (lf 125355869667493)) (node (lf 16174686381) (lf 7584178221) (lf 127556905664586) (lf 16174686381)) (node (lf 104466222612656) (lf 3244303) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 113260302041231) (lf 7583965263) (lf 783709902542848024) (lf 113260302041231)) (node (lf 57727112241189) (lf 14967038159) (lf 134149814779916) (lf 57727112241189)) (node (lf 1499191) (lf 2023543) (lf 1499191) (lf 1499191)) (node (lf 125358554316997) (lf 3326245) (lf 125358554316997) (lf 125358554316997))) (node (node (lf 1745077) (lf 16443449557) (lf 900819985864613942) (lf 1745077)) (node (lf 128105521160329) (lf 1990887) (lf 107763145932836) (lf 128105521160329)) (node (lf 12416622761) (lf 2056315) (lf 12416622761) (lf 12416622761)) (node (lf 40136939708425) (lf 3162439) (lf 40136939708425) (lf 40136939708425)))) (node (node (node (lf 110512261177481) (lf 99740291233317385788735498) (lf 3342691) (lf 110512261177481)) (node (lf 12751986830) (lf 14564368585) (lf 9298122883533751631926) (lf 12751986830)) (node (lf 97318524477583) (lf 1621361843598065704) (lf 1605700) (lf 97318524477583)) (node (lf 12819325103) (lf 3219847) (lf 12819325103) (lf 12819325103))) (node (node (lf 112711552966797) (lf 990906280989769868) (lf 3383707) (lf 112711552966797)) (node (lf 1324087980348211239) (lf 16980353243) (lf 127552476479496) (lf 1324087980348211239)) (node (lf 168229171806260) (lf 16175136976) (lf 137452510462026) (lf 168229171806260)) (node (lf 1613893) (lf 3211543) (lf 1613893) (lf 1613893))) (node (node (lf 9346855575561) (lf 14027448521) (lf 1080950779504255006) (lf 9346855575561)) (node (lf 101716168335525) (lf 14966972575) (lf 91268994875406) (lf 101716168335525)) (node (lf 7986405415) (lf 136905775308983) (lf 7986405415) (lf 7986405415)) (node (lf 1468220762355195970) (lf 3260711) (lf 1468220762355195970) (lf 1468220762355195970))) (node (node (lf 152837888065560) (lf 1761367) (lf 1080973869248479299) (lf 152837888065560)) (node (lf 8560118009301034123400) (lf 15638241445) (lf 1343524) (lf 8560118009301034123400)) (node (lf 16711622809) (lf 1144052860663316666) (lf 16711622809) (lf 16711622809)) (node (lf 119310502125765) (lf 3342663) (lf 119310502125765) (lf 119310502125765))))))
set_option maxRecDepth 524288 in
private def p12029 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb0c176464d816e064c05c419183220412325c2f3019919260fb81c28c8f0a740454645861a176a136c107031a040a09bc11b026e040a09ec26d027a0d0a132c29904c9190e0c281048c8308dc0ff82ec8c7f0c4c31f419d820606740b8863a8c7f032c0b88107033a18f608381030c7704cc0c681b68c73160c0644637821a040a31ac12300a918ce18981ec832f02040cb83c307fd18c616b82ec8c5f068416a80a285630ccc158821e874f05641d3462d80da0dc6097810286bf0d7c1b8437385360dca315c29705190d8e16c81a906c60e52314c1070206063409a8116864706641c7432186460c821bac2a906e90096044820d0049189e081819f020916e61da83bf00a216e404046258456188e12082248c430604083461f80c6009218fc0d1063d18760ac81408c37038420046198022070a30bc41b0c2b0fa40a046138232040a308c2390449018600b80608c1f008c19180248c1b03840144417882e0cea305c0d70181182607080b6843b06f410e45f381a217ca303c02f0751181600880ac8acf00ac2b3456b8ad60f3a1d5c3ab063d0e9e1d380c28c070384065417582ea0dca098c131068502960d580a48c030c0413985ff83fe07522fec12f00d917ee10a82e7051917c60ab80cc8bbf0bfc07a82050be202dc0f681370bbd17e60ae81448bef028c02d4421832604ac0db42bf837a10820cac38306fa0afc0ca45f5826e0d0a2f9c1470171170e18680e3019507ee0fd85c28be30bfc07a8205064d17be17981ec8bdb083c2c341c7845e071a210c3a107320e6c210441d87060dec0c88390832b06541c8437182ea0dc20b5c2450839059e0b581b102cd107620e81dc8bd7046406245e985fa08040e9442183e6108220bc4170659053e0a783528bcf07cc0f643998732070a2f2c24507e2065a2f1c1470281178600583a08833086c1cd84188bbf09841a145dd87e2077a2edc34705f60be22e6c15d0b99176610181d48baf07f40f645d5861608040f645bd81aa16f22e8c30b0ba1174e00483a8880f057c06242e1880e0b822e8c20103dd0d561aa81de865706f4117832a8b9f0bf417c45cd829205022e5c0e1016917261d483eb028105960b88164829b053406f83bc8b8f09a403545c582a202ea11ec23d03ad170e117800b038517060fb81de884310840f645bf81b616f600480ac8b77055c06745b984fe09040f8458b83320e422b3c05f000e0e841d9803a8877052421cc1410867159c058442f801a02b2216c3470b1510a61c2833d0671108e18281d68843090410d441d843607cc11581d2881b080c01243ef848a065a0e0c1b90381071e0dc81c6838b06e40e241c38372070a0edc1bb03b5077e0dd81de843706f410d421f837a087a002c3ef00090fb61f783ec87870fbc1e143cb881a0f2a1e0c40d0781101e2178406879310b41e44413886610a21d9c43307650eae21d8422873b10e421042f1883a0bc2170c41305c100161d5800483c30e7400241978376078201fc197007d16de0318044876f00bc1db45b587f20f3a2d9c181021204122d8c123019d16be1fc83e687bb0f7406245ad829202aa1ddc3ef07750ee620683b88b5700bc00783b68b530a040f045a786d60d7221ac42d086907760dd81dc8b4b03141d3c005074e0f822d1c2f1000a0e9c20e45a182320e7a2afc3db0185107e20f82f08ab70bcc0e944198832156a1dbc09d00a200142af83b68b3f04d4034426584ca0af4176459d84d601a22cdc29905ae0f8e12f82ec812300141f180908b33048c08345978472010a2cac27d03a9164e1a282fb06120be2190c32105f11646091805a8b1f080c0e9458d840600a22c5c30105f1155e12782288aab080c0134415860a0752200c113016d0f160c18560874b0e9400243bd860602e21d7c12301950d562ab82f086a30c0c200432d882a0bc2195c2f10aaa086a17ac32d05e60caa042c35505ea0d42030c061077a0ebc1e2808487e710341f94589803a0f641d8c439076110f60ac839e88130b74176436588120b82160c2c106c9063e0c7819d036d104618280b886cf0bfc05c436585a20bb2129c25f05a20b1c12982ed04420a7c0eb42c785760af40eb425384be0bb40ff825281330d9417b8366807f0b1c01f80988813104421e8408877f10ec1df42a5854a0dca1e3c433078d161e17e81d48b0b0c1405d4583833a041a2c0c34905f115fe1a382f88afb0b141c8457b8296037c05c45798626033a2bbc1cb05f110fe153808a87bb01441ee842788660eda207c20103d1102e089804085070b84141840f087e102a20bc439084d10060a980ba87fb105c17843f1881a0ff21d0c3a100090f8e2af83c6875300141d3c3a9074d0eb61d683e2876b10ec1da439f873e03121cdc43308010e661f8839b073200122bac11301750f5e1d683d68ae708e40eb4559800a156405843db85e20f6c21d84168ac30bc42b08144873f0f6c1cf83e7028915c609f80c50adf154c1f3456d87ce15ae1cf83db018515a60ad81448837106c178456787ca0f3621c83cc8acb158c2b082f08ac705240a145558aaa10022b0c41b07d310b41f4455f88660e82201c06300b10e8e2068402843b08741d184008abb10e41f8455b837a0bc22acc3cd08720e622abc41707f310ec1fc43a3874610641784555886610622a9c43b07b5) (ReplayFast.packedGroup 6 0xb7c051401d803a171c0068149037605042db401d803a1534180851e803b007401d80110c0e00440dd8140803b00ec008860708720074262806f0bd6132201dc0110376171c01d8597005a001201dc5c7002206ec31d8231021600b41cc83a9074207cc0fb83d5076600ec25d463b802206ec17d8231021600b41cc83a9074207cc0fb83d5076600ec25b45c7803a135201dc03b0b8e02b2318c1390d29188e090817902a204440db461582b2100e1f083eb0ce90956118802d0731050601683a880eb18742b7819c803b050417e86110472089c1688301060a007402481d900ea09521e5c09507960faa00ec4030039160e0ee86250b05065e140815d032d172e11485bd823209041db443d82b216f2205c2810101050628f81410226183408186270302046404b806f087a141a078c11301e2018c11d811c812f01cc020812880e7044c097812d081601cc05a4041822616a40a8804100e6025c05a80df036d054607881510b9505060a084fe8c1f10f426f45bd83760cde34d841e8283029c2de854d0c1e13a400e833700de08ac00881490c0e0fcc32481410951183e00884390c0f05242db45eb829205022dec30309fe147c18185bd00920074115806f0bd61a4c1f9801104c6141a2dec5eb09d2147c00881f50b7917ae17d85468b8f034402e80268b7b00bc1d8839907fe08ac31181dc8b6f0f541f5867c8b2f07d41ff83f50a1307743128692878b0cbc1e24075847201d221cc1bb0c0d098e06b83d507c202b4309860a80eb097c13181d100ea165a0cec0d70339104e067817101950fee0318022876306ec34240f181e2198a0cec159018503a60b080ce80df0bcc09185b1075e06742cc401d89d20074180851f05f613fc008806f0022089412084b903ee07741fb83b1079a151c06d85ea80df089412080630b6e010c084806f0c3e008c0f980d1087202b200ec4e9066e007425c84ff01d2153411282410292104c2a340e985fa147a00ec1bf060e089412084ff002212e40fb81dd07ee0fec1d883cd07d200742de80e90a1116f60a4867c803b03542de85c7003917ae00e85b58b8e16fa209c0db03f200242da43d1820a1a7c066433789d2018c209806308060f44307822901120cda209c227044a010c125806f0582183c01283068673104c19c43d184420f4219bc25104690c7619b831c87a3018c1e882d500ad171e084805d0089100e11c830687a3018c2018057035706ac05140e9824603a20c9c2e305d20a2a0c5c1f304fe1a5a023c2f303260f42020c0410b8e011a0aac16f031605521e8c66d02a9064e0c9818b02090cee058833b08260f420a0c159028116d605784398b6a07720a0c14108720f9c08485530bd6040a11dc097022a010211ac235047517c611486810c610d7e0db816101ce0332050c2d501410bd6057861507a503a617981070206032c06780e9072a18ea102c0af01a217c40a040eb8d46081414880eb0492032c066813106be0bd2356c2b3044d1aae15d82c3044d1aa601980048d4f03542de80c10c27042430946a5879a0f942b146a3840a07ba30ec1490c391a860ac86168d3f06040ab813e8d3b107c0ac869b875a1584346c6210189190e08a8642847708ec176466784ca08a20b5c03102d50e660dc839886570cc4195417981c205e2320c3050ccd18fe0fe86408bc306e42f04639824218e2316c1350c5918de31f85788b53046c31b4595837616a2184c3090d1903f6180859481f703f40da80fa8c570b3c31542b180660ac234cc31303e10a4618582908d2f0c4c0f7437582fe0dd21afc29b06bd197e18281d281bb033406780df01ba197a34ac26300d11a4e0fa861883bf0a040ef469185e608cc0e9825f04491a3e18882f88d1b0bec1b68324882f0cbc20b468b8662168a1c8c39107010e0e1a383828d1308e430882270cd21a1e12981d28d0700141ff81dc842b1a0c10a4355837607d41aa4135826a01b2342c02f000909e6139827905d91a0e0f7825f03e11a06113825d045119fe10181ee8c93002c324411d824a04740db467d816219ee2d981428433070c10c81dc8b9f0c242e74679824a018c0db8677810e008a191c1af030e06b419143278616080417e8326885f042c2174675818a19ce0a2862182321882338c24f00ad105e1c384168cdf05cc066466d82ee05bc06645c582221712148c20503d90a3e14882e5051d156e11c855a8cd70a7c14b81ee8cd3093c112466783c6195c0e982c30829192e188858082a305440db459d819a06940b7842082f316740bc81730c9602e2306c11302091676011859d0c1919962bd81b6842b08540f74663829602d2330c105020e0444086865f824206da200c11308010986130833e8cbb0bfc32dc3090b01100608181050c4e100216ec2c505b9160e0fa81c2835b06b40d18106872b06942c1432386fe0e0c1a38390833f0c140cf42dd864606441c741a985ba06a41ca43e387c6089232cc2cf05da0a6414b84148caf166c16b8415052e0bb21f1c3050846089c0e9829f05a20aec1f14655844a194611481ed03e2099616782648803044c20086510cae02ea0cfc105020602dc05d86550316067a154c2a90115177e18585de8caf062c32b419f833e195e09681b68cab02ec0bb80b68ca7052c07880b88ca3044c200817701751936070864c8c9f)) (q (ReplayFast.packedGroup 6 0x2406a84c7898e02ba278c2010b0d137600383a8886b169c21a841a898f0ea41ea439983ee0e6211ec4c5047a17fc17644c584ea09ec176443d82fa04ce09980fe86530bf4194428d85ae0a32163c13900d9084e12f859b03c6084c18082c688770c1405b40ed821a03b405b4439862604aa20cc1730c8d0256017809488130c44189828e8077015401d805885770aec14b83ef859e0bb21edc681081208a2132c265046e166c11443d383aa074c14b864e87a308e40e943bd82a60ef21afc31106bd0ede0dd83a8875f06ec3414179836a05e21a5c2fb06950e5618586a2826f056415740e982b204da067c311024603a40674137833a035c1ef815107d204da1c4c6250385038e17f80e2819f0ebc09180cf0c7903d607a836686db093c0f8434d83ea098c1f883f30a11049e32680e10c1204341a640cf82c6049c067434d8c7206da1a1c329027704ec1a140e3861a038a1a5c34506da0d3a1a0c0d101910cae1a2868e82cb16c41d7839502c901ae09c806a85bf0424157c2af020905060dc8140857f1a342b442718b8a1992121c1490485025604e80948487174c2ac83eb0cf505462b580ac812f05640ae850a806f025c01b83130616141c0a88546812f00dc00881b9048609c429c85070086025c2744243806e00440dc831f057e14e412184e8857f13a41178331006e004416f4271806e004415f4097805e027404b4231811601e2102c3d704090506007814081d70d1407541c1805a00bc26340eb86da0d4a059c24f0cce19a204bc159038102461978544806f02cc01b830b0a8d00de01b80b3008209c201bc0eb016613fc2a385df0972002c0dc8043012e13a426a802f013a024411885670bc2109c01b40eb848e03ac02081b9060d03ae05984fd09f60afc019800b01d6129a138c54709fe038c283412b8c9a180c0708609019a02e409581a50cda06da075c0eb0521038e2e180e30172167405b41fb8cda1082059c041037207ec27f840101661354283800f04e107ee0fd8247866214e2059c3130372195402180970c6e090427480b309a907ee27f832b03720104189824701c2107c0fd84b90016010c34284e883f706e4196855d0626010412380e10a7207ec25c430787b60c1a195c0410372107c1d683070a0d0c7e0918636860f056430b85f30185091e05c824701990b860ac85a4855b034408483d0808301041e44271805a09561d48614843b044c157860c8083087427f81b9008209541388539001e0d3404b84d484e301040ac81b908060ea429c834d00910956198869c81d7090419540b3823216aa020c041006601041e4821d016613cc281834d09be00ac04b84c8816701040378049805e13a2020c50700820f240378049055a0d02024c21d09fd01061e4821d060e0104007800b009213cc28184c9069a025a024c34b043a06fc024806f04e1012617984fb01d6129a020c5070792010403784e880830c7c0dc83a1078e078402482f30082027417080b3020a040c0c08119012a0edc155824103da08a40f9825509a10c7e0dc821d05e6090c27d4307843a13fc181854c81d703ac183421d863e0524008821d02b210ec08481050206060408c857086f70e241bd43cb8066174a01bc109006e040c08c804c85c30334065815705c10c7e10e8151077508761e4821d00660cc411781b905e60bc420c83f3063d08761e48539069a13a400881b9043a141a1e4c01d0a550afe117833100660afa10ec21d02290eee2a382fb0a990e961a684ea873b0f2c0a2435f82360d7a1b2c0e70ced0d7e090835e869b0bcc0214341845e0cc417982be863f09042f3861885c304642dc42df80620afa157c103030216820c7c2f3031d0ab6007800b04e301042d484a30c4618da123c157028e185a04bc1130c4e025c08142438caa08762de86368083044c3138040822b08a408a822484370b8412341c1875207841f586730b71063e02184f082a3035c0ac819d07b20f7c1e683e90c0a04de2d98144822b088431982650d3101ce14281ee80a3042c2b340438cd2093c328401d80e60c14028801d037613ec19882f1087a0ee41d184f300861312049c187020d01ee03d810905be16b203dc1050206060408c85630ade182a028c093074a0cc40dd841f0d52003417880330ba615940c081490c2e055c1fe83f907ae0eec09b82f3020a041c084812b023216b402880d1019a137c26484a9022a19e2028c24507de01ec028413783761a82021c03305e6091404e821b009e0144115805d0232040c083826d019e032c099811702e2063c02140b5826e0d02049c07306021532039c51f0126003c1d28033045e0cc40dd83c900e607d41aa82f1065a107c10e832b07e60e741f682af055a090c0e0829301e21354089860d0302050c0a3834d063e02d2078c36504e101ce1d2809307920bfc005800f006612dc26981130c1a040c31381810656046403980f1048a054430743c9812600441d28331079210f426243c9806609141954093874a00cc04943a5803a14e2049c1bb0d15024604e83a501220f240c08093020e0aac2e5401d87a610e400e440b813a102a21cc3050a3d0f4e2e3802d0b8e003c1e98438898b13cc03784dc87a706ec00283d28873007417f8546803b007427f43d383ea0ffc1fa858285bf0f3c1e9855307d2182c31085628077) (ReplayFast.packedGroup 6 0x88e274805f0971086e0de81bb0435084e1c3805f08a1070e00b8452816706f4034853880db01b42498481063211aa036c06d08ce0c54234406d86360c5c23f40698412084c121806904be15a4100806d0446070c2a7854d06d6151a034c5690aae093c02180b305f60b3c30882f30bb201a212fc2090426090c111856904be0bb416d8461013a13a212fc24305320a5c0ea4201850e0a120e1c30b04020bf40e142238ad20a6c17682cf0be1084e0dc86ad046e147a104c1bb0a55079e10482ec824b166c09281d083ab01040ea41cf837609620d6c1bb037a149a0a3c1bd0a7101b60368301048501b6036834705f20d8416c81ac80db06f40dc81bb00da144c292830104be06f40dd806d0a4a06e428981cf04ca073c1a3806d037a06ec29281b90a2610b4266814704460a242c98225068e166c109837a839f01b40dd81b901fa144a0a3c1b90376144c180800305de0a6414d8297039e0d3c1e9841504560e140a3833b09f101b60f381b90c02147a034c06900da17f40d985f683cf079c16b82cf037a08a429c42438372147a0f3c1b90486079c159c51f04ef08dc13b4243853e079e0dc8243085a079c07e429f844a0acc1134223859e0b5c111407f80fe0dbc1ae426f840603f20c5c3ab031610d20bdc17702f601e20aac155084102461988090848706f428b423b8d560a7c1764065836e047401dc065007507c60de80310751072e0188245075d06a61b181a903e1063e1ea83e10d4d050e308824b0169032e07380ca812b041c11481810556025208dc31304e1030e0208688817f056c20140b5808215cc1e8861101571aac14f80a184a20bb204fc15b057d020e0508599048206042b84047858a1952020c041060a011c27f407383fe01ca03dc17b0cdd011e02083010a9a011c02082fd0a8d011e1e4814900f6010418082fd060a01bc05a80470c6e048404f84e9005e027424d8459017e090c26a84b90156017203dc0830a0e035c03d80c2817f00b4137408380820bf428280c30c3a0f941e683eb07ce154c1df815900820bf408d818f037a00cc2e98143039609fc03f8083017e03442c684b68397010417e82f30cfe12da0c7c04105fa150208dc15900820bf400e811b04fe14a4061814900820bf4179867f05ce12fc00482f48287010417e801d0a65046e061861d07ce0efc0ac8081013a050a061c3bb00820c04288819d02b20f841ec83cd031e035c21780410602046c0f981cb0406135c25d85b50185063e0208301003a14b208dc3c105e607bc13f808100fe027404180410602135c275811b0c3e14ec25d81bd079502ae1da820301560c6424c414380820bf400e818f0a51046e0208301003a0e9429640ab87ce0f3c0a185b30155017608c811b0242013402e823b06ca06da163c1bd0662107a137c10b09f9090e00482428083010428f40bf8b5a184c05f422f80c60b1c0d0805482c7058c06e41c7807e01e20e1c3430649069e11781c7038609bc0f98308815f052405740a3834e028a1bec1070c860472057c0db001202ba012c2eb00490b9e05382e68523002c1cc411182220a4217dc24f0acd0a2e0dd84dc84e3080c1ca41c580220712075c2fb01d509ae2d4827080d709ac00f806a814302842c8412585160aea050c22905aa028431780a3024a041a1a5c26b00cd0a1614282ec85a30e04169837c856f0ad411441ad835a0e5a078c2b701e10af615e83ee85670b44159824905d90c261a58429061110ce0a4810b0ac6003421944f18bba15da255c3e3046608dc32c86570451058e0b18161036d0fce13c81ee84cf099c2fa42c780c600ea09ac135058e09ac0e9437f8626032a150c30b04020bf419282a109e10b161268249098a0fcc0d5c63f03ad0396082837f058a162a034c05703560162012c20d004a022403480e500510b9e17384f509550b9e06a80d7097d0a2e17382eb051509de11982ec84bf18441e8857304be09da2bbc1bb05e115a61248568887b054c1a883bd087a0d4a21bc2370466093431f830f00e60bb21e9c2f305ee0d4a1e1c24b04490a360f7828d03d90e8e17e85768187002406143958cfe15ac0f6436f878610da0b5c3f1074605aa148c10d035a06da096c12d036a06cc31e427985ae0f4a103c2fd072a17b42c78291052e0b0c16b820705d904ae182812a84ef09e40e482b5044d053e1a3836f04ee053a2bbc5d10baa08042b545718b2a16bc2fc43ab86d60eac1fe442182de108408340cd862603321f9c1d303aa0974262438d8c661a5c12e86408677042c19d4389865e1542154c3f107e60e240ee42958a9a052427f425989f2052429641db8b1e080c2f7412f825e01a20bfc17f071906660dd81da80c30964030418d831a06460c381b682ff06640c8416d82fe0aa209ac2690269018614a816d00c115be18980cb019a104421d81a503f5094e1128253044d143e11c83e280a7014c083826d031113d628780db09e90b2e26281d481e30b2c14980f0884304140d2842081cf039407381b6840f097410381d28ad70b5c0e9825d07a515762b4855d081d15a611982248acf07ac2aec2bb045104d601e813486e301a42cf83708a8b0c0419541db800a0ffc0ed440f8616103a285c2f303ca074a0f4c2fd061608040f4822103a514260f48577044913f60068558818703542c480c289e7))) (q (q (ReplayFast.packedGroup 6 0x24e26a80c70a8d0196032811d012506ee12682b683730bcc34481ae836b004428f41af806e147a05fc0f7017d05d603a84ea818f00b40d74043836a176c29580430a9a13a401780410b02153c0ad8149018e05d425c8011040e147a0dac5470a56010c2748041036a1954008800d0492093428f823d09a906d601781af81ee098a0d6c5b302a906a60ae80ea834b17942bb41258292049409483e90409068e0ab80ea815f02bc1eb81288317087c1cd812e8007000c0c541938006131a0bfc003075505d600185c882e7000c12a416d80060b820b4c003066d0586001830680a3000c028415f80060f120aac0030ab1051e0018684827b000c20b413b80060e9a09cc0030ba504c600181e0825f000c1d041298006107a092c00308350416001832c81f7000c17840f980060ff207bc00307510016001800481d7000c2b0402381ee008a06cc0030b45005e1fb801707fd035e33f820303da01042b540c7800613ca060c0030ac901a60348584814b0e3432f407382a60d4407e843f00d100860a9835101fa0084034406d860a0d140a9827d01d610f2035c20f01f901a613e81c70845019e001855e8097056c16f8150808b07dc0e2401b8006185a00cc20d03cd000e0018146802f0f341d686a6802b0c041398572800706ec295804b0cd2090c2b48003002a030c0334015809608941268003002a090c06180170af20294092401781f2090c00b85d1000615a40618104802f012c09e82428007090c02581db00da142c001812f0aa90056025824302be090c00c831302aa030c0338015018e15bc09883270972005c221854701b613fa00bc4d500be13a200ac24300320c4c0aa80c300ce011403481a9002e104c00a8473088a1a5c2e8846f09d212e402f82a509b20d6423840198486012c1f180450032069409481b502d10066121801700320bcc18586890ad203ec0338463088a04ec06b805f0992036426940158486005c00180c30832118c22b84b9002a006c222834b08d901161878073003301ac06080f90486155402585e9003206940948569020a043c022401980d6005c22280c108c603e41218555009617a406b8019002a11b422b8173087d035e25484b701ae129a07cc24300960f8a060c2430096000c060406b8486012c097800302e201ac09c806d0cbe03e2097c2430186090c0aa812f0b3e10ec31441558492175a039c30f048601cc06181610096089411383e30c6e15a42a2824d05820554063812f05da1554355823080d3012c112824902da01a40258243084601b42e880c3020a1a5c0ff829e82db012c112824d0492131412140a1849602820afc1db00da04f6126824903c613140e8413b89be129406c84e6818301b41f1822703d203ea00bc243002e082203fc25303a5005e02081bd0a72005c03f82c50d3101fe00b807f027604f41b681fd009601b42a383e30d12030209ec04b037a079411285388277012c059c04103a501b62c782f30cfd005e03f85470166012c00180170b1e080c2c6830106ea01b200bc119016606f400b85390096089a00bc00300fe151c0de813b00da05b429c804b0cbe000c1bf807f0a8e030c28384b901b2119c22a80170c52110a09dc04b03fa010412f40b3837a14e4025822504c201fe2f4804b828e090c059807f0412012c0e481ea824b135427482230249012e104807f016607ac101813d05ca0b24119840f067e08e411482d305aa0ad416e862d0ce2057c0ba813b06ae0c3c2848345009613bc1c384ea809705fc0258449088e113c15c829304ae086a025c1bb00961224242825b05720a4c141413b827613a20bac4510446135209dc17f027612140258448827705fc15c829302e9012e025845b08be0ae4149813a82ff112c243804b08b905d60bf8175091105fe0bf813b089d05fe025845f02eb153c09d848706b60d6423c8175091504ee12b813a82bf125c2478491091a125422982930572096c10d413d8c7e07aa09dc2cd043502ce0dd80b30a55049604e8440816709340dc807f01661a5c31f851e816709340dc82b30372147c17480b306ee093c126825d00fe08e431f85d1024a019c082841504e60e2c25c854d09aa084c274412583aa0a8c2c68631081904162a380c181f6019c25c850709aa13a402f80d9088502ce03f82210486093431f8277046e075421b81ef04e60bdc2a8841d072e06bc0d1839080ff06e428f8233046e01fc2cd866680ff000c0de81d5052e0734161827900fe049411c81ad0c66080429b85030a7a057c19f806d02ea11ec23b831908c901fe0ea82c3052e0bb416c81cd04f20aec1158003016609fc09d8633040e0c2c193820106520cf409e83690aba06f4177853f0a0612d429e815f00fe0d7408280c108620de419c413b837a06ec09282390a4904960ea82c3039a09e415d8229047d0416226801708f903060e184828007090c0a38003095615a409d8041018208941148115057a0aec15085d901f503061218003028e010416240038486051c25581bb051e090c0a380d109f2000c08284cd0866030429685930a5104160c982390c22049411340c1837610bc21983cf0a5a154c180832b033a1402001c1bb09f20a3c0598531048603440018181020a041c0848119015a0f3c2a980c10a0210242a281210a5a05fc0fd8387039e11d212fc2bb03ad) (ReplayFast.packedGroup 6 0x7403f822b0972014426a401f89d2007c00981ad00560ec41fa83ff0a7212e428f824503ee0a440228199043208b4078818a8057153407e81f3039614e200fc4e90026154401c830d0762007c0498547097200ac26a4039876e0fac0d683b10072011c027801e80ab165c28f404f8c8a153200fc547076e10942cb80d9095e07e406d831d003d011e216829480770914158403982aa0ab40c9401389fe004c295402981ee00a2009c4e9035e00e4009853880570024015810b003d00e6189803b01ae00e40068009008d00e60618039009a00bc06c404d865e136a023c0c3094500e6015810b008e017c09c812f07aa0fac1d98427015a00e406880cd06fe055c08c8145011a0132023c04f06020c4c023404f809e0c4c09284c0809f0cbc261403b807613e404d804f0111014e0208168809f0c4c0208569022a093402d823b035500ee29581af00820c4c2bf80130746046c01d84b50a7614dc12380ae807715a432a801703fe016a001c5230006147200fc1c30b7d004627f8123003e1664081826d030e00ec03a801102120604047824700aa013c08780ab00de018c2a640118022014a037c06f029d01d62cc8181019e01d412381a90a9d00ee117803b022d027e198854281070cc4293403b823e00ea029c009095900d60fb80350521007e18f8053012213fc00f85510306027c2a881830122020c094801107da17e429140838246166408181810212023a029c0830a55007e2a880530122060c00f809f8622068c2d8401f8aa2060c029809109fe048c0b2830d0b3209b40608189036206cc31c81a1020218d400f80fd0a99026e01b84f680a7050c029408f820a03ac1e68157068202b2041c083019e153a045c1f909e1022600984fa810f190c1af8107030e032a040c38301c901f60ae840a80eb050c02ac123020618a4136805500b2045c128812d01460322029c1230b3218a402a80590342014a005c1f700160aa2009c4ff0066004c00480608027085c00984b880c30cc406c402987d619ec0aa40138a72004c0d7833104060294182807d0a0e025c0334013835e018403a81af00c206fc009802909fe15440c180c1011101d603a80298052141a03dc331018d01d6199855080e301ec045406d82b6019e03385f3003501ae05c8133017501960a5836680c30c4c06b405b80820fca02bc02100d9012e0208126804300841de4023814e008a021c303087900f60ae815e805313fc011c015004600a429b804302b20182014c04300520024006801100ea12e428f84d50082190c032808707f605dc0be854d068e00f2021c02301d2151a01ec27d06a5008e014803d001a002425c802309a900f601e8033026203dc2a983eb013e01c201ec04100520054021865b0a7a056c02583a30a4a100c15783f107820a042ca81df010209040f9809b0166075402b8269058600f411f404b82b602d420183f107820a042ca80810482026c02d8119080e0e7c1ef808f07d20edc2e680110a35010e02080150cb614f400a80410cb6010c03584b50012012a021c01502b60abc08480b10a2e12d400880428163056c20180150052145c00880f7005a02c205ac0d50a2d012e29e804b096902c601184d080c7052405840238c86018c0328087004502ae321819106f90286008800d099500a600a80290a72151c0ce83ad058d022625c851f04de1532014c015011200a405580a10022002427080d30949028605580330052001405040ab89ca00a60148245016a01c6020865b0a9d00a605580090022145c25a820f0bda03f403881590a7600a430e80d10ad902ae01781728113005408e8089015604fc0198139027502ae00a811d011202ac09fc3a30a3d02ae28a80ab096104ee1f583e10082196c04f852e8113022401b84e2811300dc00880330111047606a85190746149a06ac0370a49034e10782fd01fa13ac19881490036056c32d84ec816b02740cb40ab802a0bf4103820f0cb6149407e852f04b2056c198801a8153004428c406186620182050c2c709c902560b580fa81130cc40a381ad03e20fd4215852d07c20fac1a3809f0a5e069c2e7851280fb0c3c1384015802a13fa030c01b0152019a021c0d502a100d631283ae802f06ec13b829e802b071401a804f0086018403e8089002a147c11c861104ea09040e881f3002d005625684b7002a01d425d40898c86013c175804100ca02d40a7851d00ea148203ec0ab0a3d01860de8547031e013c25c82110112187a027c04f044a08a415a8234809f094405082350d5900d60e28043006a0044030807d009e139a03ec0350002056404e81b504721844113824105560f7408c810703020e72030c0350022047428f404f89c2024c2168174806b13a401a802f076e04c409783eb076a0efc1e38159013a04ec0b6807d01a6046408380950302090409f83af00c2013a00bc01703b9071626a802d001a05ca0d6c0f707d605240d68562838703dc1ea418f802207dc154818e837b00441a6404b81aa012a0dcc02d02e505a611c825307a102c635280b0815708e417e80aa823b08e4308822705fa1a1a063c15902d102ae1e182270d5a074c15a820b05d9024e04982f30ab615cc30886910155024e179855b0472094a021c0430a560c2c18782f30372024c008800d0012132c25085d904060b140f5862b0451)) (q (ReplayFast.packedGroup 5 0x15bc068800f03e600942a740298a1a038c2a540018082186c0004027808217142d48162802304ac00880fd054e01c200cc3f90031001e003808a8007001c0014025800e05fa00dc0070035008e2e280dc803f08542fd828c803b0dcc15286968033001c07c4017800e03ea00ac007018d004e0038354801f029400440078082001c00483890af60032003c507048e001c00a838880030384020804b017200040b78123019100362d48661030a0642005c4bb027a12f2003c0070a3e0104200804100160584026800f0371002e00580370031002e00580070a26056410e840302821332005c07b0016044c09b400b8032002c0fa84d50a72056400782a90805002e0058159043a100c0a084d2801714ac00682ff0b8a007c0db865d030e100400b8107023200642a7815b018a0f841ef83e90016004c0a084a08033001c28f401785fe197400b824700d9005e04f81608027178c07a4007803a008c27f801d060a001c00980170051004e13a85fe800f00741828025003200942878027002612cc29a84cf000e00b405f4025804e0c140154013817a007401280128057020c0b04027803a008c05e8027004a13fa013c01d004613fc0ec80bd060a1714013828f02ce00a41f1819f0afa099c04b802b0a9e0a0424f8335093900ae05e8097060a019a013c01d017a004e1a4865d0052004c0134029860a091c0b04025868e009413e802100850066329801905c60ad42e280ed064606da00cc3050031004e18286530b8a03b41f1819f0afa004c0c682d0804f015c1a4830507c6067c2558233007e009c208806b02fa05c40bd809907261312013c14b004e02dc09680fe804f0434088818d0329009607e83210779007e08680ef016d00761c480c68033004c32f81d704f60062009c23704660064165401182a601a2000c1790001003607980648013004400040058b8212da000c4ff09d200140da8027003e00140048013001a0004012809109aa007404883110a7e03ec0c1809d077203ac02e85ba803b007404a402780260024002801f004e02840148311010d00a605483310a9e0a040d24027803e004c020864b004b010412380fb012a0f0403e853c803f00140da8005001a014c26a400589d2001400f80310a71007e12380d8800b007c009802f000a00a406c8389052a19142a34005800a015200fc01f0066018200fc4e9003e014c29c401f80120094009802f000a0ffc06c82470712007403f8233046e09dc1b882b504520c8c1ed8241010207740c281f301ce009a004c01f001212e200fc0490026007c01584e90762101401d85388057004c274802b097200d428f402b80a6) (q (ReplayFast.packedGroup 3 0x9ac31c8121001a00042a7859503be09040f981d303aa08ac03b80bb0aea042409a800b00b207e40e0828b09a5003e0108072800b002400280078622009a002c0030a560024000854f000a0a04009800709590016001800901c614742a485290002006414080130009000e00480030626009a001c3130012000c01b800f0a45000e020800901c6004400e80370a42057400185f30035007602080090872004418980e3003e0ba4335814d003a008c020815300f20d4c042819b068e0e3a011c43f053a1a5a008c0090626003e0088009001e0c4c0ab80410045003e004856f01be02f4007800d02be00a2007c54d0012) (ReplayFast.packedGroup 1 0x150a0e00240038003008215ec00680010a5e00f429840018012001c0718005008215ec007801707e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12029 : (runProg 5 (evenMask 217) (s12029,get4 s12029 0) p12029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h41 h50 h51 h55 h57 h69 h73 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6637 u41 41) u55 55) u105 105) u119 119)
  have u80 := (R (R (R (R Z6638 u41 41) u55 55) u105 105) u119 119)
  have u64 := (R (R (R (R Z6639 u41 41) u55 55) u105 105) u119 119)
  have u128 := (R (R (R (R Z6640 u41 41) u55 55) u105 105) u119 119)
  have u13 := (R (R (R (R (R Z7470 u41 41) u55 55) u77 77) u105 105) u119 119)
  have u25 := (R (R (R (R (R Z7714 u41 41) u55 55) u89 89) u105 105) u119 119)
  have u54 := (R (R (R (R (R Z7823 u41 41) u55 55) u105 105) u118 118) u119 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have good : Claims4 f s12029 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1847,Z3665,(R u1 Z4 1)⟩,⟨(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 Z2209 11),Z4579,(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨Z1041,(R u113 Z2556 113),(R (R Z7598 u41 41) u105 105),Z1041⟩,⟨Z1466,(R Z3156 u117 117),Z1466,Z1466⟩⟩,⟨⟨Z187,Z1899,Z3793,Z187⟩,⟨(R (R (R Z772 u75 75) u77 77) u80 80),(R u112 Z2280 112),(R (R Z6724 u41 41) u105 105),(R (R (R Z772 u75 75) u77 77) u80 80)⟩,⟨(R u85 Z1185 85),Z2664,(R (R Z7751 u41 41) u105 105),(R u85 Z1185 85)⟩,⟨(R u96 Z1601 96),Z3321,(R u96 Z1601 96),(R u96 Z1601 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1977,Z3983,(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2378 112),(R (R Z6878 u55 55) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R (R Z2888 u118 118) u119 119) u128 128),(R (R Z7804 u55 55) u119 119),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z1733 u50 50),Z3428,(R Z1733 u50 50),(R Z1733 u50 50)⟩⟩,⟨⟨(R Z379 u16 16),(R u112 Z2064 112),Z4243,(R Z379 u16 16)⟩,⟨Z1018,(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R Z7130 u41 41) u105 105),Z1018⟩,⟨Z1395,Z3042,Z1395,Z1395⟩,⟨(R (R Z1791 u3 3) u51 51),Z3505,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1857,Z3708,(R u1 Z38 1)⟩,⟨(R u74 Z606 74),(R Z2236 u105 105),Z4635,(R u74 Z606 74)⟩,⟨Z1095,(R u113 Z2603 113),(R (R Z7615 u41 41) u105 105),Z1095⟩,⟨(R (R Z1515 u77 77) u89 89),Z3190,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R Z1923 u69 69) u97 97) u117 117),Z3813,(R (R Z191 u66 66) u67 67)⟩,⟨Z897,(R u112 Z2287 112),(R (R Z6811 u41 41) u105 105),Z897⟩,⟨(R Z1199 u119 119),Z2678,(R (R Z7776 u41 41) u105 105),(R Z1199 u119 119)⟩,⟨(R u96 Z1605 96),Z3326,(R u96 Z1605 96),(R u96 Z1605 96)⟩⟩,⟨⟨Z300,Z2004,Z4023,Z300⟩,⟨(R (R Z983 u67 67) u81 81),Z2401,(R (R Z6964 u41 41) u105 105),(R (R Z983 u67 67) u81 81)⟩,⟨(R u25 Z1316 25),(R u113 Z2930 113),(R (R Z7821 u41 41) u105 105),(R u25 Z1316 25)⟩,⟨Z1749,Z3446,Z1749,Z1749⟩⟩,⟨⟨(R Z403 u80 80),(R u112 Z2071 112),Z4299,(R Z403 u80 80)⟩,⟨Z1024,(R u112 Z2477 112),(R (R (R (R Z7154 u41 41) u55 55) u105 105) u119 119),Z1024⟩,⟨(R Z1411 u75 75),Z3052,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z1812 u97 97),Z3559,(R Z1812 u97 97),(R Z1812 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1864,Z3759,(R u1 Z45 1)⟩,⟨(R u13 (R Z639 u9 9) 13),(R (R Z2241 u75 75) u105 105),Z4691,(R u13 (R Z639 u9 9) 13)⟩,⟨(R u85 Z1126 85),(R u113 Z2616 113),(R (R Z7627 u55 55) u119 119),(R u85 Z1126 85)⟩,⟨(R u96 Z1549 96),(R (R Z3210 u118 118) u128 128),(R u96 Z1549 96),(R u96 Z1549 96)⟩⟩,⟨⟨(R u1 Z207 1),(R u54 Z1943 54),Z3853,(R u1 Z207 1)⟩,⟨(R (R Z908 u17 17) u50 50),(R u13 Z2315 13),(R (R Z6849 u41 41) u105 105),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1236 96),(R u54 (R u49 Z2687 49) 54),(R (R Z7781 u41 41) u105 105),(R u96 Z1236 96)⟩,⟨(R u96 Z1644 96),Z3351,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R Z326 u3 3),Z2018,Z4043,(R Z326 u3 3)⟩,⟨Z989,(R u112 Z2429 112),(R (R Z7009 u41 41) u105 105),Z989⟩,⟨(R u74 Z1350 74),Z2995,(R (R (R (R Z7829 u41 41) u55 55) u105 105) u119 119),(R u74 Z1350 74)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3491,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),(R (R Z2159 u10 10) u41 41),Z4411,(R u74 (R u73 Z489 73) 74)⟩,⟨Z1029,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7159 u55 55) u119 119),Z1029⟩,⟨(R u96 Z1444 96),(R Z3101 u128 128),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3632,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z160,Z1874,Z3769,Z160⟩,⟨(R (R Z721 u77 77) u80 80),(R u112 Z2273 112),Z5237,(R (R Z721 u77 77) u80 80)⟩,⟨Z1148,Z2647,(R (R Z7744 u55 55) u119 119),Z1148⟩,⟨(R u96 Z1560 96),Z3317,(R u96 Z1560 96),(R u96 Z1560 96)⟩⟩,⟨⟨Z268,Z1957,Z3866,Z268⟩,⟨(R (R Z933 u66 66) u81 81),(R u48 Z2360 48),(R (R (R (R Z6865 u41 41) u55 55) u105 105) u119 119),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1244 96),(R u54 (R Z2755 u50 50) 54),(R (R (R (R Z7799 u41 41) u55 55) u105 105) u119 119),(R u96 Z1244 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3388,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u48 Z2048 48),Z4203,(R (R Z349 u67 67) u69 69)⟩,⟨Z999,(R u112 Z2433 112),(R (R Z7020 u41 41) u105 105),Z999⟩,⟨(R u25 (R u11 Z1374 11) 25),Z3005,(R u25 (R u11 Z1374 11) 25),(R u25 (R u11 Z1374 11) 25)⟩,⟨Z1765,Z3498,Z1765,Z1765⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z2179,Z4483,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1036,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z7532 u41 41) u105 105),Z1036⟩,⟨(R u96 Z1451 96),Z3108,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z1828,Z3644,Z1828,Z1828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1848,Z3668,(R u1 Z7 1)⟩,⟨Z565,(R Z2210 u41 41),Z4587,Z565⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u113 Z2557 113),(R (R Z7605 u41 41) u105 105),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u25 (R u13 Z1485 13) 25),(R Z3157 u117 117),(R u25 (R u13 Z1485 13) 25),(R u25 (R u13 Z1485 13) 25)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z1919 u69 69) u97 97),Z3794,(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z773 u75 75) u77 77) u80 80),(R u112 Z2281 112),(R (R Z6727 u55 55) u119 119),(R (R (R Z773 u75 75) u77 77) u80 80)⟩,⟨(R u85 Z1186 85),Z2670,(R (R Z7752 u41 41) u105 105),(R u85 Z1186 85)⟩,⟨(R u96 Z1602 96),Z3322,(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1978,Z3987,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2385 112),(R (R Z6880 u55 55) u119 119),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R (R Z2890 u118 118) u119 119) u128 128),(R (R Z7813 u55 55) u119 119),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z1735 u50 50),Z3430,(R Z1735 u50 50),(R Z1735 u50 50)⟩⟩,⟨⟨Z380,(R u112 Z2065 112),Z4259,Z380⟩,⟨Z1019,(R u112 Z2472 112),(R (R Z7138 u41 41) u105 105),Z1019⟩,⟨Z1404,Z3044,Z1404,Z1404⟩,⟨Z1796,Z3506,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1858,Z3716,(R u1 Z39 1)⟩,⟨(R (R Z616 u75 75) u80 80),(R (R Z2237 u75 75) u105 105),Z4639,(R (R Z616 u75 75) u80 80)⟩,⟨(R u54 Z1114 54),(R u113 Z2604 113),(R (R Z7616 u41 41) u105 105),(R u54 Z1114 54)⟩,⟨(R u96 Z1546 96),(R (R Z3205 u118 118) u128 128),(R u96 Z1546 96),(R u96 Z1546 96)⟩⟩,⟨⟨(R u1 Z195 1),Z1924,Z3817,(R u1 Z195 1)⟩,⟨(R (R Z905 u17 17) u50 50),Z2295,(R (R Z6814 u55 55) u119 119),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1229 96),Z2679,(R (R (R (R Z7778 u41 41) u55 55) u105 105) u119 119),(R u96 Z1229 96)⟩,⟨(R u96 Z1606 96),Z3327,(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨Z309,Z2007,Z4027,Z309⟩,⟨(R (R Z985 u67 67) u81 81),(R u48 Z2402 48),(R (R Z6994 u41 41) u105 105),(R (R Z985 u67 67) u81 81)⟩,⟨(R u74 Z1347 74),Z2946,(R (R Z7822 u41 41) u105 105),(R u74 Z1347 74)⟩,⟨Z1750,Z3447,Z1750,Z1750⟩⟩,⟨⟨(R Z404 u80 80),(R u112 Z2074 112),Z4303,(R Z404 u80 80)⟩,⟨Z1025,(R u112 Z2481 112),(R (R Z7155 u41 41) u105 105),Z1025⟩,⟨(R (R Z1412 u75 75) u89 89),Z3054,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3560,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z141,Z1865,Z3761,Z141⟩,⟨(R u13 (R Z640 u9 9) 13),(R u48 Z2243 48),Z4711,(R u13 (R Z640 u9 9) 13)⟩,⟨(R u85 Z1127 85),(R u113 Z2617 113),(R (R Z7734 u41 41) u105 105),(R u85 Z1127 85)⟩,⟨(R u96 Z1556 96),Z3249,(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),Z1951,Z3854,(R u13 (R u1 Z212 1) 13)⟩,⟨Z922,Z2329,(R (R Z6852 u55 55) u119 119),Z922⟩,⟨(R u96 Z1238 96),(R u49 Z2698 49),(R (R Z7783 u55 55) u119 119),(R u96 Z1238 96)⟩,⟨(R u96 Z1645 96),Z3375,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨Z346,Z2025,Z4047,Z346⟩,⟨Z990,(R u112 Z2430 112),(R (R Z7016 u41 41) u105 105),Z990⟩,⟨(R u74 Z1353 74),Z2996,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3493,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z2176,Z4419,(R u74 (R u73 Z491 73) 74)⟩,⟨Z1030,(R u113 Z2506 113),(R (R Z7494 u41 41) u105 105),Z1030⟩,⟨(R u96 Z1445 96),(R Z3103 u128 128),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z1818,Z3639,Z1818,Z1818⟩⟩⟩,⟨⟨⟨Z161,Z1894,Z3771,Z161⟩,⟨Z724,(R u112 Z2274 112),Z5243,Z724⟩,⟨(R u85 Z1175 85),Z2648,Z7745,(R u85 Z1175 85)⟩,⟨(R u96 Z1561 96),Z3318,(R u96 Z1561 96),(R u96 Z1561 96)⟩⟩,⟨⟨Z270,Z1959,Z3868,Z270⟩,⟨(R (R Z934 u66 66) u81 81),(R u112 Z2375 112),(R (R Z6866 u41 41) u105 105),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1245 96),(R u54 (R Z2759 u50 50) 54),(R (R Z7800 u41 41) u105 105),(R u96 Z1245 96)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3390,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u48 Z2050 48),Z4227,(R (R Z352 u67 67) u69 69)⟩,⟨Z1005,(R u112 Z2434 112),(R (R Z7033 u55 55) u119 119),Z1005⟩,⟨(R u25 Z1375 25),Z3018,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R Z1787 u3 3),Z3500,(R Z1787 u3 3),(R Z1787 u3 3)⟩⟩,⟨⟨(R u11 Z531 11),(R u74 Z2180 74),Z4499,(R u11 Z531 11)⟩,⟨Z1038,(R u113 Z2550 113),(R (R Z7539 u41 41) u105 105),Z1038⟩,⟨(R u96 Z1456 96),(R Z3152 u117 117),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z1834,Z3647,Z1834,Z1834⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z1854,Z3670,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R (R Z591 u10 10) u16 16),Z2223,Z4623,(R (R Z591 u10 10) u16 16)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u113 Z2558 113),(R (R Z7612 u41 41) u105 105),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1501 85),Z3158,(R u85 Z1501 85),(R u85 Z1501 85)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z1920 u69 69) u97 97) u117 117),Z3799,(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z774 u77 77) u80 80),(R u112 Z2285 112),(R (R Z6741 u41 41) u105 105),(R (R Z774 u77 77) u80 80)⟩,⟨(R u85 Z1188 85),Z2675,(R (R Z7769 u41 41) u105 105),(R u85 Z1188 85)⟩,⟨(R u96 Z1603 96),Z3323,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1990,Z3995,(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2388 112),(R (R Z6894 u41 41) u105 105),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u113 Z2921 113),(R (R Z7814 u55 55) u119 119),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z1736 u50 50),Z3434,(R Z1736 u50 50),(R Z1736 u50 50)⟩⟩,⟨⟨Z385,(R u112 Z2067 112),Z4267,Z385⟩,⟨Z1021,(R u112 Z2473 112),(R (R Z7145 u41 41) u105 105),Z1021⟩,⟨(R (R Z1409 u75 75) u89 89),Z3048,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z1797,Z3553,Z1797,Z1797⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1859,Z3756,(R u1 Z41 1)⟩,⟨(R u13 Z621 13),(R (R Z2238 u75 75) u105 105),Z4647,(R u13 Z621 13)⟩,⟨(R u85 Z1122 85),(R u113 Z2605 113),(R (R Z7617 u41 41) u105 105),(R u85 Z1122 85)⟩,⟨(R u96 Z1547 96),(R (R Z3206 u118 118) u128 128),(R u96 Z1547 96),(R u96 Z1547 96)⟩⟩,⟨⟨(R u13 (R u1 Z199 1) 13),Z1925,Z3823,(R u13 (R u1 Z199 1) 13)⟩,⟨(R (R Z906 u17 17) u50 50),(R u13 Z2304 13),(R (R Z6841 u41 41) u105 105),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1232 96),Z2680,(R (R Z7779 u41 41) u105 105),(R u96 Z1232 96)⟩,⟨(R u96 Z1607 96),Z3328,(R u96 Z1607 96),(R u96 Z1607 96)⟩⟩,⟨⟨(R Z321 u3 3),Z2014,Z4031,(R Z321 u3 3)⟩,⟨(R (R Z986 u67 67) u81 81),(R u48 Z2409 48),(R (R Z7002 u41 41) u105 105),(R (R Z986 u67 67) u81 81)⟩,⟨Z1348,Z2962,(R (R (R (R Z7827 u41 41) u55 55) u105 105) u119 119),Z1348⟩,⟨Z1755,Z3488,Z1755,Z1755⟩⟩,⟨⟨(R Z405 u80 80),(R u112 Z2076 112),Z4383,(R Z405 u80 80)⟩,⟨Z1027,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7156 u41 41) u105 105),Z1027⟩,⟨(R u32 Z1425 32),Z3080,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3561,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z158,Z1870,Z3765,Z158⟩,⟨(R u13 (R Z644 u9 9) 13),(R u48 Z2260 48),Z4719,(R u13 (R Z644 u9 9) 13)⟩,⟨(R u85 Z1129 85),Z2645,(R (R Z7737 u55 55) u119 119),(R u85 Z1129 85)⟩,⟨(R u96 Z1558 96),(R Z3260 u128 128),(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩,⟨⟨Z247,Z1954,Z3855,Z247⟩,⟨(R (R Z930 u66 66) u81 81),Z2335,(R (R Z6856 u41 41) u105 105),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1241 96),(R u54 Z2736 54),(R (R Z7792 u55 55) u119 119),(R u96 Z1241 96)⟩,⟨(R u96 Z1652 96),Z3384,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z2028 u119 119),Z4059,(R (R Z347 u67 67) u69 69)⟩,⟨Z992,(R u112 Z2431 112),(R (R (R (R Z7018 u41 41) u55 55) u105 105) u119 119),Z992⟩,⟨(R Z1355 u89 89),Z2998,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3495,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),(R u74 Z2177 74),Z4463,(R u74 (R u73 Z492 73) 74)⟩,⟨Z1031,(R u113 Z2508 113),(R (R Z7497 u55 55) u119 119),Z1031⟩,⟨(R u96 Z1446 96),(R Z3104 u128 128),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z1821,Z3641,Z1821,Z1821⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1896,Z3773,(R Z164 u3 3)⟩,⟨(R u13 (R u11 Z735 11) 13),(R u112 Z2275 112),Z5694,(R u13 (R u11 Z735 11) 13)⟩,⟨(R u85 Z1177 85),(R (R Z2651 u50 50) u51 51),(R (R Z7748 u41 41) u105 105),(R u85 Z1177 85)⟩,⟨(R u96 Z1599 96),Z3319,(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨Z289,Z1968,Z3875,Z289⟩,⟨Z936,(R u112 Z2376 112),(R (R Z6868 u41 41) u105 105),Z936⟩,⟨(R u96 Z1247 96),Z2840,(R (R Z7801 u41 41) u105 105),(R u96 Z1247 96)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3394,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨Z353,(R u112 Z2058 112),Z4231,Z353⟩,⟨Z1016,(R u112 Z2435 112),(R (R Z7088 u41 41) u105 105),Z1016⟩,⟨(R u25 (R u11 Z1376 11) 25),(R (R Z3023 u51 51) u57 57),(R u25 (R u11 Z1376 11) 25),(R u25 (R u11 Z1376 11) 25)⟩,⟨(R (R Z1788 u3 3) u51 51),Z3501,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),(R u74 Z2182 74),Z4571,(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨Z1039,(R u113 Z2551 113),(R (R Z7546 u41 41) u105 105),Z1039⟩,⟨(R u96 Z1457 96),(R Z3153 u117 117),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z1845,Z3649,Z1845,Z1845⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1856,Z3684,(R u1 Z36 1)⟩,⟨(R u74 Z605 74),Z2232,Z4627,(R u74 Z605 74)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z2574 u118 118),(R (R (R (R Z7614 u41 41) u55 55) u105 105) u119 119),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1507 85),(R u54 Z3163 54),(R u85 Z1507 85),(R u85 Z1507 85)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z1922 u69 69) u97 97) u117 117),Z3810,(R (R Z190 u66 66) u67 67)⟩,⟨Z883,(R u112 Z2286 112),(R (R Z6799 u41 41) u105 105),Z883⟩,⟨Z1191,Z2677,(R (R Z7772 u55 55) u119 119),Z1191⟩,⟨(R u96 Z1604 96),Z3325,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1998 u55 55),Z4019,(R (R Z298 u66 66) u69 69)⟩,⟨Z967,(R u112 Z2389 112),(R (R Z6897 u55 55) u119 119),Z967⟩,⟨Z1307,(R u113 Z2924 113),(R (R (R (R Z7819 u41 41) u55 55) u105 105) u119 119),Z1307⟩,⟨(R Z1737 u50 50),Z3445,(R Z1737 u50 50),(R Z1737 u50 50)⟩⟩,⟨⟨(R Z401 u80 80),(R u112 Z2070 112),Z4275,(R Z401 u80 80)⟩,⟨Z1023,(R u112 Z2474 112),(R (R Z7152 u41 41) u105 105),Z1023⟩,⟨(R (R Z1410 u75 75) u89 89),Z3050,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z1799,Z3555,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1860,Z3758,(R u1 Z42 1)⟩,⟨(R u13 Z632 13),(R (R Z2239 u75 75) u105 105),Z4671,(R u13 Z632 13)⟩,⟨(R u85 Z1124 85),(R u113 Z2615 113),(R (R Z7619 u55 55) u119 119),(R u85 Z1124 85)⟩,⟨(R u96 Z1548 96),(R (R Z3208 u118 118) u128 128),(R u96 Z1548 96),(R u96 Z1548 96)⟩⟩,⟨⟨(R u13 (R u1 Z205 1) 13),(R u54 Z1930 54),Z3830,(R u13 (R u1 Z205 1) 13)⟩,⟨(R (R Z907 u17 17) u50 50),(R u13 Z2310 13),(R (R Z6844 u55 55) u119 119),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1235 96),(R u54 (R u49 Z2686 49) 54),(R (R Z7780 u41 41) u105 105),(R u96 Z1235 96)⟩,⟨(R u96 Z1643 96),Z3333,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R Z322 u3 3),Z2016,Z4035,(R Z322 u3 3)⟩,⟨(R (R Z988 u67 67) u81 81),(R u112 Z2428 112),(R (R Z7005 u55 55) u119 119),(R (R Z988 u67 67) u81 81)⟩,⟨(R u74 Z1349 74),Z2993,(R (R (R (R Z7828 u41 41) u55 55) u105 105) u119 119),(R u74 Z1349 74)⟩,⟨(R Z1759 u97 97),Z3489,(R Z1759 u97 97),(R Z1759 u97 97)⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z2136,Z4399,(R u74 (R u73 Z486 73) 74)⟩,⟨Z1028,(R u49 Z2500 49),(R (R Z7157 u41 41) u105 105),Z1028⟩,⟨(R u96 Z1440 96),Z3094,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3613,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨Z159,Z1871,Z3767,Z159⟩,⟨(R u74 Z714 74),(R u112 Z2269 112),Z4731,(R u74 Z714 74)⟩,⟨(R Z1147 u118 118),Z2646,(R (R Z7741 u41 41) u105 105),(R Z1147 u118 118)⟩,⟨(R u96 Z1559 96),(R (R Z3262 u119 119) u128 128),(R u96 Z1559 96),(R u96 Z1559 96)⟩⟩,⟨⟨Z261,Z1955,Z3857,Z261⟩,⟨(R (R Z932 u66 66) u81 81),(R u48 Z2349 48),(R (R Z6863 u41 41) u105 105),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1242 96),(R u54 Z2738 54),(R (R Z7797 u41 41) u105 105),(R u96 Z1242 96)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3385,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u48 Z2038 48),Z4067,(R (R Z348 u67 67) u69 69)⟩,⟨Z993,(R u112 Z2432 112),(R (R Z7019 u41 41) u105 105),Z993⟩,⟨Z1360,Z2999,Z1360,Z1360⟩,⟨(R (R Z1763 u66 66) u97 97),Z3496,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),(R u74 Z2178 74),Z4475,(R u74 (R u73 Z495 73) 74)⟩,⟨Z1035,(R u113 Z2512 113),(R (R Z7524 u41 41) u105 105),Z1035⟩,⟨(R u96 Z1450 96),Z3105,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z1822,Z3642,Z1822,Z1822⟩⟩⟩,⟨⟨⟨Z186,Z1897,Z3774,Z186⟩,⟨(R (R (R Z771 u75 75) u77 77) u80 80),(R u112 Z2279 112),Z5696,(R (R (R Z771 u75 75) u77 77) u80 80)⟩,⟨Z1180,(R (R Z2652 u50 50) u51 51),(R (R (R (R Z7750 u41 41) u55 55) u105 105) u119 119),Z1180⟩,⟨(R u96 Z1600 96),Z3320,(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨Z293,(R Z1974 u118 118),Z3881,Z293⟩,⟨(R (R Z958 u17 17) u51 51),(R u112 Z2377 112),(R (R Z6870 u55 55) u119 119),(R (R Z958 u17 17) u51 51)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R (R (R Z2887 u118 118) u119 119) u128 128),(R (R Z7802 u41 41) u105 105),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z1712,Z3424,Z1712,Z1712⟩⟩,⟨⟨Z354,(R u112 Z2061 112),Z4239,Z354⟩,⟨Z1017,(R u112 Z2436 112),(R (R Z7100 u41 41) u105 105),Z1017⟩,⟨(R u11 Z1380 11),Z3035,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R (R Z1789 u3 3) u51 51),Z3503,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z2189,Z4575,(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨Z1040,(R u113 Z2552 113),(R (R (R (R Z7548 u41 41) u55 55) u105 105) u119 119),Z1040⟩,⟨(R u96 Z1458 96),(R Z3155 u117 117),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z1846,Z3651,Z1846,Z1846⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12029 ok12029)
