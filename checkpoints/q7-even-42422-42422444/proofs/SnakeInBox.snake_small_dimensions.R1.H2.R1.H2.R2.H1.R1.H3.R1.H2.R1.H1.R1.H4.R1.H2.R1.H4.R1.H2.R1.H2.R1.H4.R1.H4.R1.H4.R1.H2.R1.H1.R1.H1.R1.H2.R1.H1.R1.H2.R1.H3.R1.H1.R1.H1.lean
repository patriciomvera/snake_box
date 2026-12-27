import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s28951 : Store4 := (node (node (node (node (node (node (lf 17314365450) (lf 3162451) (lf 17314365450) (lf 17314365450)) (node (lf 101716168319113) (lf 7600878300367170224158) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063703115) (lf 17248337958) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 69826572574799) (lf 8707809048879858073636) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046286980976582794) (lf 3244411) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32439284441139) (lf 9298086847040151207976) (lf 32439284441139) (lf 32439284441139)) (node (lf 119861130461395) (lf 141303217979502) (lf 119861130461395) (lf 119861130461395)) (node (lf 16577650871) (lf 134156257230956) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171548823) (lf 8855391997673941401616) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622761) (lf 8855364996966898057270) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357895706) (lf 137448349712396) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445881521099197104318)) (node (node (lf 52228882882575) (lf 7600878299267658596380) (lf 52228882882575) (lf 52228882882575)) (node (lf 516145) (lf 747686057956655112) (lf 516145) (lf 516145)) (node (lf 1827025) (lf 90170020102166) (lf 1827025) (lf 1827025)) (lf 3522847))) (node (node (node (lf 1188989886728896521) (lf 3391835) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 97318390243469) (lf 7896107270340352737310) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062970472298815628) (lf 17248600134) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17114718383) (lf 7748434242956652068902) (lf 17114718383) (lf 17114718383))) (node (node (lf 783713206245908618) (lf 3539327) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416622771) (lf 9298140892434703007788) (lf 12416622771) (lf 12416622771)) (node (lf 1761367) (lf 6567680476157833232392) (lf 1761367) (lf 1761367)) (node (lf 68727732002907) (lf 9224317890641246437426) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 119307280507017) (lf 7600842268271616311320) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911276699) (lf 9371873833230728282170) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820701) (lf 6567779558648170446862) (lf 6241820701) (lf 6241820701)) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 7896107269240841109532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548465) (lf 10805673996) (lf 1548465) (lf 1548465)) (node (lf 1908935) (lf 801723202010497046) (lf 1908935) (lf 1908935)) (lf 3522857))) (node (node (node (lf 1006739467) (lf 3178861) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 8043744273325080887326) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065200838) (lf 16375513121) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 2007157) (lf 129754318340146) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 6198817656675055681552) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 9298059828740921819182) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 115457848393736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139654822838458) (lf 1071986469256413292) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 102814874558603) (lf 7526983236581629083676) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107381) (lf 8855365009061525962828) (lf 12685107381) (lf 12685107381)) (node (lf 6376087631) (lf 108861181181966) (lf 6376087631) (lf 6376087631)) (lf 3178765)) (node (node (lf 1315075283132653602) (lf 8855401011470265925660) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 47834058006599) (lf 141302814588942) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803241) (lf 7305658335394219212826) (lf 136905372803241) (lf 136905372803241)) (lf 3408193))) (node (node (node (lf 9887797112474236461066) (lf 3309941) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3288702993) (lf 9297942731852075089960) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 141302815047750) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 15972810826) (lf 2023543) (lf 2023543))) (node (node (lf 14295670941) (lf 7600842263873569800208) (lf 14295670941) (lf 14295670941)) (node (lf 9076653869361651925158) (lf 9371927869829187059758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 1044925282898968588) (lf 16711885013) (lf 16711885013)) (lf 9445872513900345000124)) (node (node (lf 85837127663781805736280076) (lf 9371702679952213475356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 9372081013107238862932) (lf 8523341879) (lf 8523341879)) (node (lf 17114587343) (lf 9224173755661961019406) (lf 17114587343) (lf 17114587343)) (lf 3424537)) (node (node (lf 12282306727) (lf 8043537107742221467678) (lf 12282306727) (lf 12282306727)) (node (lf 128106595147913) (lf 1157560354231730198) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 9076545771971115532324) (lf 68727060930637) (lf 68727060930637)) (lf 3293511)))) (node (node (node (node (lf 1122437) (lf 3293523) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 9371765731446508404766) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12175328519692063694858) (lf 141302814785574) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 69826438324271) (lf 8781713118765142343716) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 25840603766799) (lf 3391869) (lf 25840603766799) (lf 25840603766799)) (node (lf 1378133375436873762) (lf 9298113868637915480104) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1744981) (lf 141304023285882) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259286072) (lf 135255903092846) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 117658348617879) (lf 9372026932528314974224) (lf 117658348617879) (lf 117658348617879)) (node (lf 16711622825) (lf 8855392018564662329398) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356819) (lf 9076870017950147264524) (lf 138003676356819) (lf 138003676356819)) (lf 1056893)) (node (node (lf 86441664369572614550798358) (lf 8855256896282189807644) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1056829) (lf 88519813447688) (lf 1056829) (lf 1056829)) (node (lf 1810641) (lf 91269531746326) (lf 1810641) (lf 1810641)) (lf 3309861))) (node (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884133) (lf 7600977379558972555294) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556295) (lf 2105418) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242032) (lf 127554489499686) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 927837191354310794) (lf 1144052852273938467) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12148170917) (lf 7600878309163263246382) (lf 12148170917) (lf 12148170917)) (node (lf 65426781003799) (lf 9076437670186895654920) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827243630651) (lf 1107994367903744070) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 32437673631771) (lf 8855337958876459368472) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 9150566947541339553850) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853205) (lf 8781388847497343172622) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 270361) (lf 8043699236229295472668) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 1157554856002420748) (lf 1515681) (lf 1515681)) (node (lf 1958055) (lf 1107967979624677398) (lf 1958055) (lf 1958055)) (lf 3162419))) (node (node (node (lf 5033287691) (lf 3244399) (lf 5033287691) (lf 5033287691)) (node (lf 131403384938639) (lf 8855419026968287068190) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 16510099574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 137450899849266) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 97316510998665) (lf 7526983229984559317008) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407855638) (lf 8043708253324154880046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 134149546344456) (lf 8120901719) (lf 8120901719)) (lf 68727732019261)) (node (node (lf 120409073901723) (lf 8043492070646436053020) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 9372081008709192351820) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 129751902421006) (lf 8523604055) (lf 8523604055)) (lf 3244303)) (node (node (lf 99517145063557) (lf 9150566931048665137180) (lf 99517145063557) (lf 99517145063557)) (node (lf 179226167328839) (lf 1157559254183215118) (lf 179226167328839) (lf 179226167328839)) (node (lf 7449976939) (lf 10335371290) (lf 7449976939) (lf 7449976939)) (lf 3522881))) (node (node (node (lf 95117487743115) (lf 3309943) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703057) (lf 8855256902879259574312) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 1157555959406379078) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 15570976850) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 116560313417880) (lf 9297978747454954586128) (lf 116560313417880) (lf 116560313417880)) (node (lf 3825655833) (lf 9372080992216517935150) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 7748380185467472363532) (lf 51133398278171) (lf 51133398278171)) (lf 69827243729007)) (node (node (lf 14832345243) (lf 6715398554930970476572) (lf 14832345243) (lf 14832345243)) (node (lf 12819325111) (lf 9372026973210245202010) (lf 12819325111) (lf 12819325111)) (node (lf 778329) (lf 945833992576909326) (lf 778329) (lf 778329)) (lf 3244315)) (node (node (lf 26940786663461) (lf 7527046288075924013086) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 17248239642) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944845393964) (lf 115459727441956) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3490121)))) (node (node (node (node (lf 1351813) (lf 3473749) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 7822257243650597011486) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551710733) (lf 1125991177113255974) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503521126143666798638) (lf 11140677670) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 43432789794827) (lf 3506557) (lf 43432789794827) (lf 43432789794827)) (node (lf 12483739827) (lf 9371909852132142661672) (lf 12483739827) (lf 12483739827)) (node (lf 12544308438262711230546) (lf 1157559260625666158) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641238745) (lf 137455463252086) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1253401) (lf 7526974227183351070744) (lf 1253401) (lf 1253401)) (node (lf 67624059232307) (lf 9298239977124063477814) (lf 67624059232307) (lf 67624059232307)) (node (lf 1126021967399051474) (lf 675618014397382670) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 2105597)) (node (node (lf 105014032031887) (lf 7527109337371195686940) (lf 105014032031887) (lf 105014032031887)) (node (lf 1056817) (lf 1071945231127920648) (lf 1056817) (lf 1056817)) (node (lf 2105561) (lf 10066935830) (lf 2105561) (lf 2105561)) (lf 3227943))) (node (node (node (lf 110512261177481) (lf 3539297) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877965025444) (lf 8043708244528061857822) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61029271330887) (lf 17248698450) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192107241) (lf 1071984265803972646) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898509) (lf 6420169578360718196752) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058213) (lf 9297978763947629002798) (lf 12685058213) (lf 12685058213)) (node (lf 119311441748119) (lf 8781343808202534502408) (lf 119311441748119) (lf 119311441748119)) (node (lf 13946297033705294348346) (lf 130857453862986) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 32437673615371) (lf 9372026936926361485336) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124077) (lf 9372080998813587701818) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 6567788565847425204238) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 1319065) (lf 8043708243428550230044) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 9529729038) (lf 2105505) (lf 2105505)) (node (lf 1108016365787725990) (lf 1099005862494502934) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3326259))) (node (node (node (lf 10403045515) (lf 3408241) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731410574) (lf 9298239963929923944478) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965263) (lf 97867340005426) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 129755660517446) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850312) (lf 7379454313390888255504) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669491) (lf 9371873826633658515502) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385241) (lf 78074720927756) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672658419804)) (node (node (lf 981886983818403978) (lf 9371657643955939688476) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091053) (lf 9298140911126400680014) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 137448483930126) (lf 8523603999) (lf 8523603999)) (lf 3457297)) (node (node (lf 98967322140804) (lf 9372026939125384740892) (lf 98967322140804) (lf 98967322140804)) (node (lf 117661570236615) (lf 17248206870) (lf 117661570236615) (lf 117661570236615)) (node (lf 7449960523) (lf 134150754304026) (lf 7449960523) (lf 7449960523)) (lf 3227973))) (node (node (node (lf 112711552835723) (lf 3424633) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686383) (lf 7600959370658021179432) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 17248878666) (lf 16174948497) (lf 16174948497)) (node (lf 140204444672215) (lf 135254024044626) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650343447) (lf 7822320286348798918672) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639541) (lf 9372026952319524274228) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 108861046964236) (lf 52232909840411) (lf 52232909840411)) (lf 115457138711704186097745982)) (node (node (lf 1302559) (lf 7822203199355556839452) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 9372081032898448162936) (lf 12819292335) (lf 12819292335)) (node (lf 761937) (lf 1125977980356083726) (lf 761937) (lf 761937)) (lf 3391773)) (node (node (lf 10920724719606218145800) (lf 7600842271570151194654) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 43435877294091) (lf 1157559254988521498) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104127393965) (lf 134151425392676) (lf 139104127393965) (lf 139104127393965)) (lf 3244363)))) (node (node (node (node (lf 40134926016521) (lf 3424599) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124849165) (lf 9150422816960100646942) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629901) (lf 17248436274) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203907735759) (lf 130853024677926) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961593097067841052682) (lf 3408255) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 64324987412517) (lf 7527055302971760164908) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804051) (lf 1157562559697469558) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 127555294806066) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 8043492068447412797464) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751533025091610) (lf 8043681238323460374586) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869901) (lf 84671925010446) (lf 6241869901) (lf 6241869901)) (lf 3187075)) (node (node (lf 7010483411371519295630) (lf 8855274910680699322396) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564849) (lf 1125988426656464904) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 130851950936086) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408169))) (node (node (node (lf 900812294115631236) (lf 3260771) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 26941189316623) (lf 7896161313535881281566) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 15839010924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057660081) (lf 108863597101106) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44533509398537) (lf 7895909104260166680592) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 9297996778346138517550) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 6567788562548890320904) (lf 135804116164759) (lf 135804116164759)) (node (lf 139654890217690) (lf 1108016358136594506) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 10404368998033204142090) (lf 6420178592157042720796) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107765) (lf 9298122893429356281928) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 8707610878401625505806) (lf 14832738461) (lf 14832738461)) (lf 3383707)) (node (node (lf 417827) (lf 8043735265026314502172) (lf 417827) (lf 417827)) (node (lf 21743894600) (lf 1157533965415399438) (lf 21743894600) (lf 21743894600)) (node (lf 16712016073) (lf 9224443976037650251798) (lf 16712016073) (lf 16712016073)) (lf 3424567))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719401) (lf 7379481348182792060968) (lf 3288719401) (lf 3288719401)) (node (lf 7583965257) (lf 1157560356110778418) (lf 7583965257) (lf 7583965257)) (node (lf 138555110105268) (lf 137452242026566) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 14295474329) (lf 6420241635954756255760) (lf 14295474329) (lf 14295474329)) (node (lf 100617327796375) (lf 8855401021365870575662) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384981) (lf 6125012663782550487052) (lf 14564384981) (lf 14564384981)) (lf 114852675792886373586534460)) (node (node (lf 51129237069837) (lf 7822176177757792567324) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 8855401042256591503444) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 1044932979614695438) (lf 14967070879) (lf 14967070879)) (lf 3277079)) (node (node (lf 1324083581899038754) (lf 7379454321087469649950) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 4899528713) (lf 141302814654486) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930667) (lf 9003083049351756234778) (lf 68727060930667) (lf 68727060930667)) (lf 3162439))) (node (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 9371864816135868874792) (lf 11879653521) (lf 11879653521)) (node (lf 185823237144659) (lf 135250735710282) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775308983) (lf 16376463476) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252030385236410391) (lf 7600977371862391160848) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639157) (lf 9371846809433940754486) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 129751768203276) (lf 67626072694811) (lf 67626072694811)) (lf 140204578824415)) (node (node (lf 34636696870927) (lf 6862999529118679597084) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 141303082745889) (lf 17114325167) (lf 17114325167)) (node (lf 663585) (lf 9003083042754686468110) (lf 663585) (lf 663585)) (lf 3359007)) (node (node (lf 97318121824393) (lf 6862999530218191224862) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979639883) (lf 141302814769188) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554371571884) (lf 8781451909986754379812) (lf 138554371571884) (lf 138554371571884)) (lf 3457357))))) (node (node (node (node (node (lf 1138821) (lf 3195219) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 7822239229252087496734) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175256455500821782538) (lf 891803996489564198) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 69826572574767) (lf 8781596025174830497828) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7527046286980775231620) (lf 3277179) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11289668611578937106466) (lf 9371873823335123632168) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14363033811) (lf 141303620632692) (lf 14363033811) (lf 14363033811)) (node (lf 1144050661371592886) (lf 135255768875116) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118209782161559) (lf 9298113855443775946768) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 9298086854736732602422) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139091) (lf 9076689873965052117004) (lf 138003542139091) (lf 138003542139091)) (lf 9445881518900173848766)) (node (node (lf 52231030431767) (lf 7822239228152575868956) (lf 52231030431767) (lf 52231030431767)) (node (lf 516129) (lf 9127075848) (lf 516129) (lf 516129)) (node (lf 2105567) (lf 8781388851895389683734) (lf 2105567) (lf 2105567)) (lf 3178789))) (node (node (node (lf 1188989886728962057) (lf 3318163) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 130304007577765) (lf 8043681222930297585694) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 606241) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 8781451911086266007590) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 927828394321764490) (lf 1144014369366392867) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702591025331) (lf 9372026947921477763116) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 639585918843469832) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727732002875) (lf 8781713126461723738162) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 14563877001) (lf 9371765728147973521432) (lf 14563877001) (lf 14563877001)) (node (lf 138001528610995) (lf 8043735281518988918842) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369933) (lf 738668409180684302) (lf 8389369933) (lf 8389369933)) (lf 3260675)) (node (node (lf 1318945) (lf 8043681221830785957916) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 17248124940) (lf 1548449) (lf 1548449)) (node (lf 1908903) (lf 891795194558070806) (lf 1908903) (lf 1908903)) (lf 3391789))) (node (node (node (lf 1812045835) (lf 3244397) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567662002190) (lf 8855401012569777553438) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 999913480378695822) (lf 16375619700) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727597867093) (lf 130853829984306) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697059469) (lf 6346391609265000529936) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633258007) (lf 7600977388355065577518) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061472918) (lf 15570370568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 1099009166532313198) (lf 2072701) (lf 2072701))) (node (node (lf 120407060603019) (lf 7600770212876601507868) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685107373) (lf 9371900864724097204300) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 9530064910) (lf 8523604059) (lf 8523604059)) (lf 3244301)) (node (node (lf 1315079681179164706) (lf 9298122869240100470812) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1468220762757857351) (lf 1157554856136638478) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 132506789159081) (lf 8781397861293667696666) (lf 132506789159081) (lf 132506789159081)) (lf 3440961))) (node (node (node (lf 9887797121270329483274) (lf 3211639) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7583703085) (lf 9371729708147047514152) (lf 7583703085) (lf 7583703085)) (node (lf 16174948559) (lf 1062958374515998790) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 16375513162) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295670917) (lf 8043564121643404345360) (lf 14295670917) (lf 14295670917)) (node (lf 9076653869361651925142) (lf 9298239972726016966702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 91268860657676) (lf 16711885001) (lf 16711885001)) (lf 9445872513899808129212)) (node (node (lf 10478164998020239958028) (lf 6862963500321660567580) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228243487) (lf 9298239994716249522262) (lf 4228243487) (lf 4228243487)) (node (lf 14966972575) (lf 891790796511559694) (lf 14966972575) (lf 14966972575)) (lf 3473689)) (node (node (lf 12282355879) (lf 8855193846986918133790) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035209) (lf 10335035418) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930605) (lf 97867541135396) (lf 68727060930605) (lf 68727060930605)) (lf 3342663)))) (node (node (node (node (lf 11074084997) (lf 3342675) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 7379535385880762466334) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 1157554857747251238) (lf 1679437) (lf 1679437)) (node (lf 61030076637231) (lf 9076870031144286797860) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816619602099) (lf 9371900844932887904296) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241820755) (lf 1157559260491448428) (lf 6241820755) (lf 6241820755)) (node (lf 13872528070710125068344) (lf 137454926381166) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 117659959230615) (lf 9372080975723843518480) (lf 117659959230615) (lf 117659959230615)) (node (lf 16711622809) (lf 9298113876334496874550) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 9224443970540092112908) (lf 122610245066907) (lf 122610245066907)) (lf 1056889)) (node (node (lf 86441664369572614550798350) (lf 9297978754052024352796) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 127554154463240) (lf 466993) (lf 466993)) (node (lf 2105565) (lf 8781397859094644441110) (lf 2105565) (lf 2105565)) (lf 3326245))) (node (node (node (lf 110512261111941) (lf 3473761) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739076749) (lf 8043699237328807100446) (lf 130303739076749) (lf 130303739076749)) (node (lf 43435743043599) (lf 14093533217) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991998988336) (lf 1071947978161864742) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1187857) (lf 7526956208386795044880) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 7822239238048180518958) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 82472499068936) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 1062977068696698950) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50029859676187) (lf 9298059816646293913624) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004373065261234) (lf 9298140900131284402234) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853197) (lf 9002749776382260445198) (lf 14832853197) (lf 14832853197)) (lf 3326211)) (node (node (lf 270353) (lf 9371864809538799108124) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 1157559254048997388) (lf 2105529) (lf 2105529)) (node (lf 2023623) (lf 1125982378402594838) (lf 2023623) (lf 2023623)) (lf 3195187))) (node (node (node (lf 5033385995) (lf 3285391) (lf 5033385995) (lf 5033385995)) (node (lf 855780697969049742) (lf 9150566932148176764958) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1071978770998018190) (lf 17248993398) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1675405039931916340) (lf 13288161350) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 114908697043081) (lf 7822131135164449013776) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 8855364992568851546158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401625) (lf 135249057988616) (lf 5973401625) (lf 5973401625)) (lf 68727731888189)) (node (node (lf 837756402579759242) (lf 8855148809891132719132) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685058205) (lf 8855392031758801862734) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 130851414065166) (lf 6376054815) (lf 6376054815)) (lf 3375377)) (node (node (lf 99517413499013) (lf 9298140883638609985564) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393167559) (lf 1157562552718147598) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255283307) (lf 115459056353306) (lf 8255283307) (lf 8255283307)) (lf 3547567))) (node (node (node (lf 112709673787531) (lf 3342711) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702701) (lf 9297978760649094119464) (lf 11879702701) (lf 11879702701)) (node (lf 14027432081) (lf 1126008769299300422) (lf 14027432081) (lf 14027432081)) (node (lf 1684412239320891446) (lf 129756465823826) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 116560313385092) (lf 9371765723749927010320) (lf 116560313385092) (lf 116560313385092)) (node (lf 8120639543) (lf 9371765743541136310324) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 8781397853597086302220) (lf 67626206978123) (lf 67626206978123)) (lf 69826975227999)) (node (node (lf 121506572230797) (lf 6862972507520915324956) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 9372081016405773746266) (lf 12819325103) (lf 12819325103)) (node (lf 778321) (lf 127552878886926) (lf 778321) (lf 778321)) (lf 3277083)) (node (node (lf 31338833174565) (lf 8043555122140730982430) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874766045320) (lf 88521021407258) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 139104396091597) (lf 15570599972) (lf 139104396091597) (lf 139104396091597)) (lf 3539273)))) (node (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 7896044219945569435678) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7315496973) (lf 1157562554328760358) (lf 7315496973) (lf 7315496973)) (node (lf 13503584176538449985582) (lf 115459861659686) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 43433863536651) (lf 3539325) (lf 43433863536651) (lf 43433863536651)) (node (lf 1482805) (lf 9298239969427482083368) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 1157560360539963508) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445854497302812229816) (lf 891810587720859698) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330573028833030774806) (lf 8043483061248158040088) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 67624059232283) (lf 9372026953419035902006) (lf 67624059232283) (lf 67624059232283)) (node (lf 999920078253867162) (lf 8707538820807587446798) (lf 999920078253867162) (lf 999920078253867162)) (lf 2105593)) (node (node (lf 122606218076303) (lf 7600896313666168111132) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788214909369626001440) (lf 1098966828892192776) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 115458787917846) (lf 1777825) (lf 1777825)) (lf 3260711))) (node (node (node (lf 110512261243017) (lf 3162467) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025420) (lf 8855364983772758523934) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197523471) (lf 1900577) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192107185) (lf 8781713119864653971494) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 26939175854089) (lf 6862891436130552741904) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443220149) (lf 9371765740242601426990) (lf 16443220149) (lf 16443220149)) (node (lf 122609976631447) (lf 90169080578056) (lf 122609976631447) (lf 122609976631447)) (node (lf 13946306040904549089338) (lf 135255500439626) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 50029859659787) (lf 9372080980121890029592) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124061) (lf 9371864833728054919240) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 7305658328797149446158) (lf 16980353237) (lf 16980353237)) (lf 3482023)) (node (node (lf 1319057) (lf 8855364982673246896156) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 10805690382) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16712081641) (lf 1108013061749260310) (lf 16712081641) (lf 16712081641)) (lf 3391797))) (node (node (node (lf 84671925944459) (lf 3441009) (lf 84671925944459) (lf 84671925944459)) (node (lf 8781505959783715618958) (lf 9372026940224896368670) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465169) (lf 127555295518770) (lf 5436465169) (lf 5436465169)) (node (lf 136905641074869) (lf 130855172161606) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252833928) (lf 7527028265980833103888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 8855392014166615818286) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 9076437672385918910476) (lf 8120901705) (lf 8120901705)) (lf 114852675792889672658419772)) (node (node (lf 981886983952621706) (lf 6715371533333206204444) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564735) (lf 9371927887421373104206) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 7305712371992677990414) (lf 14967070935) (lf 14967070935)) (lf 3490065)) (node (node (lf 98967590576260) (lf 9372080982320913285148) (lf 98967590576260) (lf 98967590576260)) (node (lf 1646665) (lf 1157522970835828758) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 135250265948186) (lf 8255266891) (lf 8255266891)) (lf 3260741))) (node (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686313) (lf 7896107275837910876200) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 129753177489482) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 137453047332946) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836387863) (lf 8043681215233716191248) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825541145) (lf 9372080995515052818484) (lf 3825541145) (lf 3825541145)) (node (lf 67626341195803) (lf 9395847180) (lf 67626341195803) (lf 67626341195803)) (lf 115457138711701987074490430)) (node (node (lf 17044242358287) (lf 7895990175650529263644) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292319) (lf 88520082333708) (lf 12819292319) (lf 12819292319)) (node (lf 729169) (lf 1071984264193359886) (lf 729169) (lf 729169)) (lf 3440925)) (node (node (lf 10920724719606218129416) (lf 8043564129339985739806) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 58829979623499) (lf 11006148641) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554573168844) (lf 135250937036836) (lf 138554573168844) (lf 138554573168844)) (lf 3293515)))) (node (node (node (node (lf 40134926082057) (lf 3490135) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 9297996769550045495326) (lf 59926403915789) (lf 59926403915789)) (node (lf 129757137731789) (lf 13288128545) (lf 129757137731789) (lf 129757137731789)) (node (lf 140203907735727) (lf 134151559610406) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961593105863934074890) (lf 3441023) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 64325524299813) (lf 9371765739143089799212) (lf 64325524299813) (lf 64325524299813)) (node (lf 16443416787) (lf 6124949611188743929864) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979499) (lf 1071954575231631410) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 12416393367) (lf 8855193843688383250456) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 8043699252721969889338) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369947) (lf 7305604285601620901902) (lf 8389369947) (lf 8389369947)) (lf 3195139)) (node (node (lf 8191075032088930599054) (lf 9150422815860589019164) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564833) (lf 725157614727577612) (lf 1564833) (lf 1564833)) (node (lf 23757406242) (lf 134150485868566) (lf 23757406242) (lf 23757406242)) (lf 3424553))) (node (node (node (lf 900812294652502148) (lf 3309923) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026184060967) (lf 8043735266125826129950) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858267791) (lf 17248911468) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107209818288) (lf 11945984050) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 82209907429036952849072140) (lf 8043483056850111528976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772796967) (lf 9371783754641110941742) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 97865662087176) (lf 135804116066455) (lf 135804116066455)) (node (lf 139654890217658) (lf 8781713144053909782610) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 10404369013426366930954) (lf 6715326497336932417564) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094009373) (lf 9298239987019668127816) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 8781397854696597929998) (lf 16980353181) (lf 16980353181)) (lf 3178761)) (node (node (lf 1351717) (lf 8855392004271011168284) (lf 1351717) (lf 1351717)) (node (lf 21743960136) (lf 88520216100878) (lf 21743960136) (lf 21743960136)) (node (lf 16712016041) (lf 90170288537626) (lf 16712016041) (lf 16712016041)) (lf 3359035))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719377) (lf 7600842277067709333544) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 108862456283206) (lf 5436416017) (lf 5436416017)) (node (lf 136355885252788) (lf 14093533258) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 14295441541) (lf 7600833256674315042832) (lf 14295441541) (lf 14295441541)) (node (lf 135801968418983) (lf 9150548926545760272430) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 84671790792716) (lf 16711885015) (lf 16711885015)) (lf 139105067245805)) (node (node (lf 10478020867438799962124) (lf 7895963154052764991516) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8523341883) (lf 9298122900026426048596) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 8707664921597154050062) (lf 14967038159) (lf 14967038159)) (lf 3293463)) (node (node (lf 1324087979945549858) (lf 7600815249972386922526) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 44535120453641) (lf 1062938032812687382) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478797) (lf 9076870025646728658970) (lf 68726792478797) (lf 68726792478797)) (lf 3211591))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686377) (lf 7822347321140702724136) (lf 16174686377) (lf 16174686377)) (node (lf 185823505580115) (lf 141302815146066) (lf 185823505580115) (lf 185823505580115)) (node (lf 17114783959) (lf 16510681206) (lf 17114783959) (lf 17114783959))) (node (node (lf 1252047979033067543) (lf 9371864802941729341456) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416639145) (lf 9371864823832450269238) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 130851279847436) (lf 67626072629275) (lf 67626072629275)) (lf 140204578824383)) (node (node (lf 52228882915343) (lf 8043591149838238384156) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 134151224172660) (lf 17114325151) (lf 17114325151)) (node (lf 106390194915959185433296928) (lf 9076870019049658892302) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408159)) (node (node (lf 128104447402121) (lf 8043591150937750011934) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033081278475) (lf 1157554857613033508) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135039063399170220) (lf 9076599815166644076580) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3490125))))) (node (node (node (node (node (lf 1130628) (lf 3227987) (lf 1130628) (lf 1130628)) (node (lf 128104447385737) (lf 8043600158137004769310) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328513094859710474) (lf 91270270238758) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 62129856700463) (lf 9076743930354720194596) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7527046286980976582788) (lf 3309947) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1378131176279400482) (lf 7896161319033439420456) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14631469267) (lf 141303754850422) (lf 14631469267) (lf 14631469267)) (node (lf 2039929) (lf 137454792163436) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 9298122862643030704144) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622837) (lf 9371873831031705026614) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439131) (lf 127552744669196) (lf 121510733439131) (lf 121510733439131)) (lf 2105473)) (node (node (lf 52231030431759) (lf 7896026204447548293148) (lf 52231030431759) (lf 52231030431759)) (node (lf 499769) (lf 10805641224) (lf 499769) (lf 499769)) (node (lf 1826977) (lf 9002749780780306956310) (lf 1826977) (lf 1826977)) (lf 3195173))) (node (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577741) (lf 8855337962174994251806) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523139599) (lf 1318986) (lf 44535523139599) (lf 44535523139599)) (node (lf 1144046262788145326) (lf 891803990651093030) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 927837190414786698) (lf 1144034160575987747) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685058227) (lf 9372080991117006307372) (lf 12685058227) (lf 12685058227)) (node (lf 65426781003847) (lf 1044913188002447368) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 9003083062545895768114) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7969822190145161576584) (lf 8043618169236979400728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001528610971) (lf 8043744288718243676218) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241755165) (lf 7748371179367729233934) (lf 6241755165) (lf 6241755165)) (lf 3285391)) (node (node (lf 270367) (lf 8855337961075482624028) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 801729253753634828) (lf 2105533) (lf 2105533)) (node (lf 2023663) (lf 127553415757846) (lf 2023663) (lf 2023663)) (lf 3359023))) (node (node (node (lf 5033271307) (lf 3342701) (lf 5033271307) (lf 5033271307)) (node (lf 97318524477583) (lf 9298122870339612098590) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416623758) (lf 17248977012) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 68727597867061) (lf 134152364916786) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 97316511015049) (lf 6862900443329807499280) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424633159703) (lf 9371864819434403758126) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 129751499767816) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084845) (lf 1126030764296585326) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120409073885339) (lf 7822131141761518780444) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 9372026965513663807564) (lf 12685107357) (lf 12685107357)) (node (lf 6376087583) (lf 115458251046926) (lf 6376087583) (lf 6376087583)) (lf 3326221)) (node (node (lf 1315079681447600162) (lf 9371909845535072895004) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 179225630408775) (lf 1071945231530573838) (lf 179225630408775) (lf 179225630408775)) (node (lf 136904835670185) (lf 97866870046746) (lf 136904835670185) (lf 136904835670185)) (lf 3473729))) (node (node (node (lf 9887797121271134789642) (lf 3252619) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288670225) (lf 7379517376979811090472) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 1157554859894734918) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 16509747274) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 98966516727940) (lf 8855220860888101011472) (lf 98966516727940) (lf 98966516727940)) (node (lf 9076653869361651826838) (lf 9372026949020989390894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711884953) (lf 6567788564747913576460) (lf 16711884953) (lf 16711884953)) (lf 9445872510601273245884)) (node (node (lf 10537361549) (lf 8043555121041219354652) (lf 10537361549) (lf 10537361549)) (node (lf 8523341871) (lf 9372026971011221946454) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 8781541969884674048014) (lf 17114587295) (lf 17114587295)) (lf 3490073)) (node (node (lf 100067236446375) (lf 9297915704756752678942) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044953874766045382) (lf 10805788698) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129722466349) (lf 108862657576996) (lf 62129722466349) (lf 62129722466349)) (lf 3424585)))) (node (node (node (node (lf 1155205) (lf 3391829) (lf 1155205) (lf 1155205)) (node (lf 8560081976655523119240) (lf 7527109338470707314718) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7315497035) (lf 1157559255793827878) (lf 7315497035) (lf 7315497035)) (node (lf 69826438094895) (lf 97867675353126) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863553039) (lf 3441021) (lf 43433863553039) (lf 43433863553039)) (node (lf 12215287987) (lf 8855401018067335692328) (lf 12215287987) (lf 12215287987)) (node (lf 7852433491) (lf 1157560360003092588) (lf 7852433491) (lf 7852433491)) (node (lf 136905775554793) (lf 135256305746036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 963870386419859607) (lf 5829873772398985314328) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1531963) (lf 9371900852629469298742) (lf 1531963) (lf 1531963)) (node (lf 138003676356763) (lf 6124994650483552600078) (lf 138003676356763) (lf 138003676356763)) (lf 1056881)) (node (node (lf 86441664369572614550765582) (lf 9371765730346996776988) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056825) (lf 141302814539784) (lf 1056825) (lf 1056825)) (node (lf 1810593) (lf 97866601611286) (lf 1810593) (lf 1810593)) (lf 3162407))) (node (node (node (lf 92919001391241) (lf 3490145) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812884109) (lf 9371864810638310735902) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104534031) (lf 14094180434) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577380161132323012656) (lf 1125991174495617062) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9346855575561) (lf 7822104113566684741648) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443154611) (lf 7896026214343152943150) (lf 16443154611) (lf 16443154611)) (node (lf 103367511432038939215151126) (lf 84671522357256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 67627146502203) (lf 1099005865715728454) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 50029725442059) (lf 9371864807339775852568) (lf 50029725442059) (lf 50029725442059)) (node (lf 1126004373065261210) (lf 9371927876426256826426) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353243) (lf 9076536752677232869390) (lf 16980353243) (lf 16980353243)) (lf 3350935)) (node (node (lf 1319071) (lf 7822347314543632957468) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 747686058359308302) (lf 1450145) (lf 1450145)) (node (lf 2023591) (lf 8781596017478249103382) (lf 2023591) (lf 2023591)) (lf 3277107))) (node (node (node (lf 9597722763) (lf 3342703) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176731410598) (lf 9298140884738121613342) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1712209) (lf 16778535034) (lf 1712209) (lf 1712209)) (node (lf 1675407238955171892) (lf 115462009143366) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114910844559497) (lf 8043492064049366286352) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957927) (lf 9150512897748741242926) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 137448081276936) (lf 5973385289) (lf 5973385289)) (lf 68727329366109)) (node (node (lf 981871590655615114) (lf 9150296715071022415900) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091061) (lf 8855401038958056620110) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 134149948997646) (lf 8523604047) (lf 8523604047)) (lf 3408145)) (node (node (lf 810742502202318980) (lf 9371927859933582409756) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13893181639) (lf 1157515274254319638) (lf 13893181639) (lf 13893181639)) (node (lf 7315742795) (lf 15570518042) (lf 7315742795) (lf 7315742795)) (lf 3178821))) (node (node (node (lf 95118293049483) (lf 3375481) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702697) (lf 9371765736944066543656) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 1157562556476244038) (lf 16174948553) (lf 16174948553)) (node (lf 1684415537855774774) (lf 130855977467986) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 116560313417860) (lf 8043618164838932889616) (lf 116560313417860) (lf 116560313417860)) (node (lf 3825639465) (lf 8043618184630142189620) (lf 3825639465) (lf 3825639465)) (node (lf 67626206978075) (lf 9076545758776975998988) (lf 67626206978075) (lf 67626206978075)) (lf 115457138711704186634747966)) (node (node (lf 12684861581) (lf 7527055294175667142684) (lf 12684861581) (lf 12684861581)) (node (lf 12819325087) (lf 9372063014101892137072) (lf 12819325087) (lf 12819325087)) (node (lf 778273) (lf 1071934784022331406) (lf 778273) (lf 778273)) (lf 3326235)) (node (node (lf 22542605918217) (lf 6862972508620426952734) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 141297579540506) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091565) (lf 129753378816036) (lf 139104396091565) (lf 139104396091565)) (lf 3162443)))) (node (node (node (node (lf 22541666230281) (lf 3539285) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 8043618172535514284062) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 11945787425) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734831) (lf 15570616358) (lf 17114734831) (lf 17114734831))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638579237) (lf 9372026945722454507560) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368595) (lf 1157562559563251828) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302006923448) (lf 8781541989675883348018) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107210760) (lf 8855139800492854706200) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67624193450011) (lf 9372062982216054931510) (lf 67624193450011) (lf 67624193450011)) (node (lf 1126021967399051418) (lf 8781325797102559870990) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 2105585)) (node (node (lf 105014031999119) (lf 7896044218846057807900) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 1157559253780561928) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 15570485270) (lf 2105553) (lf 2105553)) (lf 3309863))) (node (node (node (lf 756688309946753156) (lf 3195235) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8707709976289488437388) (lf 9298086841542593069086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271330831) (lf 1900705) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057856721) (lf 9003083055948826001446) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361898505) (lf 7600761199080276983824) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443154597) (lf 7600896323561772761134) (lf 16443154597) (lf 16443154597)) (node (lf 135804116164807) (lf 1044925282630533128) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067032763) (lf 137454523727946) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 50031738740763) (lf 6198817663272125448220) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107771) (lf 9298086864632337252424) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 747675608435441678) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 303139) (lf 9298086840443081441308) (lf 303139) (lf 303139)) (node (lf 5704884297) (lf 17248141326) (lf 5704884297) (lf 5704884297)) (node (lf 16175145161) (lf 8781713111068560949270) (lf 16175145161) (lf 16175145161)) (lf 3424565))) (node (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 9372080983420424912926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965261) (lf 141302814883890) (lf 7583965261) (lf 7583965261)) (node (lf 139104664330421) (lf 134153707094086) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10537345157) (lf 7600815242275805528080) (lf 10537345157) (lf 10537345157)) (node (lf 105015642841255) (lf 9298113871936450363438) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973286937) (lf 82472767504396) (lf 5973286937) (lf 5973286937)) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 6862945485923151052828) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 9298239990318203011150) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 801718803963985934) (lf 14967070927) (lf 14967070927)) (lf 3522833)) (node (node (lf 1368103) (lf 6420223629252828135454) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 88520752971798) (lf 5436416071) (lf 5436416071)) (node (lf 13355992209000642732106) (lf 137449289236506) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3293509))) (node (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 8855337967672552390696) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 141303216980042) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 15839592556) (lf 16712130775) (lf 16712130775))) (node (node (lf 47832447000599) (lf 8855337954478412857360) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639529) (lf 8043618185729653817398) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694859) (lf 115458116829196) (lf 67626072694859) (lf 67626072694859)) (lf 140204578889951)) (node (node (lf 34636696870935) (lf 8043564128240474112028) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325175) (lf 88520216551438) (lf 17114325175) (lf 17114325175)) (node (lf 1056857) (lf 1108013061212389390) (lf 1056857) (lf 1056857)) (lf 3473693)) (node (node (lf 92919941079177) (lf 8855220868584682405918) (lf 92919941079177) (lf 92919941079177)) (node (lf 50032947060747) (lf 11007172644) (lf 50032947060747) (lf 50032947060747)) (node (lf 138554573168812) (lf 137449960325156) (lf 138554573168812) (lf 138554573168812)) (lf 3342667)))) (node (node (node (node (lf 1188972293469110281) (lf 3539287) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11068532865974057410572) (lf 9371783745845017919518) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 120960239378572) (lf 13288874054) (lf 120960239378572) (lf 120960239378572)) (node (lf 132507191861423) (lf 135251071254566) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9961593105864873598986) (lf 3473791) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11363716799950966136868) (lf 8043618180232095678508) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443449557) (lf 76974940848136) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979483) (lf 1125997771565383730) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14563877015) (lf 9297915701458217795608) (lf 14563877015) (lf 14563877015)) (node (lf 138001394393267) (lf 8043708259921224646714) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869853) (lf 6125057700878335901710) (lf 6241869853) (lf 6241869853)) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 9297996768450533867548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105535) (lf 1157507577001721868) (lf 2105535) (lf 2105535)) (node (lf 1958121) (lf 135249997512726) (lf 1958121) (lf 1958121)) (lf 3457321))) (node (node (node (lf 900812294652559497) (lf 3342691) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34637770711055) (lf 8855392005370522796062) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 15973228654) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464106941382832) (lf 115460666966066) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 82209907429036952849072136) (lf 8855139796094808195088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638307680295) (lf 7600959373956556062766) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571270) (lf 108860778528776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663316666) (lf 9003083080138081812562) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10404369013426501148682) (lf 6862900449926877265948) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107757) (lf 9372026963314640552008) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9002758783581515202574) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 29140078370853) (lf 9371900838335818137628) (lf 29140078370853) (lf 29140078370853)) (node (lf 21743960140) (lf 141296774234126) (lf 21743960140) (lf 21743960140)) (node (lf 15638012073) (lf 7305649328194964455450) (lf 15638012073) (lf 15638012073)) (lf 3350935))) (node (node (node (lf 42334217707533) (lf 3178869) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703087) (lf 7822203205952626606120) (lf 7583703087) (lf 7583703087)) (node (lf 7583965201) (lf 141300532330566) (lf 7583965201) (lf 7583965201)) (node (lf 138554908508340) (lf 1900618) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 14295670937) (lf 7379481334988652527632) (lf 14295670937) (lf 14295670937)) (node (lf 135801968418967) (lf 9298122879135705120814) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384921) (lf 7305604284502109274124) (lf 14564384921) (lf 14564384921)) (lf 139104664527069)) (node (node (lf 10478164982626875817996) (lf 8043537106642709839900) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4228309039) (lf 9298239993616737894484) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 8781451897892126474254) (lf 17114587351) (lf 17114587351)) (lf 3326231)) (node (node (lf 1324087980348203042) (lf 7822176178857304195102) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5973286921) (lf 1098966829831716886) (lf 5973286921) (lf 5973286921)) (node (lf 68726792478765) (lf 91270471270436) (lf 68726792478765) (lf 68726792478765)) (lf 3227975))) (node (node (node (lf 6346382602072256233604) (lf 3195259) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 7896134297435675148328) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 1126015366369067090) (lf 185823505596499) (lf 185823505596499)) (node (lf 17114783927) (lf 16779116666) (lf 17114783927) (lf 17114783927))) (node (node (lf 1252047979033116695) (lf 8043708236831480463376) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639129) (lf 7822347328837284118582) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357961290) (lf 134149814779916) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 140204578693311)) (node (node (lf 52231030431771) (lf 6863008536317934354460) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 137449759055994) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 9076897040647423164430) (lf 1827037) (lf 1827037)) (lf 3440927)) (node (node (lf 97318121808009) (lf 6863008537417445982238) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829174300683) (lf 11140382753) (lf 58829174300683) (lf 58829174300683)) (node (lf 1957999) (lf 891802891139465252) (lf 1957999) (lf 1957999)) (lf 3359055))))) (node (node (node (node (node (lf 9463472261) (lf 3277139) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289417) (lf 9297978755151535980574) (lf 128104984289417) (lf 128104984289417)) (node (lf 12175328519691929477130) (lf 945847192018108454) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 69826438324303) (lf 1071984265669754916) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 1378133375302656034) (lf 8855392010868080934952) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14631485651) (lf 137454524047482) (lf 14631485651) (lf 14631485651)) (node (lf 113643749955258445950812216) (lf 134156391448686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 100066162573463) (lf 9298239956233342550032) (lf 100066162573463) (lf 100066162573463)) (node (lf 12416524441) (lf 7896161326730020814902) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139035) (lf 1125976880844455948) (lf 138003542139035) (lf 138003542139035)) (lf 1056895)) (node (node (lf 86441664234464075638292494) (lf 8043600157037493141532) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499761) (lf 17248092168) (lf 499761) (lf 499761)) (node (lf 1810649) (lf 9076536757075279380502) (lf 1810649) (lf 1810649)) (lf 3260709))) (node (node (node (lf 110510650499205) (lf 3408225) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460010125) (lf 9298059819944828796958) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 1056842) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 8781541983078813581350) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354318991) (lf 1144046255204073507) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702859460787) (lf 7600869301964008489006) (lf 134702859460787) (lf 134702859460787)) (node (lf 47834326425623) (lf 8781289765007005958152) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243630683) (lf 9224443991430813040690) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1269787) (lf 7822320290746845429784) (lf 1269787) (lf 1269787)) (node (lf 138001260109979) (lf 8855419042361449857082) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369885) (lf 8707601871202370748430) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 270365) (lf 9371846795140289593372) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 141302814572556) (lf 1515697) (lf 1515697)) (node (lf 1958087) (lf 1071939182068842518) (lf 1958087) (lf 1958087)) (lf 3457327))) (node (node (node (lf 1812062219) (lf 3211631) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 9371909846634584522782) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065200782) (lf 16509747233) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 66528305913909) (lf 135251876560946) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697059465) (lf 7379409277394614468624) (lf 114908697059465) (lf 114908697059465)) (node (lf 93694038668630720082395158) (lf 7896134300734210031662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401673) (lf 130851011411976) (lf 5973401673) (lf 5973401673)) (node (lf 68727732019293) (lf 9076870070726705397868) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 102815008776331) (lf 7895918118056491204636) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 9372062994310682837068) (lf 16980091067) (lf 16980091067)) (node (lf 6376054863) (lf 15570419726) (lf 6376054863) (lf 6376054863)) (lf 3211535)) (node (node (lf 99517413531813) (lf 8855419025868775440412) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167279687) (lf 1157555955648282638) (lf 179226167279687) (lf 179226167279687)) (node (lf 1117024664621220008) (lf 108861986488346) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3506497))) (node (node (node (lf 86321394720907) (lf 3277175) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703081) (lf 7822239234749645635624) (lf 7583703081) (lf 7583703081)) (node (lf 14027432137) (lf 1071965573770756166) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 16778215498) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 116558702772356) (lf 9297942718657935556624) (lf 116558702772356) (lf 116558702772356)) (node (lf 3825655849) (lf 9372062977818008420398) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 7305658327697637818380) (lf 1794139) (lf 1794139)) (lf 2089087)) (node (node (lf 12684861595) (lf 9297933718055750565916) (lf 12684861595) (lf 12684861595)) (node (lf 8523341855) (lf 9372081014206750490710) (lf 8523341855) (lf 8523341855)) (node (lf 778333) (lf 9076689875064563744782) (lf 778333) (lf 778333)) (lf 3522841)) (node (node (lf 1384489) (lf 6862963501421172195358) (lf 1384489) (lf 1384489)) (node (lf 972891882211819656) (lf 10335821850) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68726792233005) (lf 11006459940) (lf 68726792233005) (lf 68726792233005)) (lf 3457353)))) (node (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 7600896314765679738910) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5167996941) (lf 1157560355305472038) (lf 5167996941) (lf 5167996941)) (node (lf 13503584177088541573198) (lf 108862791794726) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 25840603750411) (lf 3473789) (lf 25840603750411) (lf 25840603750411)) (node (lf 12483723443) (lf 9298122875837170237480) (lf 12483723443) (lf 12483723443)) (node (lf 7852466261) (lf 1126029660020228204) (lf 7852466261) (lf 7852466261)) (node (lf 136905775554777) (lf 137455329034356) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 117659959279767) (lf 6862891440528599253016) (lf 117659959279767) (lf 117659959279767)) (node (lf 33539064487963) (lf 9371909859828724056118) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003407855771) (lf 82472901722126) (lf 138003407855771) (lf 138003407855771)) (lf 2105599)) (node (node (lf 87421577519247) (lf 7379535384781250838556) (lf 87421577519247) (lf 87421577519247)) (node (lf 401441) (lf 1157554855733985288) (lf 401441) (lf 401441)) (node (lf 1777873) (lf 108861718052886) (lf 1777873) (lf 1777873)) (lf 3211559))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 7896134291938117009438) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556239) (lf 14093918290) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132188794928) (lf 8781596026274342125606) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 26939175854093) (lf 5829873768000938803216) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622757) (lf 9150404811357684154414) (lf 12416622757) (lf 12416622757)) (node (lf 103367511432038939215052822) (lf 7305604282303086018568) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13946306041455445884986) (lf 9076870049835984470086) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 50031738724379) (lf 9298239960631389061144) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 9372026955618059157562) (lf 4094124085) (lf 4094124085)) (node (lf 14832853149) (lf 91268994875406) (lf 14832853149) (lf 14832853149)) (lf 3416479)) (node (node (lf 1319069) (lf 7896134290838605381660) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 1157516373229092878) (lf 2105521) (lf 2105521)) (node (lf 1630375) (lf 1071984264730230806) (lf 1630375) (lf 1630375)) (lf 3309875))) (node (node (node (lf 10403029131) (lf 3375473) (lf 10403029131) (lf 10403029131)) (node (lf 1071953480082833550) (lf 9371927861033094037534) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465225) (lf 17249026170) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 15570878534) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850316) (lf 9297870661063897497616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957911) (lf 9298086850338686091310) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901717) (lf 891787497976676360) (lf 8120901717) (lf 8120901717)) (lf 68727329366077)) (node (node (lf 981886983952629915) (lf 9297870667660967264284) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12684992669) (lf 9371909873022863589454) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 135249460641806) (lf 6375989279) (lf 6375989279)) (lf 3440913)) (node (node (lf 94569275629700) (lf 9298239962830412316700) (lf 94569275629700) (lf 94569275629700)) (node (lf 14430052551) (lf 10805755926) (lf 14430052551) (lf 14430052551)) (node (lf 8255299691) (lf 130852219371546) (lf 8255299691) (lf 8255299691)) (lf 3195205))) (node (node (node (lf 112710479093899) (lf 3408249) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702673) (lf 8043618178033072422952) (lf 11879702673) (lf 11879702673)) (node (lf 14027399313) (lf 15570575434) (lf 14027399313) (lf 14027399313)) (node (lf 17114800375) (lf 134154512400466) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 7600959357463881646096) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 9371864822732938641460) (lf 3825639449) (lf 3825639449)) (node (lf 67626341195851) (lf 97865930522636) (lf 67626341195851) (lf 67626341195851)) (lf 115457138711704186634616894)) (node (node (lf 8117414157133615939724) (lf 7600842270470639566876) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325179) (lf 9372081028500401651824) (lf 17114325179) (lf 17114325179)) (node (lf 761945) (lf 1107963581578166286) (lf 761945) (lf 761945)) (lf 3375389)) (node (node (lf 89462576903014139050622984) (lf 7379481342685233922078) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 58829174317131) (lf 141302814687258) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507057627309) (lf 130852890460196) (lf 132507057627309) (lf 132507057627309)) (lf 3195211)))) (node (node (node (node (lf 40133852274697) (lf 3359063) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 8855274911780210950174) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 11946696754) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194319) (lf 129753513033766) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961448981879765196810) (lf 3383707) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 33538661834789) (lf 9372080988917983051816) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206611) (lf 1126035157578367094) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854496202495295672) (lf 945853783786209330) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330573028833030774792) (lf 6862900447727854010392) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67623924949019) (lf 9372080996614564446262) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869909) (lf 6125012664882062114830) (lf 6241869909) (lf 6241869909)) (lf 3162371)) (node (node (lf 122606218043535) (lf 8043618171436002656284) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564857) (lf 1107974028146950152) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 129752439291926) (lf 1712289) (lf 1712289)) (lf 3326247))) (node (node (node (lf 900803498022609028) (lf 3228003) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1433647) (lf 9371873817837565493278) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 2105576) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856689) (lf 9076870032243798425638) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26939175837705) (lf 7822122127965194256400) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424759972) (lf 8043618181331607306286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 91268592222216) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 1099009158747635786) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50031738707979) (lf 6346391615862070296604) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094074909) (lf 9298113886230101524552) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 7748380186566983991310) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 319523) (lf 7896161312436369653788) (lf 319523) (lf 319523)) (node (lf 178126521466952) (lf 891801246435426318) (lf 178126521466952) (lf 178126521466952)) (node (lf 16175145129) (lf 9003083047152732979222) (lf 16175145129) (lf 16175145129)) (lf 3359031))) (node (node (node (lf 42334217674763) (lf 3482023) (lf 42334217674763) (lf 42334217674763)) (node (lf 1450033) (lf 6715398561528040243240) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 1157554858552557618) (lf 5436448785) (lf 5436448785)) (node (lf 138555110105300) (lf 135253218738246) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 12147990681) (lf 8855193839290336739344) (lf 12147990681) (lf 12147990681)) (node (lf 105015642841239) (lf 9371900848231422787630) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901657) (lf 9224047653772882788364) (lf 8120901657) (lf 8120901657)) (lf 114852675792889672121417788)) (node (node (lf 33537051025421) (lf 7600815248872875294748) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 9372081009808703979598) (lf 4228341807) (lf 4228341807)) (node (lf 17114587355) (lf 7748434229762512535566) (lf 17114587355) (lf 17114587355)) (lf 3211543)) (node (node (lf 30239724216359) (lf 6862945487022662680606) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 127554154577942) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 9076689881661633511450) (lf 1941613) (lf 1941613)) (lf 3342661))) (node (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 9298059825442386935848) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846528083) (lf 141303619682378) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16712130743) (lf 15973810286) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447049751) (lf 9298059812248247402512) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639513) (lf 9298059833138968330294) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 15570403340) (lf 50033349713947) (lf 50033349713947)) (lf 140204578889919)) (node (node (lf 52228882915351) (lf 9297942725255005323292) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 17248878625) (lf 12819226783) (lf 12819226783)) (node (lf 1056849) (lf 8781713106670514438158) (lf 1056849) (lf 1056849)) (lf 3490077)) (node (node (lf 128104447402149) (lf 9297942726354516951070) (lf 128104447402149) (lf 128104447402149)) (node (lf 58829040082955) (lf 11006910500) (lf 58829040082955) (lf 58829040082955)) (node (lf 131957301805228) (lf 7748434241857140441124) (lf 131957301805228) (lf 131957301805228)) (lf 3391821)))) (node (node (node (node (lf 1188989885655154697) (lf 3359067) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 90673421238059478307602444) (lf 7600959365160463040542) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062970472298815628) (lf 13288611910) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17114718415) (lf 137450094542886) (lf 17114718415) (lf 17114718415))) (node (node (lf 87420906365067) (lf 3506559) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740197) (lf 9371864818334892130348) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716114) (lf 78074452492296) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827377979451) (lf 8781596032871411892274) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 101715094462601) (lf 7527046284777389129752) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001394393243) (lf 9298086856935755857978) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369941) (lf 90169483231246) (lf 8389369941) (lf 8389369941)) (lf 3227907)) (node (node (lf 8191210140627843104910) (lf 9371783744745506291740) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 9395511308) (lf 1548473) (lf 1548473)) (node (lf 2023657) (lf 137449020801046) (lf 2023657) (lf 2023657)) (lf 3506473))) (node (node (node (lf 1138699) (lf 3457387) (lf 1138699) (lf 1138699)) (node (lf 61027123585063) (lf 9298113863140357341214) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532684431) (lf 17248927854) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818463007429755056) (lf 15570714674) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 82209907429036952849055752) (lf 9297861653864642740240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 8855337970971087274030) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 9127411720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138555311210682) (lf 9076870056433054236754) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 87421711769739) (lf 7379409283991684235292) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107741) (lf 9372081006510169096264) (lf 8389107741) (lf 8389107741)) (node (lf 6376087639) (lf 97866064740366) (lf 6376087639) (lf 6376087639)) (lf 3293449)) (node (node (lf 10773132750418941878306) (lf 8043744272225569259548) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1630279) (lf 127554154512398) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 91269800181786) (lf 136905372803273) (lf 136905372803273)) (lf 3375425))) (node (node (node (lf 42334217805837) (lf 3277173) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703017) (lf 7895990182247599030312) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 127556637696070) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982617780) (lf 15838576714) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14295474309) (lf 7527055287578597376016) (lf 14295474309) (lf 14295474309)) (node (lf 7010591510958326464662) (lf 9371909855430677545006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 90169349013516) (lf 14564368585) (lf 14564368585)) (lf 9445872513900345131196)) (node (node (lf 10478164998020239958042) (lf 9297915703657241051164) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228309023) (lf 9372026969911710318676) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 9002812826777043746830) (lf 14967038111) (lf 14967038111)) (lf 3408153)) (node (node (lf 100617059377319) (lf 7895963155152276619294) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039095304) (lf 1157559254720086038) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 59930564993069) (lf 8781397866791225835556) (lf 59930564993069) (lf 59930564993069)) (lf 3260743))) (node (node (node (lf 7526974222789667537028) (lf 3219847) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 8855364989270316662824) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 141303083761772) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310192311) (lf 130857722298476) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985504407) (lf 9298086833846011674640) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622839) (lf 7896134305132256542774) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 135249326424076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445881521099733975230)) (node (node (lf 34636696838159) (lf 7379517370382741323804) (lf 34636696838159) (lf 34636696838159)) (node (lf 516153) (lf 1157502079175065608) (lf 516153) (lf 516153)) (node (lf 1827033) (lf 84672461881366) (lf 1827033) (lf 1827033)) (lf 3490079)) (node (node (lf 128104984289445) (lf 7379517371482252951582) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829979607051) (lf 11141390374) (lf 58829979607051) (lf 58829979607051)) (node (lf 69826572574827) (lf 127554355281956) (lf 69826572574827) (lf 69826572574827)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p28951 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5458982670bae16542c885730992134c3178b0f15f2214c398879b079e07cc00983e68f171c3c38a8b1304ce1c4c58a82f50e2217cc2fa85d70e0a16541d883af10e221d4398873310a61e7431781f308ba004c475872d80f2034a392c643099e147c34584911f2221ba1dbc02b0e2a1c442f9840b0bea085438788a30e262c5458b8b0d076e126c64186450e4a0ef21dbc70f0e262c5420588a30e222c5c38a85a30b3a171c1e983b70526191432c8c0d19223cf464a85cf1f990ede38788a3076e1c963eb8f23038900ae77b802a8e3b1e240dfc8230fa900ae3878713162a00ac57c84d30e2a079c38885f3081617d410a88a3162e0eac7e98aeb1efa071c148830d0e3a190c58680dd01c2248c4c6872517f206fc3c5872d07791c96388870f162e0cfc2938713162a0bdc0d487150bea071c1d585a31f62004c08b875f0e5e1dc40b180551f951c7664185a30b3e16746068c9319223cf464a81db0b9e1e3c3c9871d0e4a21f443386b30cda3f5627384a1090d3f4e3878713162a2be426987151626116438885d7162e1c141d7839d0c8a0bc4641868b0b4616744388c0d19221cc4429862f04760934559402b8b7a1c3c38a87110bea3f4c3898b15162e320c322802b15d53f4e2ca85910b7a3f4a015c7150e220ebc1d585f50be6071c109802b000a01c47c347678e6e1d9a7e9c3e50e261c441d783ab0cb216bc0e3820a9fa30ad432c4fcf8a4e058a7e6c3b90f9b166c3e6887b10653f2e3888715075e0e9411785f49f930c9c14848a58ba21ba4452859a9f8f01242024fc580a2054a7e1c7150e2217ca7e0c47d100f0004403884b0e453efe193814a9f7b063c0a6473b90f61cea7ddcf1303b93cf6388870f0d72143c39047978f2e3cf41e34fb980a200127dbc70f0ac216627dac52f028605ba0a3c36d028e067a7d9c5c10d2d3ec613981c70411259e7d883350662259a7d8c963067a26727d7c4c90e160bac1ae866707261a247cb87c29f5b119c1f34fab9f2a058a7d4c39d0b06067a0a0c14100093e9e2bd86ef112a20927d2c72f1f471ecc14e4fa1809e00127cfc531083918fe38a863e957b1f041c94a1f8b4e111a4f7ca1f011a022c4f74a1f943e022455e42df85c616b416f4f9d809e01f27cdc73710613e6612585a904a13e5e39888709f2b15ec3b8888b104d295e536836514ad3e4e44587a28a7306bc29c807b02dd3e46445880c905b1cd4416857a8ff720bc3fd4895912e22523abc87f0ead3e3e2de82129f1b16f41f5476990ca1da27c5c15501c90b5616a82909f13171434b4f8784e60d240e3822e9f0b0f9c7c1c5a107d53e060d881250b220eca7bfc163053a1dcc43987b49efb071c1a482b69ef7084c7bcc5a304113dde15781d29833306460b83b29eeb2ffc60083b29ee70da41944f7185520a3a7b7c2a901c904960d88124833306b41b68198900b3cc44024885904622127b6c09d1eca1f727b5ced10fdd3da619f8f5e9ecf02743c8c7911ecb21943a447bb912e1eea7b1ce690b3a39b2703c5a70b42381a7b0c5a70b563a22379c7070de53d7e38485270726058c3e08f5d91161dc27adc39310aa215c3e24f598456074a7abc88b10a13d5643288809ea715ec40f88971049205e44b88169ea3213c3fec8970ff9210643d88409e9f0ad40e94f4d9e26076241ac8350b352cc63c9875990961d62356c7150e221c3c5ab860316a91a9e1208bb48d47001c21046a18e221c3c35086a30d521ab45b546a18e221c3c3538b2d0d422cc2353c6a70d362caa79ccf3907891f8641187e08e3f1c7c0004f4b89420ae4087478d9dfe1e327a4c04d1e8f00340024f458e2a1c4420484030b9a102c2f98c3a8e431c847a1c59d186d1cb639687d68e530004393c7290e4d3d0639687969e7f1e5c1e48f3d8e5a1f8a3a3c87f0e8d3cee25b810e9e731f8441187949e6f00440024f35879211f4799c7db10fe200a798c8650fe11c86388870f0e421ae2797c3bd1e5b1f3438c87178e2e0002781c1b71e053cae2e4859a9e471cb43c548398b3620e439288071e453ca62468f2788f63c961de88019dd22002791c48d08f53b8e0008ee303892c06306860316013c360db8f0c9e4312947884f1f9e1e11ea404c82310113c7602e8ba89e333c642cd4f1b8b3611ec78cc8391e2f212c4034f158022074a789c59b0f1e21fc41a4f1188fa0a24787c80910461eba786c24103b93c2e0db82c11deb166c77a82889e131c5438985950b2216841f385c69e0f0a143d5871d0f1e076a782c2bf17c13c0e16082889e0320e42cd4eff90f61e0a77ecefd1dea166a77ec299050d1d0643d87409df717347774ef99da61fc277bc7130e22126c32b4ef590721eb642587ac9d9b219438f4721987e139c38a87111d9a17cc39085d118511c8620584e70e412b9e3348ae68e433bd43908edf906e3b7a77ac7f117d230a402584069d9b06dc7664ef39dda1022778c8230fe53b367668be9185230ec025840d1ddf101c776ced90fe13bae76d87ee9dd321ec3e64ee7855a1962772c1c300023b8e3c1887b0e2d3b8602680049dbf06dc2cd4edd906a3b6e43f87da9db31c8476bc8370b352a9e3898711154e2b343228ace9dab12dc2434ed390ca20da768c87f0f1d3b3e0db8c009d9b172461d4ecb836e0772141c30d03720a0a764c1b90509) (q (ReplayFast.packedGroup 6 0x6ac0b0805503761c4c5a3871116921c14577833905e22bac496829d0f661ed439787310e9a1f043b980bb072628b47e789aa945b021c38987110e1e0ec40b280d91f52197c516817917e12bae389870f168e135c178871116920ce438a8b4508ba09a40d5816100aa06ec382858307620e7414e87b30e5e1d343af87c10176044c1c9808701de05fc0d08a2c9537135c08b41c9856a3c520b0cfc30e261c3c5a3871116921c545a28a9b15de072457581c702c22a7c4d585e3191603843218b4295d73f0c1d783a5002208cc0e741c98e1e2a6c15a8aee82c31c3c54d8aef15d63f0c3888b490e2a2d142ca83b1075e071c0e48205153e034c0b088fa95373f0c389870f168e1c445a482930c8a2a6c32c8c8a95f32be46054a9b8e1e1c445a48fc30e2a2d141d783a515352be617082c100552bae1d28fc3075e1c3c38a8b450e222d2463f8a9b8bc608cc54f49239066166a475c59b1df21012438c7130e221962429c77111161d7a396c73310a918a61d783a50c52072c392c007046918a61d783a5000a060c0e3803900d208ca0c1c3af074a08c20b0c155042a178c02c8085175100ae38a87130e221c3c3828b1716262c543148af908b2134c0b0892303520bdc3928a9b04c6178c31788530e621d8408b802b00aa1c3c0b089230c522be42ca83b1075e004c00b80d311d500ae3878715162618a457c84590e262c543888b170e4a2a6c2f1870504c618bc42a873310561f1442987310ec221443978771192200ac645864515d6058449182f703522e3c26980e10226060c4c647258e1e1c545898713162a18a40158711162e0ebc1d288710c8a2bac3928afb0bc231fc11887150e26071c2e347258e1e1c4c58a816112460bdc0d4862915f2134c38a8b1308b21cb4784805500f601e44c688eb04d21c943a6874f0ea21cbc39887330ee21d843e2882b03060452784c02b0b2a162c2104c938e6e1e82438c70f02c2248c6488715162600ac3888b170b2a162c64585e115f61cb443884208e5b1c3c0b089230c522be400980170e5a23aa0b0cb8f0e1e1c4c58a862915f2134c0158711162e1c141d783a51e12324c06e80d915d6263419c82f10d16058443782350e5e06ec7d14c93971e1c3c3898b150e22324c58b4f0999222e3c387871516261c4c58a802b0e222c5c54d85e31916324e3228c9299232e3c387871516261c4c3148af908b21c4458b87050c8219646488a9b04c6178c19e862f10a21cbc44486d90a4e03844c64c919e121c4c38887150c5219642d185c70c822e3c015870f075e0eac1d28fb1038e004c11a8c9110e30154387871516261c4c58a862915f2134c22c870505ee1a2c438873102c206a43a7898d00ea23ac13480be82c30154387871516261c4c58a862915f2134c3888b170e0a0f3c0b085e111d601e457d4f098c822e3c387871516261c4c58a862915f2134c0158711162e16542c58c7f0bc6178454d8afb0842015403c807b11d626340b082f705e2248c649c0dd15d52e3e3878b0d0c522be401585950b160ed420d8afa8c5316542c8862900263e12504c7130e22195a0b0c7110e1e2c5c19f85270e2a2c4c22e826903561c4c58a870507621a2c43788710e5e1cc43b8874f1052058405d857b024e05ec0438fa914112c3e2d7821094db02fc43ec74f0e621d8408b418381de1c443878b170e0a160c1d8839d0a4e0cfc2bd81610726060c093819d141118a6015870f0e2a2c4c3888b170b2a162c31485e30bc22a6c57d842100aa01e403d88eb131a06ac1348527067e1c943a6872f0ee2058a392c05500f223ac0d587248c5300ac3878713162a1c545898711162e1c145c78c7f07c22c3c31488530e6221c4536887d161a190c632c4cf0d1521f63878713162a00ac5c78a6d18fe0f8463283d3091221f426483c707762de677487d894db0bd417b8a6d0066248a43ec02b171e31fc1f0870f0e2a2c4c587862910a61cc4438876116f21c4c58a8711162e1c1434586890c8a21f45758115192118a6015870f0e2a2c4c38285950b16160c317862908aa114422e85fd15f62c14475842101821122587c26704d229b401888ea90fb03bc330802b0e1e16442c18c7f07c2319426184ab161d1c9622e80be80571c3c3898b150e2216442c5802b0e4a133c26b8b0d1246127c06e86588e4b00ac388870f0e262c5458b85910b161c943208643093e2c32392c5d70e1e1c4c58a871516261c4458b87050b2a0ec41d78725131a069c293833f079e1b641c582f505ee22244488a6d12461cbc39a88510eee18bc0b1845908ba015457c88eb0066034a392c7150e2217cc2fa85d70e1e1c4c58a8b130e0a1c94345886f10e221dc39787310e6a2224429876510fa248c0d4811700261cb447588a384d21174317487d8e221c3c58b870501b2035c5868aeb0a3e1e2e19c86d88e4b0bdc178892301ae2baa1e7c33f0a4e1a2c36c886f076f222c444402b8e1e1c4c58a802b14da0bd423987150e2217cc2fa8b170e0a1c9458683b70f160f3c345864515d621f4451872d11d60054648c0dd12451cb62ca83b1075e1cb2451cf09171921f638787151626099c3898b1505ea175c382801303e61e6c3ce87310e66214c3b1862f0af2116422e811715f223ac0178922879f1c14388870f162e1c4c58a8473005629b417a8725076e) (ReplayFast.packedGroup 6 0x3845af428587560a1440983a5056e07d42d18a9e850b079c149870f0e2a2fc4529871316da036449882f709ae06a43888b6f0e0a0eac1ce8641056a060c2058be1050a03c401582e30cc21a1c437872f15d62222142c70f0e261c545b682f709ae06a4453871116de1c140898bd3179a1d7c3b287b30e5e1cd40e1851f101a21dc3c184910d0e1c6423986610f522bec1424be183061904006870f0e261c545b680d912620bdc26b81a90e222dbc0778113000a1d7c037872f11132744293833f11112bee38787130e2a2db42c8858317c2130457d4a9f8e1e1c5440985950b220fac59e85af153d1f0e1c981150f863036439876097e3197c7a34bcb93a2149c5fd885302252b963e183928cbf0ec4026865e9027003400287150e221c3c1d883af073a0134027881304963ea45728a53011224240358069162b01d42fd8a6d925a30ea409c7110e1e1c545b7858b0b060e941ce804d009e2ebc390832d0a2a2f2c59786a516d11ede0d48a6c88371d84439874e84bf2d7c0708af0830b1cd440940d980aa061400687150e1e1c445b787050b2a162c002804d009e03644e881a70a4e0cfc5fd87770e6a22443cc825f0db2060c2eb841a8f331c44387871516de1c4c5b686430c8a2d7c06e8af08e73225c3db425f8e221c3c38a8b6f067e149c1d88fa914a603bc3898b6d0e0a162c2c183a5073a2fc45e4812b025205e45b48b2f0a2a0ca434c872104fe1b54606888705b21ce401587b705d60b1a0c2c3af07560e941ce81851f010366388870f0e2a2dbc38980d916d90616003800507621c44387871516de1c4c5b68583073a01340d08a53030a274406cc0d9162a01bc0368b5f00ea17ec551864303df179c6454185834a013c026801300aa1c44387871516de1c4c5b68705075e0e941ce8527067e2fec3b8872f0f321f046468aa3030a2a5417a825f07260d8c1af835915ca00ac597824b1ee6075414581ef037a2bc20c2c70f0e261c545b68033005a2cf4484826103093236388870f0e2a2dbc29381a500aa2fec3b8872f0e9a013400983af074a0e740348071121201d422b80bf04b609945728a95049607d47e18230830b1c54387871116de149c22d870509a6069c413857b0a962d943e0874d067e16441d580bf0176004c00b818512620e4c09282eb020600aa62cc5950b161072444c7050b2a162c3b8888917f61b6402a85d70841315e43b8c45905e1d92607c25d0c5d302e081812497f70cfc0b1478b8c8a1e2a5c7c73503521d9408b4b478e2a1c442fa4b4595f220925a1c57b16671d8443988288e671ccc3a84b0f909e2be644b877895df045c429816294131eac431c87f10c5060e0c18a08945b0c5c77a49ab83ea0742391c723000118a6161802a830718a42d78af90c5226ac2d5818293571c4c3888fd0830701d438a87110be6060a32fc04f1f51060e0c18a2c8c5316542c8862907ca167c32f4871836e3c1a32fcaf90cbe168c24d80750e2a1c442c8858307560e7425e82e100562b144d588710be628b2562c119021521c638a87130e1e2bba314c0750cbe3f0c4388009056a037401d81e7052618a4002892d007e2fec47dc1b51dc9197e03a87150e22197c47d8a9f0be616442ca83e7158a23ec63f4a9f953e2e3247dc5910b2a0f9c38a87130e22171c7e888fa958b1c54388870f167e178459e465f8b42197a0c1c183125b1c54388870f125a2b145b74af98e261c447734a2d98ae32341d5839d15f1197e03a87110e1e16542c883eb1f8628b45878c7f0cbe0ad406e8b330bc22cfc1da8b608cbf1c4c388870f0cbe036c0e88b330bc217940c18aa496671c54388870f16de060c4964b0f875e0eac5874a2d875e0eac58785950b220fac388870f14f231fc2f08b3f126628b454b4b158e261c4406c80d70cbd2bbe57785e116da2bee3338b6495df1c4c388870f16e2199c5b34aeb8e261c4432c80e10cad2b162f28aa4925b1c54387892c953f0f646304a798e2a1c4c2e3870f12622a5459e8a2d80362e324d5cc591e0a303a496c5e10bce2a8a47dc3af07563de23d9c3bd0e3a070a3d1c7370ea90f0e0f68c08867b00545c6426382e62f0203ac07504c63f0c0c142639f861c3c3888b490e2a2d1454f85e31875087e1e181619dba166a03ac075056a087a03acc370e1e1c4c5a38711169231143218b43043e058438a8b4500ea29e413382f500aa3f0c1d783ab073a168c2ce859f049a2b1461d86cf0552038417089ab0056069c1ae8f5e843f01d40b0800f03a101d60b0805503761c3c3898b470e222d2438a8b450e0a01d459984d308b2087c54f81c715de191419c82f10d163e94437421f84c6178c19e821f0c5e3d5c3d1407582c201540dd870f0e222d2438a8b4500ea004c01888fb035609a422e80bf0e9a1cbc3d187b315de071c54f85e3067a087a3d9c70f00ea00cc496803111f61c4c5a3871116921914575407582c2003c3878713168e1c445a480750c8a190c5778b43038e03842ca83b1075e0214041804d01a101d60b0800f00aa06ec389870f168e1c445a4859507620ebc3d988fb01a2013403a89ab0106149c19f81c715de0bc40d38f7e80eb05840078fc30e1e1c445a48715168a01d454f85e31e9e322a3d9cfc30e1e1c445a48715168a1ecc0e38a9f0bc60ad464547b38e2a1c3c5a2845d04d2))) (q (q (ReplayFast.packedGroup 6 0x2f043bc8c608eef112412987768ef7094c574477998e2110c2158b568eef1c443878b57015e2ba430287110e1e2d5c38a8ae90c4a02345e3477190b21cd641787528cbf09a422e80ba867b242c19e8a9684c71c44387865f009e013452a826317dd0df620984211691062e638851317de13dc5b5418385ea0bdc54b80331265057677b87110e1e062c0c187350ec20154389858b0b060df4575865f00d6274c2898a55121605745b54751823224ca0c5c18b11110df632c80e30cad062e0c1807180e23d1a0adc1ab0116153c05d874b0ea2225c42b87790eea062c1be815a82bb02bc22e826903561c4438787050b2a160c28e812b02ba2fb43bb8771105e222c42c874d0c5a02ec2fe842f010e111c5ab46438a4e2fec32186d88ec3013c7a34737896e04220c3c7150e22061c03a47358b2a162c5a384208e6306a417b84d70226315c34546458a4e0cfc36c815f0c872244267c82f0eed038e0718004828305044e6899f026a25420a0c141143a04ac59644c9855a0a3a14ec7370f01097e7ad862e828304bc0948a4e81b3302464282c118a902d615a822e815f036444483a501b2162c1d8870f0e2a02bc4e880b50012097c0b7871116de00140a08fb5165e2da435286bd192902d614e80b4883f3ee40b740b58e1e1c542ca83af07620364069890904be162c1d280af13a205bc0c18b95175602b45e480b500a22a5400a893101aa001212fc70f0e2a02bc4e8871116de1c4c5b686430c8a097a05ac70f0e2a16541d783b101b2034c48480b5074a162c05789d1030605bc3888b6f0e262db47c38af10c8a2e545d580ad179201440028011045d02d603a80d90e2a1c443878aa30bf624b478e40af81b21c44387871516de1c4c5b6859507620ebc1d583a5073a02bc07780b501a63e044848931053a01d402d8b7f002a2a540c18bab0c8a2bc47c381878bf624b45d440b58e221c3c38a8b6f067e149c3898b6d002613245af841f016a24c426b8760816b107c388870f0e2a2dbc19f8527034e03643898b6d0e0a16542c583af074a1e6406e8af102be1dcc3bb87310e6a1ed444880b50db206ec2eb8235030d107e05780ef01b21c5438785950b16160c1d8839d024e0674529812b16d2144c20f89310f323bdc5d58c77083a103c03a44c9815e03bc388870f0e2a2dbc19f85270e262db4382858b0b060ec41ce8643099e1dec093819d14a604ac5b485150a261a6423986d5111a1cc4264477b8e1e1c4c38a8b6d0e222dbc321833f0a4e069c06c87050b2a162c0af87770e6a224436c841d00ea060c2098baa8ec3069c17b811710a6057a397c00900091c660458bc285bf0eac1ce82de8993203c248441f8e1e1c541ce8583015e03bc1d8819d14a6164407980f116ca00ac23f868109810bae1d283af045e1c543888b14815f1c4438a80af0be60a7606c8c58815f03642ca858b08421c3c38a871116de02bc39780750ee2149c0d380d9075e0e945fd805f04662a8a0f7c5d70b2a162c1d783a50466061e20f892d00e903fe25c82dd0d0502d632282f1053902c60d38162815f1c3c38a81a70e262db43af80af1262135c17b8112815f1c3c38a80af15e21c4c38880b10f32037432b8bde8163036438787150b2a0ec41d780b11212046406940b18e1e1c4c38a8b6d03de2d9426488270ef61c445b78527034e0364382818706fe0bac01580ff0232294c2a5857b031a02d40588b7e830f21bc3878715015e2bc43898b6d03de2d942648719104e1f043bd871116de0cfc29381a701b21c141d2839d07261e6408c86870cce00ac07f8a530a960d642bd8b2f05160ca40938761030e02d45bf471987161c3c389871516da1c143cc868a83df1c3c38a80af15e221bc3898b6d0e0a040c01582eb0f3203746328b5e815f1f043bd875f0e221c3c38a8b6f067e069c06c871316da1c142ca83b1075e191417881ef12621c642b484c909a62d9459e88a70202040c529802b06be0e4c0c68087019e24240578812914f03645ef888998b2060a057c7150e1e16441d5838104ca02bc54a818d0066294c080812490271c3c38a871316da1c642698b3d09922d942b4875f03de24c417887c10ef61c445b7833f034e03643828b9d0202040c529802b06be0e4c0c6826501662a540198b7e8ec3209c3bd87110e1e1c545b78527034e03643898b6d0e0a16541d883af0cce00ac07f8a530a9615ec0c380870162033c48447198e1e1c4c38a8b6d05e21c445b786450e0a21bc34542858b220faa0f7c2f1034e135c08940d98e221c3c38a8b6f0e262db402a80d9126206a426b82f70e322f2c00680050e221c3c38a8b6f0e262db41428af10c8a01b40378aa30bf601d40c181ee8e331c5438780d912622fc452980f316ca03bc3888b6f0e262db41428af10c8a003440985910b0616b426080051f162744036806f154617ec77b81ef00e90a164448285001a1c3c389871516da036449882f709ae06a402a871116de0aa438c8005009a229c08b875f0ec21cbc39887710e9e2fec4e8806d00ce01bc551890900ea098422b80be914f1c54387859507620ebc1d580130426034454a8015121122262d18812850b204c2d182848f531d8c3cec8570f390a1614287a9102616542c885af07c920360d48aee8f53003406c803b14f11c66388870f0e2a2dbc293851f13a2) (ReplayFast.packedGroup 6 0x2d42013c6e9004d02be2c585830a2a0e941ce832d046e313c6148be90d4213ec0258753187e02bc7a287f110ca20dc3aa86ad16391d5661f8c290e1e16542c184410b56229462546ad815e1c3c356869f16a51d4e02587150e1e16a43128ecf08463bb47a247518e221c3c58e8b210d3a2c7a013c70f004e2b843528aba8e931804472808b13e91c6654e869f154102be3068605015d1a9e46f88f9012a2322316c1b71e9917ee2f288cd012a238a2f2c08b011a27ca2b9c7150e1e28dc519860313e1134e5f48c290e1e162c2c18c4f0a2a13ec3748b5280eb01d461b445593de23ba03ac3af07560e941ce859d0b42168c2cf824d187e30847ba8c4b08aa2e8c61487150b2a162c2c18429081e110420e8b4100ea180c5614455987e1c3c2ca8583009a013c6148447176a1a9c390842f15a21ba4627441f82e602740008ecd0e910f860d382f3022d0f0e00b826100b21eda1bec70d04ce18ba067c275019d0cf62ab870285eb157425e42f1955e2b9c56d42eb85ae0a441b681068537119c2958598850b1c34316426384ba18aa0f7c6550a661b820c5c711060a1944349418787660a7c1174181867e1b5a0bfc56506f6167c38141638af62d140c6415d802207420adc1ab00b614940b14077834e0cec02c816280df126c242406b85ee135c019c57b1666044a018c0c503fa00e2013c031001a3b8401340318b16165420e802700621c4438783b10b160ebc1d28b491f8608cc552818705d6017c005841f13a500c6388870f0e2a0ec42ca83af074a034c4858c59006217cc11940318e1e1c445a48aa500ba061a017c79703b500b60d582f709ae21f405e4027976a009c2d0802f005a1c4438783af07562fe4019893300d62e34109803107862a5a019c7110e1e1c4c5b884d7006501ae01687110e2a16542c583af074a002408c8bd9000a098c0f7822f083a17ec63f403380d6004c03b803280d700b4388870f076216541d783ab01a2084c19e40338e221c3c3898b7105ee00b45fc8b7707a622a40578705171a045c3a88765105e1e7c42c862f0c5a17f40378f2b03aa20ec41981f1104621ec3ea8783077217940e0402f804e0efc388870f0e262dc40578b3f08b2134c01783df0fce215c3b1803316ee01ac49982f7022d01ae387871100d62bcc057871316e22cfc017803316ee2e3422c84d3004e0efc1ef87e510e620a438283b10b060e7408c80dd01ae06845ec8b6113a629540c085210af501ae01780af0e221c3c3898b71167e00cc5c6802d00122ddc0ae8c8317f211642698027077e0f7c3f388570ec61fa441787c70e0a0ec42ca8583075e0e74178829b022e24cc08c800503422f641318a5502fe033c1c98269121500ce2d08026805f1c443878b3f005a009c1d88595075e0eac00980d11216006454b85a1042500b601387110e1e0ec42ca858b0b060ebc008802d01a2242c01780330b422f040568ba700d63e840c58c7a8067009c2d08595005a0a12018c5af004d00be5c3802d83761c44387871316e2004c0168751006600c40178a9712660bd40c181a909ae1ea408b40338e1e1c4448581ab005a01dc3a8801303761c4c5b880af0e0a056c2fe862d10aa216c42b87cb0ec61e840c18a97006624cc17b8a9a83070bd40f9415b804e00b41f085af00df32045e087110e1e0ebc1ce806f181100b60098011004e0efc388870f0e262dc40578705075e0e7459f845909a60f7c3f4882f10b216845e0802d121600e413481f50c5a30242fe806f84821dea016c7110e1e2cfc00883b10b2a0ebc067802d00d7009c2ca858300d6287c1e8402d8e221c3c0ae85910b16127c0168b6080d7009c2d08011096e00141318bd8805b1c4438783b500d62d22013c02d0e1e1c442ca83af0762009c068890b00de2f045c680ad174d01be38787110b2a0ebc1d8802701a2242c2d18454805b1c44387802d17e22952016c7110e1e00b44e98055015e16541d783b1004e0344485845d04d2162c2c1844316ae022c0ad8bbd024e04ac5b58515177210a43908bc70b522eba033c7550f961faa016c7110e1e2fc452a8f470e1e1c442ca83af0762009c068890b015e1c542c1806d00de110c55285fb16922d5c2f28718804f1c44387871316e200b40c1802d0ea21de403b870f0e22009c48581ab0026019c4178753017e0df442d87cb0f421d943898b710ae62a5c0198a9b12650df602a80af0e221c3c38285950b1618bc2eb837c8ae707c40ea84558b3a1dda033c70f0e22009c485802d0ef201dc3a880130e262dc405787050f3e216431685fd0eee07540fd8a9705ea07c2013c02d00261c44387871316e20ec42ca83af004e033c018802f152e24cc17a870f0e2201ac5a4871316e2135c02a800500ce01a44e98aa50a4a1e02035c06b000901de00987110e1e1c4c5b880af076216541d785730ae2117422a890b1692033c018802f00f201dc02a8a9712662a944e982f50f030cec4064779805a16542c883e48ea302bc388870f04ce09a454b8031121500b6388870f005a1de43a847778b2a160c1d7839d0eed1de60888778805b00b43bcc009006e00142ca83af0762033c388870f00d601a45a48b4714d900b6388870f0b060e741d881a114aa1c5438987790b8e07ec016890b176a1c4438783af073a02241258ae88ef31c4438785830b2a)) (q (ReplayFast.packedGroup 6 0xee240cc4f708f9204e21583c8901f18ac3ffc72d0f351fe6336847d0dce139c36041878692061a3fbc1a71f550f0e22d83c28e9318343a4406b835201aa321c1a70c850f3e38483ce8e1f069c7af417f8e1e05fa322c1a70c891fce0d38f6887c313441f042638e1a098a0c0c70903011e2e385878a8fe31c3460747138e263eca3f5c7131f111a2e385868a8d131c2c344415f834e057a377c7070ddd1bc638386f08ddb1c1c37646878e161a1a369c7090da507060da81c0838706d40e140bf835602fa05dc1ab017518be386862e822f06a408b41138352044a08ac1a902291b5638486d48db31c2436c46d18e121b4236bc7090dad18ae386862a8fd320bc40d47bd905e1fa23bfc82f0efd00063de80008f631ef43d8476d8f7a1db23aec7bd0eb91d163de87448eb7208c3ad473f90461cfa2eac8570ba91f9e42b87fe8fb7215c3fc47a790ae1e9a3eac87310311f2e439880e8f7321cc3dc47c9911620823e3c88b0fed1f1644b881e8f83212c42f476b90961daa3dfc86510851d0e43287428e7b21fc39e47a590f621722eac83f0ba9166e41d859a8af720c42bd479b905615ea3cbc8290af51e3e413857a8e5720942bd43938f8e0e4a38dc7c50725000639580008e231c6c0004189834a062205ec1ab01790a1e0dc828683b706dc0ed41d9836e07620c6c1a50319116622c837c867b1c3c19e41ef8e2207ba067c1b3019d00c600580308cbf06ac32f47658e1a228a3a9c00b1355137e26f8fac828f06b40a3471588ce3e7a069c1b301a503460d980d082df06bc0b741a1835a06820cec1ad033918f638a863c8c771c5431d46e58e221b9234bc7130d2d1c0e38787028d2b1c4c34a46938e261a4a0cdc1ad0335067e0d6819e8e031c3c38046ff8e1e1bfa371c7110dc51b8638886e08dbf1c4436f4539869e14e2398c8730f351c1636186be8d670e4c2bd8f9b0f911ab60b281508d431efc1c9462987261f2c3e44595831e3f122c1c5d30b96397a225c0510d410bc625282f0888b166c769884884ab112c2c08444849f093c1cc8254883f011c20f45738096134e2068efa8763173c35643af912e1e921d5cedb0f090e960db802e873b06e478842f189ea3cd216fc6b3110a1fca081c5cf0dd21e5a07fc0071f4100ae25583c8804f1d940158027010e0ebc1d5839d049603fc16f81030b4e16842d586290fce0b8417842df80561c4438783a5073a1aec35c850f0651040e0138f430fce160c2ca808708920ebc1ce824b0e2a1c4438783ab074a0cac3e08ad1159e2b2c55a82df0d3e167c64c82e10fe103fe3a9802b0e221c3c7a180ff0206143c35c41038b061654013808708921c3c1d7839d04961f9c3e08ad10e222b3c38a8acb05be167c0818c4a85bf0ec460441038b061654013808708921c4c566870507560e7433087f10fd60b7c17284d3158e03bc1458103154e1cc449044d38e221c3c5688acf156a0b7c34f8c130f5231b207fc02b01fe3cf460040ff804e3d0c3e085830b2a021c22483af073a092c07f859f187e134c62543b1804e1f040158f3d0e261c3c2d88c611902322463885ff0d3a012420487ef10fe1f6c3c783c91e1a128415c868281ff160c2ca8027010e11241d88fa900561c4c38785b119021f545f7857302e603fc5ec47f195521fae389870f15a2199456647e59096219a0e2c1b503891646425888281b7001406d810885bf1c4c3878ad10cc62b32015c75305be16b43f285830b2a009c04382df0b5211242c885ad097a0ebc1ce82510056168c3ea402b8b52168c0158c808fab1f5463047e58fca312a16fc2df0fd51f562198c808f831f543e047eb989616442c184bd004e021c1d7839d04963d0c3f387e50b061654013808708921c543878ac715b22b7c30087c18f8231a23f3cc01048230fa3f2cc31094a30823eac42f086631723e0c42b18e90a260dc82888f6b21fc3ed83c48f6706d43d946298b560e741d582e10b42169c25b862919111ea679f8eca8f433ce4765479f90ca21223ccc6e90d651e5e35987519db22202393c1b91de91c860db8fba83bb0774333c0010e4e1e5206cc1b9145901d62cd80010e4e20ea015c7150e1e199c5634027804e2ed43b287530e1e1c441d7839d07560e947ba872118521aec19380750b2a160c61080d90b4a093461f844108521a8401540d98e1e1c4435d83af073a0eac1d28f750e420c9c767807501b21d42178c2f1190903662d3859d0e1e1c4435c84e70d760c341d2839d0652143c62a8c61190a03647908c7a8f071f841e446298c5232123c0c18f021d1dee1e4877980021f6c43f871a8eef3c6423e47559e26076a013c027176a3d0c3aa87658b4630da3aac75505bf167c61b402b97a21c541d783ab074a0e7460c82df057e00ac5808aa88eab01d43a887538b4230da3a8cc4b075e0e7412683ab074a3dd461f8c290b2a16442c18c21088210a43508bd109860b9416284ab15fd1ab6374861281ab035408342f18e261c3c178462999022f6462a86e90c51199e5a7860316990bc617886670cca198c55646678e1e1c4c178802b0cce2b7a350c18f0151162e43f8846815f20f42cd40278b16160c1d783a5073a0cb428a80af189e30a45f484fb1e8630fc35085af0b5609340138c4a8d4330fc61487110e1e16542c18c21088210a43a88b530d3e) (ReplayFast.packedGroup 6 0x3b8225dc3a9035a0e6c0d8810709760422790c30d050d3c7e2508108856f0adc0744f1d836606b40514f1987a600da78acf151e12015477d8fa08e6f06b40d887369e2b30940258be49e231a3432c4f0997423c1e0228c249e0b30741ec8b848edf057c0c48af90edd3bee0068ba09df3044c6068ae49def0cfc36a4ef58b2616142d685af0985021604282889ddb003c7ac4ee589f211f2067c035007611bc0674bd5980a0b145ea4edd88561dea575c5d115d53b66134845d0509106e17b84d7022a106c05e4ed381120d8c0c64ecf85f609b40ef82109d9b0bdc34341a18aca068274dcecd052206660cc836d033e12cc74d4ecd86e631640cf8e9b8ab2121a114c4f908f5088e114822307653a5611082270765200640083ba869b0d340f74e93856a07426aec5ad0e05354e2078cee9933129c23c4c9582ca052a648c5ad1c8d32166428c91085e10cc7494c919d3610ac74a4c8d86f615940cf4c8b891203aa644c52d0dc5073615781cc990b35746a984291aa9320e2ab86b70dfd320620783b898ff2d3c36a4c7b8e7a1f3c1dd4c77855e31d6005820103a131c626c84c298db06e40db8c699c1a168c71f4b1f87b20ee22b0c561163d31962178408900b201423e4c618a56107262ec2fb18ad31661b981050abe068262bc27306860eca5e4c1ad03622f2262ac1b517ea06e460b8c4f802206bc0d88f6e9897129c79a4c3f835e06c40734c3b836606c400480348a6f17d42fb834d0a6e1b822b1c27108c618f4220825504fa158c050427188c61874138863c986f17e42fa84690c791d7607e83c90eba1f8a618cedb0e7a3b441e3802303b6128408882b9021530a61b6855902920672610c5d309f6102259fc1b7057e2cfa60cc67711f1304e26d8694981f12e424147eb86121faa604cf93043916d62da863e954f003407241478abe051a298c52b0a621212013c027154d05ae013816a91c7009c471431f804e0c7a14dc0270535061e01381868b33009c2cc43b3804e0eca600c6690c252fee5e58a4c97f304ac4ce4abb80821ca255ccab915761a7455b4861877a06fc4304bf18c9a11ec404886097df0eec38ec71d03852fb60f381d097d315441b38fa697c30d9c3784823891a208a5e8cbd107792f7e4d48a2b02522c6a4f5c50f0299279e49b89eb025e279a5ecc891099e057a5e9c7330ee92f460da87cc8eab06dc3aa4bcd857e3b2225dc4bb05c12f2e595812913952d5e0238b5681371d1c04d4bc985b2041a5e3ceff03852f0e27b847a9783012c2044bbd9f2e1e5a222c44507612ee61e983ba976b3c043d68ec89057013c4154baf85262eae006816501d92ea60db8f131e191dde2548776974f3bfc0e24ba3942627f407a8916943b1a7450e4b9d8936120a5cac0170f6d2e3e2e688ea8f6b10ac3da8fc6843f198c10f483b858620ea5c6c6610ddd2e1e01f800496e3002c5b84841908217a25bfc1c704612dde16087a896e307d40e74b6d88461ea25b5cf1f050d1e363c681d896d30ae4149828c94f3079c53c4b51836a2d4259ecb3d0c552d9643383c896af05cc04e4b53848207625a8c7cd07752d3e1db878e969b01440a5807301412d260dc859a968f13d423e4b45857e1c9a031c04100c51b2e2ff859a84c70974131884f10b2216c44a8629105a1b2c3784b418f0a3b440ed4b3f8cce076a202c4050f6b1ed43f74b3d8e5a2272599c74f165f303408b4b2d971e0e4a590cb7907892c7e311870285ff0bfc34a4b1583561e6c3cb8733181a02f41c58116869705bc1a580ea96030d140b74aff8a52145257dc377033d2bce287848495e302a4051826f84de034a577c6850cd52bae214840495d312941e44ae797b22f5c1d941918322091c0544ae1876e2af2453c2b9114d2b7e20683bd080e2b6e24484e709092b6604680bc959b0b040ed4acb858a076a563c4a1158712242414ab58a1e121a557c2c305112ab60ce80a8954f0d2413583b2954b1b0435d852d12112a8e21c8f5105092a86246864c953f0b047644a9b84ee18ea53cc29303a129b61608a3383b6079c45381d0945b041c26e84bc943f079c15c81da93eb1b3c28d86b2914712a445149cd894a0f1a4d5cf31080d267e155828c9267003c770493189420f22496c4e7090e128444540858f5a1c8a040c08500060202485c6bf0d760dd419e4909869a1b9247cc2ff0d25128e1eb84a3078d23be161872691cb126424248e38a0614242cc48419082248a46fcf2d077122a62158782914f0a4c76443dd87ba3e520b5c14d035e05ac2cc45c78d26171a452c48908f5228e16280fc912f07b40e0416182c2222e21483c891130b1476548858eae03f2441c77f0725220627384088ff31f943fc487f881a23aa43ec119001200ea43dc2991d9100e60608038904f209c2cd48739dd60f22437c3c710cf3ccc23c48658e52218e3d78ec890bf014479b485d863a0a3a18fc31f10b9034623580d090bb0c941d9485789ca03aa031c0ad00c52156149828690a70a4c32d484b87b20f1a424c2ad1051211e12e8ae490870d44372483f88f23c3c764483d85b23f2241dc835106f218c3354833891a11e2418c11901cd20be416889e8f4f1e9c38d482b82ca020a414c327051d209e4048478904b201420348239e4a11e2356c04f0d5920862088404903f003c7d0481b881a)))) (q (q (ReplayFast.packedGroup 6 0xb240d181af0746165c2c683ad0e0a096c13489f3149218ec4e485fd0c3a186c5118a3102821b0422d854d0dc61bc45de882e95371b54526470583460c3c094872506662b9460689190e0a045a4e5c15b11bd27262cb83ad0b8618fa43ac017022d1c960d6870d0e1629247b98a4a8e0b0c3c0d68129123206cc466801714461b3600985930b2e3e32344c4a708f90c3e0d783a30b1a06c434489cb0dca0c3c2b0c6510c9e03a21d7c01504ca2cb2187c58d074606bc34489cb0dca19040d6894906b206cc45d89190b2e0eb44e482f709ae1b3431f89c704d2117438283af06620cbc187896512f615844ae80150d16314c43a82ab0e6608d402a80be8ac30e8c1d68b7e875f06bc0d988bb04d2135c17b870b0c8206b44a4858503460e6c31486a110f20ebc76686610e061c94044808b12ea15844d847258bfa06bc121862112e91c160d78689139616341d186ed8d821b8a366c58d07461b8c360869b8b0a0e6c2cf8f568d1306b40d7894906b2246419a869b13920bdc26b87050d111b1e0bb81128d1306bc0d682c90b0a0e6c64786890dfe05040d681af1292154438481b31176068c36389c704d2117431486b310f21b3434546c7835a06bc4a485510e1206cc45d81a30b2e0eb431d85fd0de2226c44f88a11f2e18a4345825b0d9a25d4416861d08a626c2344c709035e06cc45d82c9035a068c2cb86610d1221b443c88950c52098412d826912ca25d44e38a9b0c3617f437681408d371b0c48c82c90d361af43638c868d93194c4dc46c78592323c0d781b3117606b436389c70bc2178c5ef89650d462e6400b8015134617144ae46a38366165c2c681b10d92171435180348d9306cc1d183ad036200f401b82050e491b1e0d781b3117606c47b985bf12ba00f400a8b988d371b0c2c2839b0d361afc37f469b835a06bc4a48919036219cc3388987021a13ce0788bce859316140d681af073606c434c869b0dfe0b243398671021a13cc36389190d9204a44df898701ee2f3a364c1ad036204345028a4101ea2f3a363c1ad036204342c683a30d321b8c0d981a3035e165c1d68a1511da2cac4cb8925164a2bd43848527067e03dc265854b05d20d7c5ed86c517ba1a3431f8b2704d2117435944f38d3216141cd86ff0cc21c042c683a30dc606b40d181b109da13e427986c70e322ae438486c90256243c5d18a1309961e5c3ea84ac8d931c240d681b1021a06cc0d181af127a22cc4be899501e20ba41af84cb095a2f6c40e88170d921d9c350872b01720452363c1ad035e30e2164c69b0b1a0e8c34c86e3035a06bc16486c7187304d409786a5129d1b1e34c858507361bfc3308701036606bc4cd86c7121e04ac459845d08a6266430c89928d8f1b1c38c4bf9836606b44628269142d266e0d681af143204ac4cd4ab9835a06bc5fc490f836606b4462845d08a6285c30c8a0e8e3306b40d781b1121e04ac48b46c789e613b4189c1a315710b2634c858507361a6c37f86610e0216341d186e3035a06bc38c831706260c5436382c912d327240948a4a8593246433081b3034606bc38582f709ae1a24436887510f21ce4396862918722ae463181290a9e152c0bb88bb136226fc164825b0c4619fc4b44c638bfa06cc0d688cd1db2096c524861b13e530e62fe81b3035a30e409488cd1db2114c5248619146130e62fe81b3035e22ec76c8453138e18644d846c78b1a0e8c34c86e3035a06bc5de89cb0d8e30e25dec1290a4e293248cc1ad035e06c448c812912252ae638582f709ae2ef434447198bfa06cc0d681a3035e06c450a88ed1656265c4928b290e12149c17b84d70d1221d443b872d1db22c9c30c8b1d0a9e114c416469b8b1a0e8c34c86e3036606b40d78597075a06c40a087071ebe3d6c50a88ed1656265c49285510a4e3dbc34d826104d2099412d8719164e29bc55c8a9b0c7e17042e1861d16522c6458e84d7002e116c0458b148d3706bc4cb858d07461a643718b2b0a4e0cfc0d68a150aa20d9c0d88925036623b438381a30b2e0eb47bc83930c52228443c86f31efa2c9c31f869b165216fc58c845b09aa1aca34dc1af132e16341d186990dc62cac293869b035a28542a881b1124a06cc476870718aa068c33184d7164a20b4345845b08a61b1458c821f163a0f2c6314f7d834618a442d81b31db223b27bcc1ad142a15441b381b1124a06cc47687070b260ea40d182f305d20bdc1778a6f15ea2ca45768f73164e11747bc86951e9e198433c8b230de62c94262882e9ef317141428b1910b213544164f738b2e0eb42e0863e9edf16341d186990dc606b40d781411ebe3d6c4cb8b2b067e28542a88367036623b43838597075a17f431d8b270c0609a422e8ab9036224940d988ed035a28540d183ad07360934128808711062bd40ef8a6f002a0bcc7b4c0bd0e661c6a441c0f105d2220c0c64f5f835a06bc355869f17f53d6e0d681af0d3a2fe65fc8a1a85bf1744025831709f6308437482de9abb0de43108d5d04a53d6618d828e82731da409c4f578b3a1c0a082c1050abe06727a7c3050ca61a5a7a6c04700013d160db80008bbb177432646178db61afa231c61708c618f27a1c42f1de53cf624480ec9e73000c7de4f3385561972796c57f0b023e0c1e84c5d86d2074c62e81d087df0ee41f783c49e5717244914f25800e) (q (ReplayFast.packedGroup 6 0x6bc0f9893d025a14741648c550b0a068c1d185970b1a0eb41cd86a3105a21dc44883e10c761c0c50b86610d0e19043728ab90302176403a43e18b2e0eb41f081ad03e6187c50785fd0842060c38c82351336135c0d7893d0a3a068c351857b0ece1cac3fe882d10b20bdc09681b3118a31542c98597142e2fe42ce862b10ea1b3c505801307d20efc21b85cd00e91b3e3b381168d47060c0d681f30a7e15045098a0f0c7f187c2c2839b0c0719ec38143398b3e1c0a11ac421035a07cc0c181af0d9e0ce411a853f0a86284c3388140884306b40f981af0b2e0eb43868707142e050434d863e867306b40f981af127a060c38c85930752134426584d51422284c505867102821a8c5fc84210c061a5434b8f4f0cf2193c4fc89fd15720ce417783610e1d180e3518bf9035a285c36781b3118a0eb41cd85c513ae005417980bf0e9e1cd4398885903e20a140ea85fd0c0609344f64421835a06cc46281af127a165c2c6805500b6108450646a38b2e0eb435146cf835a06cc4628597075a117422d8a1714161a8e2df863e846b060c0d681af03e624f428e81a3105a1e3c2bd88911eba1d9c0c181ad035e07cc49e812d0a3a1c641648593075208d432085e18d2e167c3494235835a06cc46281af127a31541d1858d1dee286c372865113f20bbc19b8875139507ce11a858d07461bb40d981af030604ac45983131332117413481ad046a050438381f30a8a1c6416481a315721af428d8c8f0bc617844b18991190e1a8c4cd82f709ae1acc41686cf10ee1a2a351c1b3035e22cc3518b99002e00544c785c512a91b1e378889d0e5a0a12189c597075a1b1a11ac1af030604ac2cb83ad062608d44cc43138306292c18981b3035e04ac459896b011206cc0d6859d0c3e029c5df4313830604ac0d78a4b12d607cc0d988b30a8a1c642c283a30b1a0e6c38189f50cc2266c26b83130a36267437286411d9a19ec33e886d132a25f457c80f71da5292e0f981830a8a04ac38c8585035e0e8c2c683ad07361884381866113ea266c26b83130a36267437286411d9a19ec6ae867d10da2654043897d15f203dc0c6431383061c640d981af025622cc22e8545062527d62c2839b0e0606cc0d7812b11661174134870d0a8a1c641d481ad03460e8c2c683ad036219cc338897d021a265407882e917b6132c573868d0dca2f744fa8ab883e706bc0c1812b035a0d9c1b1835f028225ac592897c8307060c2cb83ad03e62c9c363c63b07c3167431f430f8aa22f820f9c1b1030624940f98b2909ae0bdc18781af132e06cc47681ad142a068c1d183ad04d211741f0817d066e0cec0ab8aed153a1edc00a8b7f14dd0f860d88925036623b40d68a15035e0d9c0bc817506c60d7c0a0841b156e2bd434d8013002a3b3c537417d82fa117413486b30726056439a8c450cbe05cc089417d84d205f2035c26909ae0bdc19f806b02fb05f40bb8ef880d70cfc293845d04d2135c17b86b302ea01aa0f9c30f030606c449281af132e06cc47681ad142a0b242c983a903460e8c2c68b7503e60bcc17482ef14de2bd45768f730ce62c9c0a0845d0aa20f8437286930fd62f2c3308b190a4e13545f443e1836224940d78997035a28540d186410ca619445918bcb0a42134463f430f830606b40d78597075a1c343838b27028208d630a863a83e7060c5d18b75061e06c449281af132e06cc47681ad142a0b242c983a903460e8c2c683ad07262af45728735188a2a6c1db873116321b1c537801507c22c8c52586e50d2e2f2c2df8527030207cc59381bb08ba178c05f8a9d00aa08d2363c18317462dd418781b311da0b247b986c708ba2c9a5d1c1ad142a06bc1b3835f028219cc57a4b75835e060c4cb81ad142a0e8c2c68337067e2bb461c8bca8d8f06c449281af132e06cc47681ad142a164c0d18393157a31141db8a9b16321fac5258b230a42134436386b29537311426a8874949719043278bcb0a4e1b52187c1b311da09941348a6f1ee62c9a0c1c2c9036606b40d181af12320c3c0948333119a060c2b485750ade134426584d509ae28ec5208a2314961c9433881410f3a20bc314826504d227844e48a48905f164c0d682f305de27844fd86530fd51e762c983a9035a228444986ef0cc21a4c320864f153519c62c9858507520e6c3388ba28e4b06b40d7835506b62814382c6730281060e0d6830f025206cc46683331232068c0d7870513c2005413282f30e4a05044178a490e1a11741d78355140a19cc52587b705e6099400a81ad035e0e8c1d6805500b2279c08b82350ec606ec3ce8182875f0bcc1d7482f836606b446681a30b2e0eb431d8619105e28c405389f308a617941ab8b751ed11c9648c82f3036606b409488cd0666068c383835b075d1c160d6830f025206cc46689190592068c0d783a30b1a1c94382837f05d20bdc1778a05149627ec7b98a4908ba19cc0a086eb0cc219e452085490dde227c4168bbd1873194437246eb835a06bc0948673028206cc466845d0666164c0d1818b11f22ef452686bd0c82325c36a888f11221cb441686eb1db119ce2c9858507520e6c3398ba39eae1a52382c30f025206b40d7870506ae0d541ad89f3140a2c940a04b2d875a0e6c1264b258b0a0e6c310867d0e0520be2cb83ad0c3618ea382c30f02521c940d981ad119a) (ReplayFast.packedGroup 6 0x6b450a861f034601ac593826908ba05f40bc817506c60d7c20d8ab70cfa004c00a801714de2c642de8ece80d706b450a861f0b0a06bc2cb83ad073601ac1b3836302822adc30d83390c7901ae0d88925066e1a1c26b80b100d6055c0d988ed005e068c1e143cf8a4e1b621e1c70b0bae0f3c3458b2b10f217b4314826115390cde058806b02ae06cc47681b1124a187c01785d70b260ea40d18ba3066e2dec34b88f3164e1c4c2df8a6f007a00545c943378c3e2e8c058806b02ae06cc47681b1124a06b450a802f0bae068c0d78617101e05043838337164e09a40be86290ade13444498b230db2193c5954337835a06bc30f802f0c2e203c3988140816301ac0ab81b311da06c449281ad142a187c01785d7034606bc1c682e905ee0bbc33e868715da19cc0a085510162194432986a31646149c26886d90c86224402c805b105a2a745ef845d0bde2c9a058c1b1124a0bdc34382e90cfa164c60c406b836224942c9864100d60ba417b867d18321a1a035c1b311da01ac54e826102ae06c4492861f034602c42ba856f09ae01dc34384cf17460e4a058c1b311da01ac54e805904c206c449285930b2e0f0c58c80b10ae21edc00980151f1a29ba058c1b311da06c4492806b153a0f0c58c805904c219040ab81ad142a187c2c981a300ee20343b984cf002a303453781130fd605d4343870b072501ae3208157036623b40d88925035a285430f802f0b260ea419b86a30e12149c035838b04ca09a45378b270e2617bc3438b1b09ae115c02d80b10fee1dcc0bb8c0d022501ae19b86a3036623b40d68a15005e16142cb806b164e17bc58d845700b6197c39980bb010e02240458ab7163a1874223465f836623b401783370d4601ac59385ef1636055c3ba815a80d7149c3848157036623b40d88925035a285430f802f0bae164c0d181af00d611743438ba30eca216442d872d0e6a18a43a782e914de19f43f586731632050426a85510f350cde0ab81b311da00bc2f685f1164e2c6c02d8525066e1dd40584337836623b422e8269005e175c2c285970e661f6c396865f082a18ac043842f0bfa111c58e41578c3e00bc1c3833b02ae0cdc19f8a9d165617b459388fd036623b422e802f0bae02fc39a88590c5d23f654e8aed036623b40d8892507520eb40098015002e29bc58c81c71f1d23e636c8457169d23ce134845d04bd21b60d781b31176265c30f802f04c209a44b285ed0f2d203e2c2839b0dff1c042d286fe8fff17ac7ad47c788ba1ffc3b2470f88ae016c3c787c708291a9630f880f005e185c32085d7035a06bc0d886a5028215840d681af127a0d9c2a281b311661c642c983a903622ae47ad851b0da2221c44788950e5a1bbc37886610bfa1a543b289990b8216fc3878954901f00bc30b86410c3e175c2c983a9036606b40d781b1025e04d4457890d0d4a0504355854306b620144a783350da6221c44788950e5a1bbc37886610bfa1a543b2894b0b8216fc3878934900b06c40d785608f2f06b40d789c702522922376c1ad035e187c2c2839b0dfe05042c983a90d2a246401781b3036218c42e085bf007a1e5c3768015003623ca3cbc1ad035e257409489e08e631b54398474f802a0bcc05f81570c511cc62c983a90d2a06cc47681b1124a00bc31885c10b7e29bc387c03d002a1bb65cc8b970dd22e4236ac597075a1a34365c5a50c791a962c2839b0cde1bfa343c61f0d0e2ca2351c61f035a06bc5fd4687835a06bc4b4467d8c3e06b40d78af513fa04ac4be467b8f4a193231dc1ad03620422310c6c10b0a0e6c2d685a90e05187e0d681af029e2f92301c1b3035a28c447e8089159117661d6839b1f3116d6134862a886f09a422e880e86270a4424382d91de90b26374866c83df0a3c0f78484805f06b40d7814f005e2f9211acbd3017d07ce10281ce8307201420340f581ea1a9434f8a4e81eb287450a402f836606b40d782c9030607cc09a812f115e0c4c4a5826908ba08d401785fd01ea05041ad86c681eb00bc0c181f3026a04bc07a4421965e1e5a07ac1af036606b4457859d0c42187c49c80a7128602345df402f835a06bc0c181f3026a04bc0d8890d0b0a0e6c01787030cf6167c33e810d128e24ec07a8bd6805f10843208235035e060c0f98135036606b409788af0626252c22e82690e1a06c448682c918aa068c1d1858d02821b041ad86e3129e146c19a86d5190e224444985a30b4220b43148c1118d6132c26a82f305d200ba210c235035e060c0f98135036606b409788af0626252c22e82690e1a06c448682c90b260ea41d1858d0dca10844a786bf0282146c19a835b086e321c26b859f0d26253221bc1ad036206bc486859303461cac359889505d20bdc377893b129a198447c44218b1a0e8c372858507360f8635f8700846b060c0f98135035e06b40978585073614fc2a189470282180c0d7818303e604bc09a81ad0a82250c2a1861f028107ce0d981ad0b2e0eb40f988c5046a117422d8a170b6a282a11ac1830e3208d44cd84d705ee10840d681af03e624f428e81b3118a068c1f081410a8615ec3b3843710ea1b3c50580151392275a21bc1830e3208d44cd84d7034606b40d781f3127a147421083e10282150c4168859025a06cc4628c55142e1ca43658ed887c3060c38c82351336135c17b8421035a))) (q (q (ReplayFast.packedGroup 6 0x22c4ba89b1043a05e41c2832f12f6056434384d7022600bc0d7806b0252265c0bc861f066225942f6879701ea175c3b1872d0c5d05e60d681af0c3e01ac0948177010e25240d988bb011225d404589b1043a0504383818b02f605cc4cb83590362244c2c983a9034605f4128868702f21a845728895181a1bbc08a866109a21a4c32789b884a3135c17b87c2843b0eb41cd862304a105f60c581af00d606b44a481b3117605dc04489750c3e05ec0438129132e0d640d889130b0a068c1d68015002e25744d1817d0d0e1c2c17b86a1112a08746ae8140843b06bc1d6839b0dde1bc433285fd130e077c129418b835e01ac0d689490c3e265c0988c55031505de0d7806b132e187c0d68949026231540bb818b8d32203c0a086a900e905de0d881af00d6244c0d988bb02ee00544ae80170d9a268a0bec1b1035e164c2b087ea82ef04a407a81af00d6265c0d6894906b206cc45d802f0b260ea40d180bd0e6a05dc0be86870d2605e40c5861712f62df4197839282fb06bc0d9806b117603d40d689490362244c2c9858507520e6c20d80ef01e203cc4c389bf05c60b9418984c082ef06bc0d9806b117603d405e874b112a1cd44cb81ad12920d640d889130c3e19840be8687083603c40798177130e26fc377867f028105f609481af00d6265c0d6894906b2068c0bc817d07260cbc4bd866f02b105f60d7861f035a1c1c337814082f306c40d7806b12260ba4177898712f619cc0ac412981ea06bc03589970c3e06b44a4813106b206cc45d86a30252159c291815b02f205040be82f3017a1d2c10e889517190bce0d881af122606cc45d8c55002e237a10ec15b035e01ac4cb86a3066a1c240d6894906b206c4489802f0bae164c1d481a30e9a1cd41db83930da60bdc32086930d0d05f60d681af00d625240d988bb075a0e6c043808912ea094403581af035a25240d988bb011626c404489750c3e05e40a0815b01ea265c01785d70bfa18741878b3d0f2d05e60d781ad00d625240d988bb0b0a0e6c0bc89b102fa02244ba8623165a1884380417d80d606bc0bc89b10d4604a428f89b9035a187c2918bdf0ace265c19a870901ea25241ac81b1122606cc45d81a31106261c339868705ee1c6c1c987330efe02f40c68013002e03cc4d189bf0796137a0bcc1af00d61a8c094851f137206b430f852317be159c4cb83350e1203d44a483590362244c0d988bb0346022c44189870ce61a1c17b871b0e6602f405d801700aa1c544d141298d4604a40adc6990b0a0e6c0d681af0c3e1a8c03589970d3e1bfc0a04129835e01ac4cb83350e1203d40d6894906b206c4489861f005e175c2c983a903461b5c44388911126225431482e905ee0bbc4c3868712f619cc0a085510dde20b433084d10d921a4a07ac1af00d6265c0d6894906b206c448981b31176187c01785d703460eb42bb857108ae11742298bdf0f2e26c42f785eb0d46259c07a86d7112618a417982f712ba1a1c2e0846281eb187c2c281ad035e0e6c34c869f0163050430c870080d7187c01785d7035a01ac48c812901ea056c058837f062a1c9434384d702f21a8c5de8181111a303408b861f00d604a40d681b3119a246407a815b01620dfc01785d7062a05e45de86a30302224454d8a23111e1cb41ab89f306aa2814009801513c23b3c2e187650f2d05e630f806b123204a407a815b01621c9434384d7035a06bc1ad814106ae27cc0d988cd066600bc2eb85850346165c0bc879708ba05f44f385f11456016c292821d10b21cd43fd882d0176105421680871462188c223421d836606b4466845d0c5d05f622e8059043a3e4c428862e82f306b40d988cd035e17ac2f68a2b0102016c5d0415b836606b430f806b0252233401781af0e1a1c243cb8a4d0bd617b4515808100b62dca07ac1b3035a187c0358129119a00bc2c281af0736098412d826913ce27cc3cb85ed01ea186c1f040f5836606b430f806b025223341348797005e06bc13089e70bde28ac2f68bbd0d460ccc2eb80f503022244267815a816306b430f806b02520ccc48c81a3035e0e8c2c680b10ad215bc26584d109ae13545208a3b0d0e288c338882f028218a43ce86991ebe193c37040b1835a187c0358129123200bc2eb81af01620ba417b82ef140a1a1c4fd8673028205643518bbd0d7a3d7c0c08891110e22540bc8549148219e437686eb0f2d05e60d981ad0c3e01ac09488cd034620b422e86ef0f2e198437641598746163432881578d821b82058c1b3035a187c0358129119a0ccc48c802f0bae068c0d7871b0c522af41c9872d11263d7454d8157075e02c40ac86b3177a14945ef85eb11e61e5a0acc61f00d604a40d689e1144606cc4668333005e175c2cb83ad0ace056431587970b8618f40bc86a30dae03d430c861b0bca28c20bcc1b3035a187c0358129119a00bc0d785ed00ee279a0acc087035a187c03581290b0a165c2fe843514620f3422440b1834601ac1998abd02ae18a4449871b0e5a1ccc0d981ad0c3e04a4466802f0bae16140d7839b016202ec2b3805900b6279c5ef85f10bde1a8c3cb86d70b6a1a6407a85fd0e01055e0d981ad0c3e01ac09488cd066600bc2eb81af08ae11745ef87970bde279c02c8c0881631c6c359873302b202ea035c1b1124a0cdc34384d70e1602c40ab81b311da) (ReplayFast.packedGroup 6 0x185c407814106ce151405984d70e16175c0d1826904c2096c05c899912c625ac395882d0b8617b439c889115721e2c05f40b1835a06bc30f802f005a185c407814100d624f42a281b311661904059871905ee135c38585d7034602c40798999016e0e1c13089630bde17b44c888f9157102de0d781a30e3206cc45981ad127a1514079899906ce02dc22b81570ffe2642079c26908ba02da058c61f005e00b430b806b09da13a40378c7c805b06cc0d7806b0c3e03cc09588b30e3200b400a811312a900b6017861f00d603cc09581af036622cc058899908ba09a409980b30e320bdc26b85d718aa06b4016808702e60224045811512d6264c3b1821d0e5a050431585ff00e9044e0d781b31166005c08985bd131d00b60d981af11661174134802c822706cc0d788b30b26165c009801707d6263a05fc06b0c3e04cc059871905ee31541d483ad00260844767872903aa19f43d780f1050e0b1a058c1b3035e01ac30f80f3025622cc2a280b30e320bdc26b870b005e16140d681a3073605dc0588955022615ec41687a30ece22440ad896304c202fc4c885eb02b22ae44b386990d3a1acc0a083630e02186c4b5415b82ee06cc0d788b30e320bdc26b85d707520eb42f68ab90f1625e40e381170026005c10985c3131d02fe0d981af1166164c2cb826100ba02fc0098017131e170c1f5415982ee175c0d785ef0bd6259c36b8ab8822701ac30f80f3025606bc0588955036622cc059871905ee1c2c01781ad08ae114c22d89911326263c2f785c312c6044c130814106ce056c0ab40b1805e187c035812b02ee06cc0d788b30a8a02cc38c82f709ae1c2c2c281ad03460e6c0ac845708a626444c985eb157205d434c869d016105d609581af036622cc0d187190a8a05dc0ac8457132217ac55c85ef12ce005413285d702ae1b5c0ba888d181a04520bbc1af0a36146455c85eb1321056600a8265016f02dc2bd87a30179055e0d981af1166175c0d1857108ae26442f785eb12ce2ae431488930dad03ce059861f00d61c6417b84d7005e06cc0d681af118a24f428e80f313ae00540ac815708ae11745068a170bde279c19d8059101905660d680f313ae06cc46280b300d6187c01785850736056422b845d121e283450b87010bd61afa0acc719035a06cc4628015035e24f428e82f709ae1c2c2eb858503460e6c367885b0af615045078765142e044c30c833881e706b40d988c50c3e00bc0d78597075a03cc5fc826104b6279c4f685ef141a115c0ab85b70c3618f2079c06b035a06bc49e851d03662314059861f0e320bdc26b870b005e175c0d180f30282150c0948a0b02b2056c0ab845708ba114c5068a17141e17bc2f5827113ce2ae44f6833b0dae0d9457041578c3e01ac0d681af0282056c2a1893d0a3a02cc38c84d70e1600bc2eb81a30746163441688910302055c55c415b8746163434c86e11eb505660d681b3118a068c2e181588253005c22d842081e701ac0d681af127a14740d988c50166187c38c82f709ae1c2c01785d7034603cc09485b702b31f1c50b4129835a06cc46285930346165c1d68129142e18f408985fd121e186c507872b0af627b43fe87670d9e023421c887500260efc1f48a0a8253175c2c283a903460eb41cd845d086e15ec2fe86cf0e06004c2d6821081e7187c03580b3005e13c40798c6e8227165c1d686190c7903ce0d6856b0bae03cc31785b7142d03ce0d681b3118a1c6417b8859153616f450540b380d6187c01785d70b260ea40d981ad034606bc0d880b30256147409788c5122e286408981290fd61a5c3898a0b01e6285c26a870d0eca216454d882d05d2150c382867c8253044c035861f016604ac0d6812f1432147401785d7035e165c1d686410c2e203c40281411572150c7ad833f0db2221c44a812907022fe437885c10bfa18f2094c6410166187c035812f025606b450c880515720cfc28e802f0bae1b64447872d110e22540d78617101e05047ad8543022606cc4628593075204a41bf86ef0cc21a542e080f30c5e285a094c6410166187c035812f025606b450c880515720cfc28e802f0bae1b644498891035e185c40781410e0e044c0d1862902520d8433e41298e0e06b40d88917036623142c983a903460eb41cd8a9b0c52282c1b285c513da1a540ef85a50499044e035861f016604ac0d6812f143206c448b81b3118a00bc0d789d7002a044c30b880f100a05047ad8c3b1731044e30f806b016604bc0d6812b1432164c1d485e081e7117422d8a170b7e282a059c06b0c3e03cc35280b30752164c2cf869681eb2ccc05e40f3835a06bc4cd8135129902ce035859307521a94349406b8c3e164c1d481b3035e01ac4cb88bb01ea0994134895d0f2e02cc34387130b821b5434a40b3805e01ac07a861f035e265c0d988bb04d21e5c059826512ba096c4ba838b035a25240d8891307520e6c26b8113022a03bc07880f3130e26fc0ef868105c9044e03580f510da1a8c0d781b3117609844b2802f0c3e265c13487970bde26a429183870bae1d7c1db815b0dad02de0b9817b16860452059c1af036622ec132895d04b625d413089650362244c1d48597075a004c00b80b70166268c2e18213042218f41158249173503d60d681af00d625240d88913036622ec4cb861f025205dc04381730112)) (q (ReplayFast.packedGroup 6 0x18fe2e88e7e8c5706d403a46238ba2166a310c11101d1187e2468e86888b173c222461d8f2a076a30dc48d1c8915ce27b85728c3312a44134607857e3c322ffc3171cb117c6099847c8bb7173420685da8bdf0db40ce45eb894e208a1fdc4a700ea166c3f0880909820fec23e45e7848227c22f2c6c30c99178610082888bbf1724730441f8856107a2eec48d104d10d63bc84348bb7012c27b88250b8b12345e145c38fea2baa2e0c423126116fe2468c988b6f010c00044578372115a2dac1b909f20c5c2e5875105ed15ee2e48e7683e307c4649885a8aef010c39445758e8e02622b8c7af050d15be7b683c48ad710cc120841e8ac3044407c45458f2a3b2a2a1c5c900e9148e15f851d83da14665a081c289d30f6427444fd808e01d2100c8850f55073610081cc89e3079c56644ed85820e9212ec48d05320972274cb21163d0e76401839d0eae04c407e44df862e172c0c54365894e0d9226bc3d9086f123421b44cf87b20f1210ec4f700960872265c57d0b121102260c4a707910dde1bb819c88c7102c7934457900e3262229c9ab0fa110de1dd8b79086b129c1e3441988321662216c55515fd10860258d18883707b465240d18b9a1f32041c07d01a2020a0b0c5d102c1049618184dd02490a161428d42882b06bc0d9807c8277055409d44018e7e1e221fbcc9907b22002189cd430b9a352217bc6c50d61097617b825d06250fd6787847887e70f645f743ed8fc60f1a1f5c58f09850f862e88d4a878706c40d780e4875f110c2aa855b090d08b6116822507650b6e16d828c87270b64146438b836a0e1e1ad80ae86ff0dfc6a54385861a0a3a1c0c4a5104d0dfe2e88d4286cf1034200436586b6202c40c435b809600021acc299153d0d56258849509050d4600680ea86731cec3ec83c6866f0444011433396420eea198c3f508f50c5614c8bcc86270ef43eb87d31e461f042ee81c485ef06d478080af17a21f04791864d0bce0712179cf45015d0a162e98d5084e30fcc1fb821c84bb177c2ed81c515421f043c3425b88160562129c4f50ba63c6a128c40b077909261ec81ed17dd087e18b84f916d50876403847a841f17447a1420d83722ed20f7c1b91075077e38687c6834706e47e041a180923b720c5c1b51df906060d28be882fb173443f416b809e05aa0bdc1b91e9905e619f864281e709a4079406b84ba01aa0bbc7090c8905d62938ef682b7083c1d3820c82b300344154157809630820a3c527030100be1b7802e820b0dcc082414189c23d3a097c37b034104b61b78c82825712344e684a510cd04a61a885330dc5044e21982410f5103ce22e80bb0ee216d205fc119158a051c08340b989560f1a05bc2dd051902ce29686e08163003c11581ce80d71814142402f8d6e155c380402d835a06bc30f80b1028201ac0168135025e02cc0178541128614fc31f894681671a64407402f8c3e01ac016812f026a06b40d7802f016205041aa893b06ae2c9449c402f835a06bc30f80b300d600b409781b1026a243417b84d7036622bc385802f0bae068c05c80bf13ce0cc405b851b0a32253c4a085eb11e6252a05bc8930bae06b40d181af0af61b5c05b894e817f06bc0d981ad115e068c05f857b08ae11744a085ef129502fe0d681af01e502e6059861f00d600b409781ad036206bc09a890d05ee06cc457870b005e068c05f89e7017203ce28d8519129e17c44a040b98c3e06bc0d6806b005a04d40d180b30e1604bc0d988af0362243417b80bf13ce135c01785d70172253c2f687c7129502fe19882610c5102e6059861f00d600b409781ad036206bc09a890d05ee135c0d988af0e1600bc2eb81a3066a1b5c314889104d20984416894b13ce115c2f78940816302cc30f806b005a04bc0d681b1035e04d448682f709ae06cc457870b005e175c0d186ab0a860d6c058894f0a360cd436b8891112620b4314845708ba09844a0894b0bde279a058c02d06b601ac059861f025e06b40d881af026a243417b81b3115e1c2c01785d7034602c428c89410bd617c44a589e7066223ca058c02f0c3e01ac016812f026a02dc1ad85430d5602cc0d681b1035e243426b81370e1631540d180b1127e1cac44a87c50de21bbc3308663128e02e423984fd0ba201d205cc1ad035e31542c98585097a0f2c4a1860700e902de0d781b3035a22bc22b845d128217ac4a540b1805a0d6c03585430d561b9c059861f025e06b40d881af026a243417b84d7036622bc38585930b0a0ea40d183a30736005c22d872b0af622543b386ef022a1984332866301de24ec4a384c105c61b040f7402d81661c2c035861f005e06cc0d681a3035e1c6426b82f7005a185c058812b0a3a231440781410a8604a403581ad035e187c017802d0c2e02c4095880f0282150c0d988c50a3a1904059871909ae1c2c2eb8c550346282c05b84570e1e20b427d83ed07e621dc5078ecd043e0f3463540b780d6187c058812d18aa237a058c61f00d61c6462a81b3035a06bc459893d026602c400b80b70a32237a05bc06b0c3e06b40d7893d036622cc38c802f005a185c407814106ce151432080b305ee135c38581a3016e02e443b8879105a18a422b845d132226642f785eb12cd02e617b84d70d1502de0d781b31166187c03587190162005c4c7801512aa06b449e802f005a) (ReplayFast.packedGroup 6 0x2e0422a8bac914316842cf83e70b8d05ae01685930b0a06b41d18597073605aa449c3a907460eb41cd8f75182e19345e74891836a3cba442c1bf163d220e5c583d918bd05ae0b5832c88ab10cc1ec84548893165c2c284490b260f9c0d981ad18ce2e445e283d90af327bc22a88dd012a231a22ac1b3035a115214fc5930b0a06b41d18597073600b40b5832883c309cc10841b7853e0a320dac1e1036e06d46ee8c6d055215e20f0c88318da0aa400881d103c20a32441c1b510ff168c6f5487985220e641b582eb105e04647bd482b8b5a37ca3e4c40f08a51b8e008815d18ae074a36fc487090a13642ad84c28d8f1a5460984e10905184e2198612892f1b7c64484970dc515e66368c55002220aa0fbc1f702b915b613c80d28a6734d469d84291a65066e26c85330b31042e1b9810b033514063c787c90a010f7e1e083de871f0f0421c43838af20e3c1c1856d0c021b1a09fc13f033d21de004853490eb11ac20e482584ea08ba0fec1fd039d187655d861c85570aac4124871983621be2d08c3290db16bc60d48678b56311a432c061081e308a42dc28b090e1214070814f02a2014462c480f9e4a2ec224bc4970909137617e84dc85a31b6c30b86bb0aae14a4289413385a20a8414640238e7e06fc01181330775033e0048119019d1e3624d848509061a2c2a9880f098514d607280eb0a6a05ba276c4a509d9137626e8c0a819b07b43c681c2807b033410383e300791bae02386ea90af14ac28a4853981e12e416e80b701ba0432181c2cd06060a3241dc5a3186d0c0e1678303020d14ee29d816e905f0b640f2482d82320422415c28d104b317414748238a5213642a985988ca30c5c328480f90ae196a406c045081e101a403c46d0be52016195836d02990346068881a8e3b1c741dc4667836e0104333408382ca020a401c5a11a8d20062ce8e4e8ea30f640f683a48ad706dc2b541df8356077a0c0c70703011d3e31f8e5e82f31c240bc463f8b9a18fa0e6c011039901ae228806a8073001c01c42638e12098a398c5cd15bd08062cf8e56826704446454131808e351a042c1310402021409986ab8b5a39ea042c1310266021470a439d8b4e38620dcc5a71ced068e2e88e06826f074c3a781ce826304dc2d786ab009616ac1ce86ab0b5606e4098835b0c8a068a310c1550c411aae2d58e11026239921a1c343065117c636d86b883bb06e40ee45e180ba00821cec7311c39068e2d38e88826f04cc7274135857e1d42099c5a30b3e17c404282011c39021625382bf010a0e7409b81330bc1021615f84a703721c8c0d18135010917c62d185f08c13167466345f18b421822098c4a9037217c439887af155e04c409b8757100611f2304c59f0b3a395c70782c3095206e42f886090d5504c645181310e611ffe2d08e548c9b06e432647fd807e3cda3fdc20502b91fde36d85f88fd7044408647db9e8229b2140c2c103723c2c10688351da20a023dbc4a50f6d1f4e246886e8fa30e6419443fd96f20ef21fcc4a707f20ff41ff8c4a87f306e43bd83f903451f362cd833100e91f1e2dd865a826b1d6409a80fc8403129c1618731073a04dc0998201155d0e76253839d08f91f162cf8e648f87383c342c5a31c9d19ae32e865705261a147648a090cd51eee244865c8c131e544348e530c123b2a3dbc3f508f2200c4058ed10f620a0454f43198f760c623d5c2bf146519fe144828185260a0433f43f5894a0fd478147a9808a33c23cec1a5035203e23cdc7070e121aba3ccc3b50782100a3cbc04b09ee068a346c68d0cad0bde2e582f68ca31eb42c882870ca21ac23c5c20501611e1e72c85d31c951de672c85cf1ca51dd625384f508523cd2178c42905e117c62f887288ee713dc5e047678db6185c35d8c3707320cf23b1c5d11b311d7e2e88e428eb7174c6cf47058cb231d438247519dda02c43a7c29303ce21c23a6c5d11cd91d2e2d08eb28be312a42f8437b86f61c0a2f8c75b101217c2304c6090cd91cc625482c303721c8c0d187590f5a03f409a8aae8e4b173c3cc47198b5e1c562d08e148d3f173c34f46798db619e430b46678cce3c32389c6db0cb91c3e1608f0c8e173d04786470589c21a52376c513005915c637685708e0339cc2e78e6c8dff012c0238d688de7396c2e98e728ddb06e439446eb82e604f2370c6e11d1d1b9e73385cf1cc11b862e98e628db3160c74240858372021236bcdc90843012421046d5902e12ba107c049041d1b4e2d08e3e8be317c445146cf8b4e3982366c04702e61a8c39146c98b56168473d46ab89520b0c0dc8f010e4e1d6478b88a3026a11f2354c76711411a96106868510a51a8e3ac80fc8d3f3c043f282c88d3b12a41fa8aae8d270124697429d8de6063414e88a08d171a3432d468789f6101a094c68d03a6196c09486588cff2fb40ed467d8b4e39b2332c1b91e26199233cc6b90ce70dbc381467180923512332c2bf041a29e40ed4663860a304a27ec1b709f9197e1e983d08ca31b0c328465395de196a328c2930cb9077615f81dc856f06c42c683a3035e0ea42c9849f056d193e0db8f2e8c9b0afc432409d84820272042c2bf0109106620b84188c8b17440574643809638ea2efc489077912062e685de887b16644718497090110ee21e843b0b310cc60df880906620ef2229c4530779))))) (q (q (q (ReplayFast.packedGroup 6 0x1dca040c1c70102072c125829f1749092e040802d035a06c419480030496041a194c1cb009a0ca420a8ba086533bec0e5c081005a0e8c1cd81cb075a0ca45e483a8875b06b40d783e887530eb41cd83c3049a06b40d881cb020e0ae408484a1010200b40e383a90746305c7ba828b0bda0f342238c1c878706b40d881cb020e020401681b30142000c31d824b85160f0a104ced10e21072e02a869b0b2e163420e863b1792072c5d98c25081e0eb41d4820917ea0ea40d983a3075a0e6c7ba8b8503da02b446941cb976606c40d681090c760eb41cd8bc9049616342cb8055083a01342c281cb08860f2c00484ba8d37313c31d45ed80060f0a21fca61150202544f241cb836606b40d7843f0d4e072c54c805912d9072e044808d1451020631d85850b1a02042898511039620a422a8c3f0b261634156849e875f3c5c46f4081984a1cdc026863b17923c5427381ad0b2e0eb41cd81b1183a1a6c1d7824b1766020478f85ec810306cc0d7840b087e02045d0469b87360ea41d1863b17920eb47ba8737183a06b40d88109020e128423f82b9088e000c61f4447836606b4050844701451a0676d88348c77071c60b4603836606bc20a85fb80e201fa2ecc57908f912ee0d981b1006d071e25d81c7035a06c4083863b08fe0ae478a81af01d20a4c1f3c72910c507ee0268080838f09fc1d1839b005a0ca425d873704fe16141d481b3035a06bc2cb839b0362053402880030886042408384b905c207ec01b85a30bb2071a0fdc5930366165c0d881fb07cd17b621588131dd6100a2dec1ed11f50fce24683f2880b10a420244bb84fe16f42d784ba8b7b164c2c281ad036218ec0838681097915e6000880a856f164c2c6849f035e06c40738011056d13ce39487ae874b079c1e983a487db00041f64455800616140d681af0b1a00b40a58512887f06cc0d6843f08aa13cc02f88c3012a2362279c1b3035a06bc4588095115d11560d681af00ba022c02d8936887f115402d843e88ab06cc0d788db00be22d21f4c0510299013602685a31869071e2c9859707d2220c459404d838e01345ff41c7838e0ea40d6839b0362041c084868105c101365e7804d00060f0c0e38c17009a0a4c01f864c88930c9c287802c888f08dc5b6443f835a06bc4b78089128505ae1e280010fc50136026859d186901360b5804d0b0a0ea40d981af0746165c1d6839b036211041268f1d087e08ac6128c3d1eea30745d98ba10ba22284120896f11c202b402d8b850f6a002c78c443f875a01341d18233001e0012118c585074616341cd823082d705ac2d38c3c879b06cc0d6843f014505ae0b581c7079a115422383ad073617f412681b3035a112222ac585074616341cd86ec879b05ac1d6839b0bfa09340d981ad079a11260508bb2879b1cdc1cd85fd0b42071c0b583ad049a01341d481b3035a06c4001803f1766029c1e68037042207441498892888f01445d94231865a145401641c7989e01320b5c5ab0b2e17f41d6816b0892168431e416b8b0a165c2fe8087088e0eb41cd824d035a06c439b810709760ae40e3810909420a3c0e5816b04620c9c22a8f0d180a301c27a8c1088ab1e4c3f28c4905923132118cc25185a13dc5f241cb8b0a163428983270a21071e02681b30362072c0e38035046111261cd85850bfa1c0c2248597010e111c1d6824d075206b40d882e508aa24844f884f3155111261d483a3075a0e6c22442318b0a165c2fe8087088e0eb41cd824d07520e8c6128b851eea10bc120823088ab0ea41cd82e5036606b4217874918f22f54559444984823dd2118c1b303622484470801514b501360268c3482d706cc0d685fb0c0501361d683a3045e22b40d981af0d3601fc0268231009e24642ec803f075216f42ce816b0b46139c10485ed0be6189c2d085930b0a165c22183e70af211242e88455114210243f7858b0c2209045d948a1885210bc5db45ed8db617b22dec1b3036200dc2de80348af3316c5dd85850b2e110c2c983e717120f642ec85788d370eb41d1800d045d05ae1d683a3046216741178585075205ac2cf85a30d3619e410486b90bdb17b445049198b0a163428a816a83f700d40fd83e48ddb0ca4376461d8e521e220dac1b50c39245e0da8aba89a706d426940d1836a03421c0c1b5070105860da81608bbb06d42ee47cd836a1f322dbc1b50b6d1a7e0da869e8aef06d42bb42f3836a0bca129c1b504a50e1e0da83868ae706d42b94619836a1862322c1b50c8920e60da88388eef06d43bb46cd836a1b322a1c1b50a85188e0da862287f706d41fd4913836a3b8a20fc1b5083d243e0da8f4c886b06d421a421d836a08721adc1b506b50d960da836484e306d41384841836a210203ac1b500e906860da81a0841f06d4107490d836a3c6a47ec1b51e5523e60da8ef291e706d45c74827836a209a222c1b5088923b60da8eee820706d408148eb836a23aa0bec1b502f91c460da87108e2f06d438b471f836a1c7a391c1b50e4502be0da80ae91bf06d478048dd836a248a466c1b51dad166e0da859a906b06d441a4001836a00023bdc1b50ef5231e21983c88e5306d439447b3852612243d948c587b2228a45dc48d0f6522b62cb858d00e21072450c5930752165c450401b803622b2459cbbf0af306cc0d68578914706d446f44559806) (q (ReplayFast.packedGroup 6 0xc2c34a480f94ae0d841ae8a628037203c00d88f0901f006400a89268ffb07b466147858482343a3c1cde9091a37c225fc5810b1e12fa3b7c04511d91cfe43984028d0713840a082ff051900be14886830b4a00ba35ac0030aaa156405446238dd2332a2bac7e10c4511be152885c875b0594553426188fe0514074405984c201620cfc6b5033d0ce6230846f014506a602f84330f05056e438813980fa30ac09c8b83067206a40d583d9003e1cf43e7876e8273238c2ba813902b62ec209cc13917060eb47928b9e8aeb04e45c18c23075a2e7c215880e827306a40d583d9027115c60038004875b069c0d587170e82219219cc4a106710ca608c810682b706ac0d2857482730ca400f40c18ba610ac2b8407d80fa2ff4436807d17fa0eb425285ad188d01f603e8b83035206ac0ad8c4102722fcc0f6801d0e7a1cec3e787110fb2030460d83d9099e0ee41f88c228183219c0ad8c4100fa030209cc1a9035621dc0f3801d0e7a04e20adc07d170606a40d5848d10de306c1ec8c7b003d03065c181a90356056c43b8bf303da007439e873f0f0a1e540e181db05260ae416080c082b72e0c0ea81a90356079c00e873d0e2200fc79b85a102b50eb603e8b83067306a40d583d90672007a09cc7fd0e2101f60d381a5184601f41d68be309ee04e22fdc2ad051903061468c1480fb002401f8049009601145d88be3173e03040b285fb00f9238e01f872e875b069c0d58761173e103c1d648e1891a094a46dccbf0b9a331222ac2a9051e115414642db85520b6a46cc2a90725234e2a985148c97103432548c988d617da2e0c44b0b821e022edce511c9639346e385db1ca906de16681b6918701242e88c649167010405685758aea1c42458c1710942043a457c5cf0b3514ee1a281450a7522b62aa845f088522ae15481d09147167473f44798af211e22c8c24503c90bde2e588df0b220bda450c42f0ba2103c7e348938516242a441c5d309f623b222ec45d03b121de0088e9288031004010456d814215b405448638232121c416809f0ab2042a429c0090232211e01d803508de0f92411c40f19ed1dc627384528edf2b0c1dd471d87b207b438e46d9885205f2325c42b11e5166628288e48aa3192c3d288dc896b12d46d484b71d5112d625a84b91b45135624d8af286970d2c0734125824a039a22ec08d004108d62cc8e9b10a501de2a4876e80b301dc02c823485970b9c0eb82ca806706a4290803283e3116400c81f0853b154404a860d053901ae035809506c61b6221cc45115450e46228860500d63d4421c411586be153c0c64017802e0ba426a811485df116c177438d9db21dc422e402d805a267a07acb15071a0e4407a43cf867e0f3a410c1a70a4e2d3c0a347ef8d22110a0b1c54f02c51ed679c8fb88edf19a4377438f8a8e0e3a3a7c70d108d1a6e2a580f70edd117622e869a8e933794728821b19e10bbe26a82ef17291a5e34b815b042209cc0e447438482354239bc34106d60eca376c4f511d91b8e34089cc81f70b1425580fa8adb11942b646d9961e06320cfc47f0cb9042e085819e8d4f17cc13b822e8d3709a405e463b8a1e3f2442d8828869f15547964069800604640678069006901b6001811901ca01b41a788768c0722240b98f668bdb063c084459990a612e41e68149090d165e0a683450655164e2ac855f090d16367658b3101f916162e78ba8885b120c21684868b07004422a457189ea23e22a2c5830db2173473344c188562d92155c341076500b601682aa833700b40cd44bb805a208a24fc02d0dc510660168418887b00b421e443b805a10ea116c02d045912060168e94844700b41114455805a3172013c02d004d112601688e2863f00b418f429b805a0a6a0c3c02d030d111e0168fb6888700b42cc43b3805a0eca20ac0490001060e2e984f503050f3616e8290856f01440c98af085070ef4118cee911b907ee2e884f711d907ce2e888f8836710ac7e341b189021d3a0d7c681098106b6214815681e3002c0f9402d8b1a165c016841d001a180c0d881af01ce122401f80818816224202fc5c90b35017624d82ad0cb90136253877a805b07ec1e68be51e0e00b4118804d00b71054579404d8102013402d802d00be3c1c39487af01e208c40d781b100ba224424480e901ce0a4c15684550506305a016c04d079a3c1c11881ad035e06c4207841317d631cc3fb805d13d61124287800318a200b4072830d052615c202ec593035a06bc2c681b1093e0adc07380031f7d016e02e805a80bf06bc0d88911036606c448f8059115501760d981ad035e01744a08059119101760d981ad035e017c02e88ae879b07ec02183cd186a309461f840f0012228c2d08f04879b07ec24485b70fae0ef42078c24846308c40fdc1b3035e07ec5d04231846201541e68c25081e3c2422184e7184a103c62685d300aa3c244764443890a10562448890879b30947848c4d0b0a06b40d7858d0a2230b40a684f500060f32203c4a90bb1016e0d981ad035e27a449b805b11850fa600480e6879b06bc0d88c4d174230942e9840f080e1fb477485df01cd0f2e0b9813982721c7a1d6c3ad00c10f0e2078890875b1d0c38f408181022f3a1d4ced110690e8e02285cd10410e6e394854486531cec38b429f89420fb2125c20903b1072e21781c78ba2) (ReplayFast.packedGroup 6 0x11ac0778539034b06942b381ab10a20edc3688a810a9e27920d5c1ab0a9e23543b28a7e8357278c3f889d4834b06944ab8a7111aa29fc53d8a810a4e13340ef41a5835606945498a6100d627920d5c9dd14ba01ac54341a5834a0e2437e8887099a2be44ec8a591da623420c4c0710db6195c2dc86db0e26195c18280710d1a168c2ce80e70be604b42eb86410d320b9c135844d08d6098c1bc81a5031229f44ef8a73150a2a3c2a7836e831306242a3854b13b506260d5818915022a4c53b8a61087e0f041c841ab94ce277452e8a7b06ba2a1a0d2c1a503562302131c26b089a0c2c038859d05ce1b6c3898657060a1a342d180e70be604b42eb86410d321aec0138145101e0e0c42e826306be1c2414e866912a6299414d8a66853b0a74545438394fa2a445398a85151e2a341c1854d06df133437e426b80e21674173830b0db617cc34686330e26195c18285a301ce1684348812d0bae190434c84430a7a155c28686bb0a72009c4078263083a015411680790646029c1b78a7d13be297c5468c8504d601aa1b7c35f02f22584334895286bf2a5c3348a6a861701c42ce86db0be61a3431987130cae0c1409685f10c2e19e41b78581045a1072173c0710db617cc0bf848309c9039e449890b06d20b82013c36b004d01ee02a841c80e31b6c03887130cae0c2c18286950be604b4233800d00f6039a165c97f0cd2269a135c2c30cd505160a2853884d3089420e41818906144a05ac419016901c638986db025a17cc0c08070831b13141c48887112a2be439c88170dde09a413581a501ee063437e84af0596109c568426b8e122544529826b146d09a63848b05131a09ac589407186920ad4038822e83e309a40f840bb871205e444789af12e622e44a389a10e66025412c845b01750ace1a4830507660d4c320835f056628e45ad8b59160e26dc0d28709079e099c173833f15c10d7e1af82e7071e1bbc4de8ad716c22d7c19f82cb0f72069c3a7438f9132226c1db87b9059625c40a38ad486bf2c345018aab10ca2bf2159c349060a0ecc1a98641056a08bc02a80790566260c0bc8b0a856703dc17388cb128a28fc51e82690fe5098e1598a8514ce277407b826285670a743778899113e0edc3bf8389151e29ac4f2843f150203dc08a429d95222a5c5418a9512c21314384826b88a22082131ca8b13ba29744328a7a8113250c45a808912dd060636d8657030219bc35d4189898a1bf20c0c29d031204b4139826b044a1b6c32b868f0cc217cc2eb86410d3219bc2d586770cea17c41f2852b0a0e05144568127083a11341318b5b16722d9c36584cd0301098e0d2817712b626844d78985136e27044b989c505ce13342a7835f0c0a098a14ec189025a089436d86570d1e17cc2eb86990cde16ac33a85f107ca14ac2838149028a22b420e8a43145e251c5238a21148a28e4226870d0a9a0a6e266882083131b6c32b85f3094214ac337812d0db6195c579812704ea09cc13582570d1e19842f985d70c821a642f884e50a0e14340a28443115a0a6c22686770e0613140c48439053a0acc1b08077113222741db87e70712289c4fb8a35119e0234306838e887313140d2854b01ee1bf457b8b0315622c444748b17078218340448438831313140c482b3034a152c37e8b031562219458b42b3856624ea0c4c189053a0d8403b8549098a226444d83b70faa12bc1c48a27078228d21c4c51f0da10a7652a817712a1062626281a50a960d7c37e8189053a2be4290869b07121caa381c7030a961d9c07b835f03121df43bf87b9113e01dc54582cb15ad1d9e4c1817716151c0e4a28177147d1bf6384851f0df914ae09682250db6195c241852b0cde17c2233c5870b1e10721f2c3e508ce201a295c52b0a26160420e46fd8f1e0edc36846f58356131c43346338afa14ac33c435d81ee01aa163c2e703ae0d74163437986f2009a0f8c2e703ae07c230ac6db04ee0c7c1d986bf0d761bec37e86f70a0e18542c786350d2918563f7863c89cb1b6c35d85f10a5615640a4851289c714ac2a9844287cb138c1f242ab8be2185c37e82aa86a3345c69880851a190a764da89d3129e25dc4c5836105390ace50089ff140e151c2278709104104b638982ad05660d443fb86db0bea11a432b86330a56110c34884e509b61a3c241812d0d76185428946cb8a42147c4e146158a560514073800d083904b636d85f5025a18543b346338e260acc36d85f50cae0c142f8861706de0ecc319866f0e050d463fb86db0bea11a432b8713060a15fc1a885f10dfa1bd431b83b286a315fc3fb86db0bea11a432b8713060a14342ab86bb0b661a543e886ca863710cc2e786810791050616e84b9005f0a342438483005e167c0a043038aa6130c2c3851482cf0b64028818f0606059c14883210766164412282790141059e0b3831b029504960928482854f00247dc42a385460a9c1d94261855a0a3c5ce849b00de03a41a882610a5e2c02301c2410c0524661ec842902d524460ed88f396d2070a478c04510e7103c475487182ca3e72437c4ab058a044a436c119006d0dde0518377014905563a08ee900ca0ef40aa8f3c90cf116c3c746f9930626dc33489bc806f000c01b46f58dea1be434a83a70c7921961b1829c802b096400a8ad881731a0405c485d8a8e1524541430b89ca))) (q (q (ReplayFast.packedGroup 6 0xbfe2c985ee85eb156c05142e9891a1862173c11907d10b4646e80af1dfe3d0448842cf96d2076a165c5d3015d04fe02585d30c5503960248728813f0124215816a80770464436803b04f2027c1058397060204fc07242c789421e020fcc1f90b210ade1528f5885670a4442d828e85570444083429d8482181c3c88b568537129c07e426b86aa214a134c48f07ae0eea133c5d30ba23b12132c1710651098e30e88968107003404142578fae1cc2128c3010e6d025602880a8812712241284091809e3252047c08f0b1a03f43ae875901261c8a047c08f0fc60f2404a80910735023e7a08f45011e3b2a126c429005508b623783b305420b3c1464225844a3a8427d8e96844b13dc27c8e9c83f7105432241f189ee083a0efc58b0c2106ae160851c834f173405741a589ea0232092c12501d9066632c865d09c20bfa0c6ccdb19de0c5c6804189802211520c2c48d0981060602383ca82ff012c0fd417985a200520bbc2d710f105d6023860282c7012c44141478092192a0a2c3090d2d04e62e986ec825b160415b4071867e01c208ac04b0d0d04062e6836681ef0034438407786c201da07ac2b50b0503ce2aa8856817b15941bd407d80fa30aa05dc139183502d625f84ba811b0ebc23e408b84363522044c471119101ee6db8dd9010a3af203cc3a10499006e2a3801a80e305d42938bd880d71e146cc406786321a82019c7291691006e26383c1089e1b543954015825a005438983490db6195c18282770766185400d86310df617c42d286950cc6161c2bf8180803704b400a871306921b6c32b830504ee0ecc30a85b30c7a16242c0858f0d2a1bdc33a81810be100661a88d36802b1b6c389865700e21a342ce85f30d2200540d586bf0d760cf41cc812d069202d200bc55d0ce50056038859d0db61a3403380150be2157433c401580ce1b6c32b8713060a04b41a485f300e21a4434681890066009c03c85a30b3a039c2dc85a10b76005c2eb86410d32138c2a986b7028a113425e84c308e62bcc0778019003601ec044852100d604040458491102a20443d1872d06fa241c5718015125d022e26884cd125501ae053806a81132cdc5ae8b0b120607c456a406b834e1904290806b04ce069442c818509221334560808d11ed01ae5288b3b120e2b8c5b78363011613343838162803703bc2eb8527028e221c446888f15f21ce43e5872d00360df403584910ad2133447a8abf1da62892035cb4b147a2c240448900803703bc2eb810106da0ecc12b862f068609fc00d8ad3058e2c2200dc49109a21334494401981de1904035810106da06641d9808704ae006c4d989cf13a2269445e89bb122a153426680190a3e03d200dc62f109e216442888950e6a0edc00d8389017601ea00dc8b7003602f205dc9d313160d842a686010de101ae32080a7017601ac03d88bf139e02344bb406b8da20e242b389bb135a25c403589448177221c4478af90e5a0df44d98989129622f4044c08b0229019e36d86570e260c1409685f300e21a340c4802700f2168c2ce80e70bae190434c8067017611342c084170cf21adc0a2808901e61be41c4888f0e5a060418f82570c5e27444c48669138103ce36d85f300e21a340c4812d00f2167405d85810cf2019c2eb864101e5022636d85f30cae01c4348868d031200cc3898305025a01e42ce82e7014e19e42d180e70b4216ec00b840b0bae190407b8e1d011203ce0bb81270301022605380891ace3aa47578241085e25ba044c0a701e63ae46bd842b011103ce0798d6f0ba210a40228405116a26cc4c081f112dd03de0bc8d0919da340c66980f3848210cc4b740bb8db6195c3898305025a17cc03886910d1a0624019802700f2019c2d1859d01ce16e42dd80170bae190434c84430a7a03cc07b8557028a107402a822d044a0d4c0bf82b3031a02ea0bfc1790e121be41c4851f0176223c1db82cb0e5a116437a88bc81ef1b6c2f9865700e21a4434681890e260c14096844304d20aaa079c59d02fe15642f8407988d601e420e40678e261b6c32b8305025a009c038868d0b46167407385b90be61a440c480330b76005c2eb807b00ce175c36d85f30cae01c4348868d031200cc389812d0b76005c2dc83050b461674073802700f6168422685810cf20b9c35b80a701e62d8c5718b1114a22dbc07b866910c903ce13381df0c5e21643de80f3011b1814046838d1a760ad40f68d2880f72cd45818acf11fe07c45aa406780e21b6c32b85b90be61a443468189006616ec00b807b1676241c5b18b5d15c61334227801904ca02341ef8067017901ee36d87130cae0c14038868d0b46167407385b90b4217cc3488189006616ec00b85d700f6077e47b890511d2239c1e081d70c0a389a03dc267034a21643de845100f603ce56a8add1582131400c83de80f71814046807b01e506ae35f85570d750696228862e83131674319403388be22b422385f0802f1b6c32b80710d221a342f98713025a0d2418285d70c821a640c485a10b3a168c2dc80e70c6606ac35d85f1004e05142718553089a11ac26180ef034a04041b683b304ae005c0ef8a89152e29dc535895f123a1c1c26682e91502153401941df87120f3c4ac4017911a223c606872d0c5e29d448d88d7002e29a20d5c5d70d3205fc1bc855d05ea110c2618af3089a) (ReplayFast.packedGroup 6 0x5d471c40cb86be1cbc1aa805306a20f8c065886c82eb049c74d803d1b1e167c2bf8e57085e05d201ec35f02320bac01e882c8d031744475429d88660a7233cc5a51cc918be35d852d0dc915a62d38e4a8603168472540c98602351406483010c5d03261808e6901920c0472d86ff0ad119d600383228b1709042158edb1da2162c4098c011e1915a67a2884d034210ac2b48e70895f173425745698b3a1d347368241180215a2180c0c90602350c33a867900960bcc2e885a51ae519e602584f70a5635d233ac59f1a86012c27b852b1a9d0c0618080c88cdf0ae4458466b9c7619ac2cf866e8cd70fd40bc86db1cca0c3442a8f108603011c48787e30cea19ac72e8e77060219de2d28e7a8ceb243c3fa80470cea10ac04f84f70ee6100c1da82708ceb167c48787e31cca2ba4219865f8b3a3982064c65f071d001e003811905d60324116465f8cbe351c339c5a11a81197e339865f1c9e39740238343008e00043fa81cb0b4e39fa339c65f0ce6397402380010fea072c0dc46739c96011c3918f17043a122400a85c51ca9197e2d0865e8cdf38ec732835986b2398a32fc04700021fd432f8e4a8cd700043fa81cb1cb919a66a1807507c3169c1f046639d321c3c759465f839615fa325c5d100e9191645085d11e623b7a31ec009071b0e3438b46338ae6356a18ec0851b69024e00a80930639185e2e8862a863b185c36d87f7063a1a9a317c59f1cd10e3e1b38e4c823b04742f6810709420ae41c7444f9052113c7e4461d8e5e330a2b7cdcf0b3a3732132c43304821e842b782b904c9185624480150f0518462ce8dee8277122423a813a8c1b167c723410d82e20432305c2c107cd170e2e18cfc8c0b167c738402b8c1600aa0e6c7890f2a07322f0c7110e7a07b41ec82630bc22312301c59f199517562ea871a8c03212c5bc840488bb07b426783d908b915962558564871b0e3448945ff857e17ba2f8c5431a9117be2b48e768b93005473c45c3802a33e22dcccc31a8e082473b43738086011c66843238e5e000c17ec46f055a13242fd853506460bf41b945b38b9202ba2cbc2990b79163e39488fb059f1e54167458d8526244a2c1cacd1cad15fe2ce8e528ad3011c1e74567974e2372104c1ed04122d4a2b2c2c50d9915761298dd48ab30cdc2d38dc68aaf0c340bc45518ba2131a2a7c6db002a1a0c773454d8076001229ecf170ff10e161c281c48977174425d451f8846197c5a8446788ce37321a3c05d00de132428f83471911147e02e806f173a1b7446944f189360052262c40f008a131225fc4a509e1119e2cf84671ba637242ce84bf1b9e147c6e544bf8b42371a233cdc90b3a168429e84671b8e373c2108337097710a42cd88f90fc224b2233cdbb010e119c25d859d066e167c2d1854d1b8632c425f8dda8a9b167419b8429195a152e34084ce88cf167419b85a10b3e168c6e08dd7097e119a29ecdc90a7a36ec210859d066e18aa29ecdc90a7a36ec25dcf250b3a0cdc2d1854705e612ea233c46b08cd151e0228cda8a7b37246dd859d066e23742cd8ee90fc214f42a3888b0942120c24484051959151e2ce85a31b861304658453d8b42168c6e084c1195d14e625281a08a5712942ec45279152166a290c2990419147e25281608a3b103c3b7433386660f1424487dd090a3cc444045138856140418d45038ef614067ea88f889e31a04445417d809205f2268c29909a102e61ec80b889cb20dc41a44e381ca166a270c6810499134616183e6889f0ae422744c7885206ba060c049018113167a285c284af000412b43378ba2373a105c73d066d00ee1058329158a157c01d44bf906a3b4425f44c1815e3c8c0f688f308a106962e981a4897f07b45668dc4834b12940d244bb9e4a11ac66c44b1881e06ca257c40d036512461ec80d0891f0a4c01144718ba63752235c40f0ede2b6c5e844679a3632bc7928cdc870b0a4c1c2445b891a0ffa22cc21b03890ffe3e6827111220ffc79343f588e600540bc8489061a0fd222ac2c1041911460f68754889f0a4c28e4447891200520e1c0af16a23c8c24481c305261a2a21fc48d070110e6252884a884f129c15f883e88330a6429143df867a046456282eb09420ecc3e9820707a621f2064c0c9040e00d217dc2c107ce1ca4149879509e20742105c86d10fa09e417d820a86e7046417241db88260a0a095c3d9025507360ed8b69061501b6562882d06e60b84157806d039900de24184950a521cbc416811910c615641ef8036882b1564416440587b20eea1f4c1f516e2009c0f2403d89620d44116811900790eae42583ab06150f96340884a87bf0f8c22143cf84123c321e5c43b07a105f6217817c876f174c1d7c4f50edd0e8621488f08737165c0a94391914e03aa1c7cf3f03b504260858108871b0a4c0aa43899bd2360476a8de4870712342a8437d852601b203cc36b00f20cb21bdc6c30be50de618b828686ef350c1208e1086df38e42ff8dc686cf168473443638b5e384a09dc13b01d90d861bb80d304de0e64556435f8a0623921aec5170a010d4622184490966121a1a4cc0f097212243b884868687173403a434195d63bac44542578fea095a19fcd45121e372a19ec29106820a3218cc23107710c2e0f681c2811733440458d1e860b002c0e74301894a204a03dc07b1d49)) (q (ReplayFast.packedGroup 6 0x23e2d08cbc80b712941608f0b11be0c3429e404d8b56399201bc08f1a8e0684047803708ce01343b08cd11a8a0114207805a809b013401b846707fe122424681bd17560a4c6a6801506260834160859f1a9d06f6026803707fe1234244869919a235340228065002a35220d0cd43011f023c01b809f8ec2119a047c037011e33cc67b8049013e33d42ce85a119f612ec678409f80921a6423985a119e2027c1ff83b50341023e020804d006e119c34c808f00ca00dc233804d011e06f40208467081e22442448af31cd201042078891091212342e48e748383331400a8cc880e3395400a8e5080cb1c5c3a08001108a1734208821b0bd2244c032829900e106f601b8467009a023c02087170e821cec00087d70fea1a6420788a1077222442448af3034206f40f680ad0b7a007403082930c41068603e84cd00021fd421581a107aa100c29f84750a2e13fc6178f52837b1824207804d00120e34448848900021f5c1dc83d3038219340de8b3e838300240e088fb052603ac08c85a11b1d07060f381bd10fa182c2cf8d9c811f245c3d780410382396c0e38cbf011e39720e3c0410e2e1cec48b879500021f8c104845d03e5070655a84d51cc60c5414c84b90c163992047c0410d32168472582f30382364415f808e8383245c3c48041042e07040f381c6842f308c61389170f2a010410d82170432071c0f388fb04962d4c14a823d0ba9071e43e859d07a6099473041af885e061627388f8809b013471f804d030a351c01b84670c7639a401b84671f920ae419381af011e36541e685391cf506be01b81af0b4e393a0d7c4671f920ae402483cf1ced061672e804d838e0134089c59d1a7e01243af8074809b16740e3804d006e119c31d81131a8a013401b8467064e0dfc6a58429035e20d46878edb079a222c2528d4e8227071c339804d809a16741674099894a0612026c59d006e119c11c863b009a39b404c8604809b10ac0248467009a167c7e4832705de3f2415c844f022612946658e891b3a001c3228cfe822706140898e8685df1b6c2cf890a847300dc23382391f910b3e0d884e2847316742d082b91ca617445d441c7806e119c0e3863b1c75071e6a18e3b038e396c01b84671f920c9c2ce8238811f129c04742398572398408984a7094a36441e68e64838f350c0e381f38ad239820e3c03708ce38ec7e482b9079e199c01f8cf30ae2113c65f419f885207ca07cc04b0c95032621481c6806f00dc07c80c9033e012c08bc3d900020fb43eb80fd89422b0c20240fb809600ea01ec4290ba20cca01dc1ed0e520b3c2de4037819200dc07c803b1a8e350c02587110eae00043eb872910d21e5425d8257007a03ec278859d1aed03ee2ce86991af209a42cf8d7b01972b2c16284ab01f607ac33680fd022e1aa4187403d8b3a345201dc03d019203e401b8127019600ec025835f06aa0d442c081d50e5212ec3ca823905de16946534239823208e414f81088077032401b80f9007a032c0938ca30e5e00ec01f837f00e9032e1af835506a20e9402581270196106a1d2c581024e328c6aa81190e5e0f8c084803f10fa1ca425c81e70f2a2b346b7403d8192049c74d80f9006e00f41d28ca4807b049c74d803d1946012c20dc4bb0b3a329a177cca91942106c56640f9806e03e46a3419f806e350a0bdc4d31a2505d60378b9d09920ab40cf40f9806e16846b1804b0b3a192c6b240998ba2162c41a40598b42333a01bc0470e223b4439e80010fc600dc064809900b211746614059808e1c44768873d00021f8c22e8047197e10ac2ce8058813300dc04c8e4f0b4e011c2dc4099813216843414099808e32fc2ce82091cc1016628185d1198d00de22480590192075401b80f90342027c25083d3173a05ec11c81a10942121c27380470856140c2e88175013236cc2d28dae847300242a6417b877e011c3888ed10e461eb41608acd0aca21ec0f3826b1b6103e60648059089200dc02387111da21c8c3d6817b024e03e411c8e4f0b4e17fc6ca423986be042c08c835506a2160408484b91cad03e6160870f034e21ec07c85a71d8613c476040f99d5613c47564037808e05ec3fa8127089a10ac0d084a1090e139c01b8403081e011c21585030d22026604f842b008e1c443a387230eb205cc15f841f01f2193404c823905dd113609380cb008e1c44768844d0c0e16842bf444d808e1a4403a444980b203242f7844880770d7c00481d506aa1cbc1d2803b06a23234230846d0b022bec3124449808e09fc18084491c950c566c883151cc511263888ed10b56198c3674175881e1cfc20184a10fda120c77485de80b303240ba80591c7e049c0658d8d0ad61674721405982ea03240938e9b0d0e01641d2842b008e140c6ca85d10aca060633b8e7680b3004c09380cb0856011c7a287230e221dec28187f50ed61d1c2508483090e125427384490806113434881730dd6060404c830d0a4a0a3c02c858c8d2316743b14687819217be2f78e5c874b00241df81d5105a1cbc194826b094200ec15c83a48bdf049c065859d0bdd0a7e1e9829e8bdf36442b58e6082eb05d434380c91c7e049c74d85ee8d1f3c347b588c28bdf1a342d58d951cf60b142d385ee82173b5425b81190d1a1424085468d896e20b2343c1751c9d1a0e02386170afd05d606485a10602) (ReplayFast.packedGroup 6 0x39d2046c02b1c9e103c0dc803702fe0a9c233403999ee3c94661402381be008c0468059005600dc1b2846710523f2419382930572129c1d585191986079c0688cf700720f4c21b84c91cf1034620784c90bd639e2046c059005600dc046846710520a4c0288081008a16f430e408d89ee012c20386c91c9d016e252808c8047016c0d5815908ce034410e803719de3c940118cba82b313dc0ac41ab9c76034602d80590056365401b80d100560564233844f03430a9c6614159809606840de85d8823b17440dc40d189ce13dc23383270b29016e02d802b0b56393a02dc05900b6034406fc02b1c7d03460f6802b006e3d2467b80450b1d016e02c803700b603440958cba81a3016c01b80d108ce01443978cba81a3103c02284f71e523c9c244808f9c8a00540e3405b80b600ac01b80819e9233da02dc02b006e103c02d805110520a4c156872f0ffa22ec664405b881e00ac23384f71e52330c02a802b03aa0c8c73c40598056397201ac7a7048500ae015803700b6143c55a8af30c76128424482a709aa016404080c3011e18046648cab05320afc01a8608811f168426a82a7011d030e7dc80df0f69023e55a8cbd1caa0a640d585231cae12e46c74081806e016c0158ab50c762bcc24482a70b4212840408e3880b3128465f8e631c760a64300852300b206ac25a40818c0232ea03fc3f907f501c60228cd480b7020408e805b005600dc047807103da01442d08e4d07b2030c67a807f08161c741dc82930f9e082c1d64071805600dc02885a100e20f641ff80d10912123406185c300fe2eac20582930e3901c6093815919e20ffc24480711756069c1498f230615056634c8045081e01940388890811f396c0f685a11c960f640f984ed0b3a39940e181b10db6005478884890526092202dccbf011e33041ff8489091a07042e6805b0c050476040802b023a08f4660411d8056092c132802304e101fe0f68165001a056403f82150156100444b4023889e00dc0118cef018701142f04023889e07b40068023046e030c6c684a707ee07341d540c382ca085c028818f089602840a684230186141c08e844284e300ac01b82710b4238e2138c1ed10520a4c156830b0f1223ec0228331091a3d2467e4265849600ac2278e3a849700ac65f8cbb10520ab422d8cc8847b113c71e41d98e521e540c781d9143e0ca211cc009031e04641c88328845b04642f6407189121234038421d881e011444883430912123472080151c89085e028850d032605320ecc18f10fa0a7c41641cd89122eba095cf2519dd02de2e883a0810300ac1538036806b1744106402b816e085c233802b006a0202049c35f06aa024c1a840c786be0d42040c04b0976095c45187290f5e16742cf8e431d120b0443d84f11d0d00ee4428080806b119c015804b016e085c25d81170c1202dc015821708ce00dc792804b0e221d5c00087e30e5221a43ca811709761a642ce859f19f63a2410484a3019600d4348402b816e085c2338037005600ea049c72f018e0f8c436403b812600ec08b8cbe81273c9404980fd808633ca049ce3b19e603f40498e5e81fb1ca43d7859f1cca13c41ac402b88ce00ec01540cd8fc206fc07e884a810307b40e6403b807e010c7a38cf2805700ec65f8217016e00ac040865e8127104c10d863c810317f4095402b806e3c94388875700021f5c3f1872910d21e5401d86990b3a167c040802b1d6e3ae413480cb006a369a015c7951cca166c01a8d9100562222040c0010fae024c00a80810a12124c23f86350879008e1ec81ed019a076414980230f2902de23380b71cb6012c2ce874d0c55020600a86db091202042f942178b42119c180859d01f2394a00bc6b9002e1afa104c0010fea103c4068adb112104ce2e8846a825706c431540b7816e119c099812b043a1e5c0dec04b1e8a1f5c3fa87e309ee0bcc3cc83ee825704cc05b8467006e06f409584f70b4e11cc72a85db05321234794863117e2102c1bd412b89ee16841048631002a1b6c095420989ee012c2698e50837b06f402582090c2e331c2cb8e86841313dc10385d110721ffa103ce871e4a3ca42078cfa837b19042d084f71ca617442b9890d091201c2099c59d060202dc09981bd03e7398c65f829903da0fca0dec1bd197e06c40f683d900b6070c7324133816e119c18080370266010c7928cf2837b0fd43e2413384fe1ca431587af08e619ac0d8403580120464175822d040e031401a40b788ce00dc05b8133037a04cc27b804b0b4207cc0d0852b091212341a1820906ca366a104c2ad002a1a2c74141f389ee012c6c78407040104ce71d8d910b42392c2538133007e082473184d703e508262fd82b90ea207ce3978cbe8267075400084350076163c40583d3197e079c2df80090072398c2cf82fc816f119c01b80b7026606f20e3c4d31c8104ce27b804b0266068401d858f0686122424681e70382002408c82eb006a031411641338266168472a848d043904ce2fd82d7045a168432084f70ae6394403886db0c6e04ae24484630be502de71d85a11c96071c731848d0256399405b813305ba0a4c1ef8249197d04ae24684a5025611e465f8043000e33ca0e3c1d50bf60ae416e8e65094a1d4433a8cbe837b13dc02585a11c7214ac30641a19e4e3d1413888f910161f5c23b83c10775)))) (q (q (q (ReplayFast.packedGroup 6 0x3994071c04519fd019e0c4806680f3169c1284013808a338a001c0670312169c38c81d50026038c2be835f0b32000c03c842c81c7004c03380371e921c640748487090606e424a843b08860f44071851503020a62071c05101c60ce40a4828e81d3128401b8f490e320a640c0829f0266094423540038b1200dc7a48599093223941b0852f0006049203cc58900ce00dc7a48599093223942978125000603a419e829105fe01e419680a10732034a074c4dd020a03a415082e507320dc406980a08027168400941339cce36440998e60853f340466a8cfb02670b1434f4013826600dc79280130533337c6f381a30529004e0c080370026036401c846b1cb904ce2d781331c210a56207828315b61dba099c5af052a37742d381331c310a5601b85af04cf3c9467140678b42169c03340d983b23972033ce3f1b2a39dc73d85af00ce385406c8259058600dc15382951cb9036601b818110be37aa033c5af00ce099c70e8dd31d22173c06c42678b5e019c14c82591cce099c6e4429981f23732033c0671cca08fe07c8dd280cf1a6470a8e5d05861744785875511be20d410682ed0eb23b44197879d111208fc11d80f917ce019a14ac0750eaa01143fe8cf7103e37aa138cc9d103e32ca06cc2bf01b109b6207816284b317f42e886e6823713ec08141098082336a01bc0370531013618b829e806f046c02685a7006e062408d8271021238ec1608e670b0a3982084c037031200dc08d826d04b204246d0425984e20b0412c426d823638ec13882c504b300dc08d8e611e1a1e543c98ed10f5a20d476481b105263bb448b8cf2846b0d342f940378b4e0a5408d85a11d62168408d8d6b006e096425b8483091216bc08d823504da18ec1bb8e671cca173c28f844484db096401b8e9b1e760ae425b8483091216bc08d826d085a0f441e983bb0f9e06fc76888af1e1a38b2136c11b0b4216bc0c08e2884b3096408d804c84b316bc01b82590c76200c08d8e6102360b3c08d8e6704da384212cc11b1bce119c08d804d0b5e046c1558d6d1a22096469a8d71058a173c228862b194600fc2b88372855716bc08d82ab05950b3e2d08da48597011c37380748557046c0c08e10853f13cc78140378b4e046c71d80370236398201bc0370533046c6a14037806e0a5608d8de6806f16ac138803702360a542c282c10e950a5608d85a11d6909c608d85af1c2109b6162858484d32e1c03a4267862e23ba132c0471a85096669a81811a4508f628a848484630ea438741098b5e04220f7c75514f208320f0c2c1026d06be2d78e1c8333083c711411b823606bc01f8005001e07ea08dc6690b4e1684271810b8ba239da084ced50a1212dc55a810909061684008810b023603740f040e781ce06620f0c1d103c2074a0eec4b7090e07bc24141c384620eea0aec2af02b906be0e1823d0302347c0e1823d011a07740d7823d0c763a6c0e1818108e60efc6c083891e76139c15c868e83bb070c11e81af0c76119c0b980490e3e3d9404e808d8b4e02320d7c5ab035d0276024842f013906be0e185a7047a060402481dd04b2361c7058ed50ba206ba12cc1811bc60124160825883bb070c2d3823d030201240ee82c504b30f3c6f741dd9bf60774705403584b20d5c19782ed0069095e2608c9e84a317442e98e8a849712dc76a848315fe1a340dc42498ba63a4211ec23d1005090e24d8baa83bb09040ee423d8b42169c13384e2843b01141e142179036349a105c2410889081e1ad82ca83f701140248cd083e71734206828283df122427388f911ba108c7748bb907a107662e98e7c838716bc0e141c78ba639220e1cd2f03f60e72034c069060907062d38dde837b0b0c35281ee822b103c08a4083809e020a0bbc8d902ed05be2be816e8373154c1a741ab8096151a05ac47f016904562e98114833709b412841818376008a073c2f901cd05be296819b090905662d78e2281f713dc47c40df8046379a046c0231bdd00ee0118df2805737a4011c02b1cba00ac01b808d0076008c55a8af3054e12842448601198500ee046803b0056119c02580230976037c305818081bf008c233804b007600ac14c8e7909e2095c73a408d807600ac01b8023011a119c2878af309aa0a9c0618d951cf2106466140c5818a0282068c04500e9032e15c82aa8077037c011863b08ce00ac01b803b007203ec72e403b81a200ec011863b08ce00ac02185770b6e1e5443487d702ea1c443ab85e10d32397473c84bb04d239dc065867681a300ac71f80230c76119c01b802b1cba0236727804b1e9233dc08e8208807700ec06f40598a1e030c579403b8056365402c80230c76119c01b802b1cba012c01d8117007100ee72e83bf00aa103c237835f02de0234068803b19850346004811910621ecc29a408d83ce09ac3fe405980b2023401581b8811b00ac727405980b2119c011863b0a1e38e476a8d8c8047008c0158e6880b301642e88023005600dc0258e691b2a393c25b8ed50906139c2448f491046114a040c04519ed01962e881b91c9d008e01b802b0102008c0158059011a011432682990d3239e420780850c9e0194068408d811a0164022802b006e36540ac85e108ce0764661408d80b20234011417f9e4e111c103408d808a00ac046840f1986165c13188911cf2086c068c489002a) (ReplayFast.packedGroup 6 0x37740558f25098a337a055c429013a0efc65983d9099e1f643ee873b1e621e7c0ab83b108ce08dc0c78051089602840558465003e110408884b30bd9019e6fa8105013a379c0338d1f0092144a033cde70852041404e80670256139c41a819f1db6012c02284cf08ce337c07f827080cf030c6f384291bc637d46f982df08ce032c792806719be1284022814881973ee46f18df5019632ca061c82b1bce10a46fa8de305be119c7dc84291bc637d40658cb31e4a337c06180450309032e028842907b2246426780450fb21f743ef8cdf0e761e7c3d683b1046e032a0a4c40f068100f61ec803c8243059c09040d59f72063c2ca87b5068a0cac1b480d4827f1214638848682430b641c98291067a0a840bb832c8187030c242409d9bde37a404e8d81094e05846f3409d9bce174409f887f1bba04840b084a102322b1441685ed057205c468f8f0d0f220272090c3871b75041e151828c804b063c083810f0242009417a84bc827f37bc6598de7085215d42674139823a37ca099c18f145a1e02065c18f01422d34055830d003e032c144412b8972121a05ac0b50986157c0a6409b815a026c388411f808a337a08ec59f1bd504166fa85cf1bdd03e6219804702d5039e0ba8346817f1224198408f8ba63332046c761195901ee27b85d10eed00ae02587288047011464e4019800637a4001802b0046384c00181810de6006467a8079808a18aa00cc00304fe006466080791e9219c203cc26300f2085412d40798b7a0734448402b88ce169c00180298e9a0e1a011c1d500510066011801900f601e407f859b01ca1cbc01f80511aa2023c66840238006006407f80230056002c002805101cd00ae0118003003203fc0ea8cf50056034200cc07b004600642338471011901ee011807b0016001405f805101f204142e885cd07c2002c00280ff007e0ffc244848d0b8601b41608f60820b002c13440f98006002c002805101fe039e6a28cf50006191433e40bf8032008c03d83bf0ab2023600580af0b56036c6e9407b8046060400c8dbb00f61744046407b8302166c0048fb901ca347a011c5af004601ea047c40f0271008e07f80090e5e3ee401f8d2f19c6103c2d380231c3101ee2d780191b7d01b60da8a7907cd006600c803680773c9407e862a806f168472e4023885e1a0200cc5a70046006401b875f09ee20e4025812b081e1f2409c8489011e392201bc07b0047169c011803709ee0064792803b0ba218fc1288cfb081e05fa01dc00b000a3c942d785ab010a13dc02581270b3623b4404840f08fa01b466a40238b4e16bc1c385d104a237bc0118e1880571bcc0158e12806f000c1b34019803200dc01d80f90b4e049c0058005017e16bc3af80e709ee20e427e82b51abd03e601d80370b4e04142d780f8820b17442e68ea281f318cc27e80e789ee039c698403b80f600de2d58019001600ec01b85af0b42047407c406d894201b207cc127000a02fc07c829309ee20e427e82b508aa35f207cc127000a02fc27b85a710720ad407c40db8f621f6a01dc5ab006e16bc00c803b0ae6352201dc03b0016169c2b980db058218fc0f740db83e23b1a01dc5731c2d00de2d581270032002c00180050b5e00dc06d803b026e08ac02940db81b600ea01bc003006e000c005803b03de036e1608e70817f3bb402940378b9a39aa00cc003003200dc11285af017e036c2d085d31ab213f4073c5a70331036e0258d6100021fd40e585a71d4d02fe0018e211d42355c2e984fc80f7000c71e40378b5616bc03d85d3062e04fc01b8d1d1e1634b201bc5d309fa378401b81c080f700646fa838b0b42036201bc42f05bd00662d585a10b4e00dc00c84f701b601ec08288390b360394695407b8b5e15cc093807b0006174470486db02f21cbc07380be80f715cc27b804b11ba23b4486807b1dd212241da84fd002a085a082c5d11bdd036e0c084f7009616bc2b980db01f220e42e88e3081f334f41078e3481b70604082807b91f2243424480151c6610bc69c403b8006384a01bc0031bd20604014c00306c500662d085a70052000c0258019006e03e475285790b8900de0258e9f0c2e37da00cc037010a36bc27b85d1003220e40c08d84806f012c0938003006e380c03d8dad09a23afa01bc04b0ba218ac0018de8803313dc02581270006174447c85af085e0062014c003006e060401485d1007637e2014c181119a3cc40148df91a42072c6fb4029830200a401dcd83010a380a014c8cd1e6220d47688181024e00ec7858557005100ee69681cb1c0900a602580290e1e13dc042817a806f00dc2e885cd02b2049c001803b02f216bc00a830d1c5e362c71b84890d3900ee18e8eba806f166c09380030b5e039400c40299a4a380c0be8e008007000c25b8483006e01940148003096e120c243803b023d00a600184b7090e120c294803b006e00a406d411f83722bfa014c003096e00dc7dc85ed024200a41e540db95fe065c1254067831e01447dc85ed0f02047c01282e106e20282032c18f00a2036a01dc5a11cba00dc00184b70b422ad401d893303560efc03280668077168401d8125830237aa01dc5a70b5e00ec082c5d11c31019e0ee80028077000c25b8ab508ce012c0ee40038b56019c00180371e92041401d8e651be633fc74885d308d5041600181ae81d3)) (q (ReplayFast.packedGroup 6 0x43600186de8213009424f4047808e042204dc04b04c9025e2c4816e80bf017c051402584060572010c0250145007e68f817d1bca379c0d184e2803b128415c87170e761c7c7b280ad003a0f04010801f03ae04440868096803b0ae402087170e7602b404d88b303ae05c43f5801c832f12541a541858b4a001a026c047009905f6003859d1bd505de21084ba82e7000c6c741598006392a0a5c75b1b2104f61248e64811f023c65f40a3814604f40b9414199e6174467d4017802e12242f2413d81aa16a402980490c2e0502062ce63018a3992099c75f1c7504b61b98d18822f186c71e410b8b3a38fa07bc42b0092140429340e3808233ca041c08304f203da06ac5a31a8d03163458e5c816b0c5c27c8ee5051219bc09e40a38b5e1a1202fc5ad00bd01ce445817d078d017e2d4805f004a014c00180731ca617442358f4919e101ce01280031bc9017e2d4805300be050401282a71e4a06ac25d405f804a017c029807308ce012c0518117198d028e029802500be01cc233807f809612ea039c02500062ad45798fb900b2136402884c3016a157c2ad80a300e604b202fc5a900bd019e0018e4e80bf168c02982510b363d24040872880b7063c0a5403b830a390a012c5af02d61a142d485ad0b4639ec033807f004a168c02d8467007639741b28762807712942cd8809103200ea02dc5a30b5a0a9c72e810b00b50096033802500fe017c2d180c50193042c72e40c58b362024062407f804a16b403381b100fe3a24732859b098e3bc46ce80c9107a119a03fc067004a06c403f40c5894a20f4233881907021234731407f8b46166c40488df094a01fc23388191cb901fe7e48327057214f202fc5ad0b46153a012c5a9004a39340128e6d1cb6174421483a10b3633d43f084cf02b100962d480251c72009403f875f00be0314722848d0f9903163af8067002a12241c08c9080ff009471d405f8b52009471c80251c76390c720842900be1f8477883a319de3c942678cba804b1a1402980250b52119c02584f70b46067c73b40258b5a16a40288053004a019c2d1807f0912005406a872f018903562e8861e818b166c3f0819700ea1d8425f80e280ff042c1c08e7a80b7166c3f08197098e10a406a40538b46397201dc4a5070217742238e62804b16a42d681b102e60094233805300b600ea029c1b100a6016e27b804b00b6067c7444053997e399425283e4804b06c40b9806700a604cc792859b10123bc403f802501a233ea012c051085205dc0c184e7031e1654062831f1f720b4c012413391be1eb472f8e65094a0e0412e84891cc608e40de8d9080a7049c03e81b100ce1a64099859b0fc2065c3b084290b362024778807f02ee139c0c18595061a1c9c15c8052832f3a2421c8cc68307365c1d18cd482ef05dc23e41338362309c65f8e65094a016c1c0859b0dc61f8426683db079215041ae40538266014c3c04175894a0e04106864709c905ae2d18e68824315ec73a40678b5204e403384671e9202e403a41039cae040c72940fd8242373a05cc04b01f9019e2d7806702d605d405c8e4c82eb16a438040b982ce16b41538d93198202e4738416b8ec205d40b585a91c9633c472980450c2d05ae0338761054e059c0cb85a90b5a04e40b584a70332060c3ba8cfa8307103c0228182833332fc05c8e6482d716b40b541978b5204e40cb81390332399c1d08e8a8333342c2a88d06832f36ac66b83a11b7105d62d48174803338f400c8e5a80cf16bc2d480670ec21bcc67a8e5b1cda0e8472640678b5e014439780668323071c71d40678b5a019a0bfccef008a38ea033c0670b52390c71c817f030b173c724417f906a3b6c65d84391c8d05f61ec8cc682f7020472e406780ce05e62d481418b4639da09cc2510dcd019e2d6806681ab133c655406780a21cbc0a084e704b2019c2fe80510ec2054c28885890996064409c826f014605c406a859b10121a240b54139899604e405283a704f20b8c0f241538aaa04b20a0c0510e5e019c2d1814102e203542d1814102e209642fe88350eae05e40b5807f05863aca0a0c0510736054c1cb839906d2091c0a04179853605aa06ac5fd0ef2363c46f8e5709520b0c35140678b5a17f4028800501aa019c3c081e308961ad4265851082ef129421480e3081105d60038de482e716a4003416b9b2236746cf82f11b31031612280c482b33c94660414983be20d20a0c21303c904e62c484cb01a60292090c5cf1ba9047602584fb033d041624681da81971034274409d8852017c77881008137010404d40678aa614442c384bc80a7156c09640079bde02741df8067019618ec6dd80071be605046c0811d1a3e3a6c219817304aa16b46ee824f0bcd001e08e8de71a3e18ec0828cb31bd6168c6ee886f1b021cbc0038052823b18ec6dd8de700961744214810519663c944398cde820b174406140cb823a378c6f385d11be6032c68f8deb0b4608c46ee40cb9be6379c2e880cb09c23602065c09d00ce379c21485d101963c9402c81ab0a05032e04e8de70ba2032a033cdf500ce36040828d1f027212ac18d4105820a379c21481211e4a23c466f4121820a0274065ccb301870f64055c8351db60f1c56381c280cf37d404e8067028237cc0558d1f086637ac2d1820b1bb902ae6fa809d00ce05046f98de70242) (ReplayFast.packedGroup 6 0x1043798cf51a8a396c02dc42b10e5010607180150082334468080c119e50106246801500220f0c1798f4508ae350c405814b00da20cc15c84a1003a2b140474027831e01440e08027065602a4050839906d2119419480d280671654028818f00b605a42888553105a054a012c0411c7100560c48015004a167400180331c9d016611581e0806700942ce80591c7e00542ce8011006639747dc8ab509422bcc24487611a8e044c67b40338b3a169472e80fb1b9a012c0088e7b03c20854115803319ed016600a80250b3a169441a80c31db601cc02c8e3e80e72ad425083c91cba330c21582a71a8d016672e80f71a8e3734008804b03de08241608f4919fd009600a8003002207540128e391ca6392c2e8859b0cca3bc46c780590b6204ac273880d118633c47a48d4080b3000c2e888351da2167c72b870f1a820e1c0e54025804a032400a800303aa00942d88011106a3b6c02c8ab501c2128425c807280b301fc05e815502ee3972012c015004a00442cf80590266024c7dc8ab509422bcc244876106fe050408281139026103c1fe410583aa39841bb8e6508662dda049c01101260cdc2e8804b1d12078410a822b028200ce20780330526182a049cdc91cca0b040f0822b017205042bb860b0f2a1ebc33f40598022005441a8edb01262ad425080e100b201ce153807301ad038655a84a1106a3b6c3b0815501c612ec4638d428127004400a802500fe03c4102822b0172038404980d70976390c3328d9881c300440aa80cf0976035e71d86651b21009600a8003004a393c0d8859b1de2038406181a101ad03860d8812100fe02f6792803181720bca012c1b1002a000c008859b037e3bc40128e4b1ca22e1c39840258362005408288351db6009400880bd038200c45798ab5063e125425081ff078e073c1e98277036902f600a810506be044c158890900622bcc28780e10d7a05440a78051025e04ac05e40318362005405787b10b363bc40df88351da2004403f80f102423c94049823302fa00c43d583d31c7632046774121836220d47688155028a0ae40908e5f01ee3522090c15502ea04846a1417580fe03dc0d48e3b1b92128456281c2828b07547658f0d028a35220aacd4b01ee39820a2c3770243108436c4113820a06c41af801103a61fec421807f0a1e1afa03fc0c3198e32fc03f8cac820b126c43b82b50f8d00560c48105002a38f2082c189020a005436941058312005471c8105002a38fc089859d0ebe390c1c384290aa205846e2854b1b1a12841168cba821334fc2578e40820b38ec00ac015020a16ac0088005007e1ca43ca8e7b0c1629e456641058b420052035c40f006701140aa8716802b04240358033020a39a40ea8015002239e40ef8e7a820b041401985a50191041601981050241005643b82b50db6005432c849d0e0a0512090c27f00220664057410580d600cc00880bb020a0a4c15a82af015e23743d887a50242079c0e782231e421bdc35d86c31cf22a8473441218eaa18b42d288dd0f4a02bc3d88e791cd239dc2468aa107060a1c11d8827066a3eba082c01103a2079c33285a5020901ae084801100d60ad40198175024239a40cd8e7a82431694090417590ee079c13f8011015e199408285a50331041631682370eaa0ae473b82411a8e20d476d8e5d1b2a0e1c2e08dcc80d7042401980fb006601ac7348e7b058205d473c406b80d616940d8406b80d600cc7a48cf701a2396c72f81051cf101ae03581098066393a07dce5d0b9a39d206bcd471cba12bc73a4099808e01d2035c5a5021200440d880af0f6201ac0f381d1039e0a4c15780d7090101ae01981b1015e1ec40088665021218b43aa82b9013201ac11081fc80d731dc008806b03a60a4c15883b301af1bdc06b406b8902089c37b80fb06da0ca403540fb8c5e1b0204cc01101323e840d888351da203ec5a98e5d070e373a084c5a5021105f60c18d90821300cc0e381b109c605f206bcf21154900ce0198877056a042401980110b3e075c43b820503ce004406b809883370b043db84a501b61224435865282131b6c2dd865881af035c27680db07b2236c05740d79d0639942488cca8133077472d40338b3a00ca020cd411cae33c4160804100d9009e012801106d604240cd8027039d00ce04c80331c9a39547298e4b002217442ee8665107212846c784e709ee371c02880d70bd9026601980110b3e026473882c10022078c3a681ee813302640f185d103de0e1c15c82bf05823a346e98d9d058e17720a6c4d7084e32fc14987fa81af063c2ca814d064a035c08440999d0e077c7444033802207940198e530ba2167c0e64033802207942cf80331a9a35141bf843f1a9d00ce01985d10e9a3a1c04c8e888067012401941e59c96167c0f1ce651cc6396c0efc48d0f6d077673584911981075e0e68e510b9a392a0e6c2811cad072e7dc8dc6830736642148182819f033c0e741c781c617c46a540fb9a86352c68c8421085203ea0e1ce61053a36420bec17d0b3507061ca82b1021106f60258de683730c0c24241b58b3e171a0d7c04305e5068e7308b531a85067e0718074817302e40d58dc881c707ec0718d42833339ec06d8e3e82fb245c682416f8f2a1ebc3d54019800600620aec0450f9104b6001878c808f011c096413f800604fa088c0131c21))) (q (q (ReplayFast.packedGroup 6 0x1ae0358e0e80ff3cdc02f406d801204b2013c07f0002009c0c0806d010e1744308408780fe000406f802680db01b403f40198302000400c8de680ff01fc04780868123002c0fa88aa811f17440bc408780a601fe0348e190ba2384203ec051014900d60108ddc80330604000807d00322fdc1df80bb000e17f400f808700fe37cc1608f0b041a1d5441a8ed1006a3b2a03fc019030200040c240198002060434c806b0032381c0008ded003e150c7a4811e80330604000827f0032000c03f407d8002174c2e8807d0302023c703806a811f01f40c080838002001c2ce80011bd501fe30a83fe80fb09442e980738b3a39f2038c311052e0a1a026c59d1cd20134031c5a50b3a39ea026c5a70b3a393c02680630b3a01b606c80010249013603180010b3a01340c08e7d034a3972026c6e307b201340688dfe80d700046f281811cb101a62ce8e1480c716742d48e148067174c0194061801a2eac076816d065901760f683d91861016e2fd805b04c22e7400484dc80b71324156805d093601bc29d80ec80b30ab412180e6809f07b41ec848f0615013600f8cb51e4a3382023c33d0522043c3c08195065900ee27a803a808310a4065403b89f23722012c6c50b9619ec46e401d81723ee4071401b80e23642000c189000100560018e388003009400080031c72009400e8041002a006c0584015804a005400e80410322166c7788f25007501060208015004a39246778dc504da38ea020c0250002000c71c801d054e009471d8015032234fc2cd8ef11aa606ca01dc1091c7500b60918587032d009600e8025005a00047928003002a1e1c00880af0cca3d046c7872f01fe01a401d81e70b0500c604883ad02e21582016c015004e00b400e8001004a3c94008866501ae03dc687402d803a00040128f250e5e01a40f38205005900960008003002a00943c38cf101a2392a012c025003a005400880310e5e0a9c01f8041002a00442cd80d70cca3bc46cf8cd5022a35fa018c015004a004407180310083052c394816e80630094008859b01ae19947788d0f09623352012c00100222e1c00e801500620a9c01d8025027a0b043978011026e0df43054025802a00041538025007704ac60784b9082a2bfa018c01d0002005400880cf03ce081406c802d8eaa0ae41608ac5097239ea00ec01d002a009e09c859d01b1007600e8f49006200447dc801c804b004405787b11e8201d453680e8803b009400e8e3e804b007400a8cbb004a167401d40258002000c0618e38803b005400e80251a8e076400a8027003a00946e6802d0b4a04e2012c027008e009200ec0270082108400e8075002a00442e985450b3e01647484047884201d2020c027002a00942cf8dc9050a00b600a8e67009a04f2012c0750136372200ec0270002000c008801d0b3e009200ec047002a02642cf801d1a3233446a88d4f0aee0c5c3d78f02803b167c00a802d003a336c680804d19fd00b66568ccd009a332a00ec3d90b3a005400880fd00da0fb407c82bf003a3662013c761002a000401381271cba038c06c8003009e00b402040278ec21674013404f817635046788c1f1cb232f420780ad11da23ac057859b09d613bc2128745037e018c0308c8106760f740af4041993e016c64e402d87b2152c2cd842b037e32046684027802a04e40cf401b840a38fa000c011003600b40138e5b00360724000822b1cd6103400a80411ce5009e00a801b039200041158545056a166c0278e3b1c92390427a857309a6009c6e2404f802a006c0e480010456151402788df1e2e21dc13982b5002207543328e5d00d60c1c10881191b2901ae1d680eb09122f0c2ae404f80360724000822b009e38ec7208573103e3712027c01500360724000822b056a00440948545009e3b8403a80491a92353c06d81a6809f0a047324037881e0eda000c001003600dc0088b870ba601d201bc1c9042a0ad400a801100d63402000c0151c76399c72d801b056a0044000887703ce00445c3872905f61e5433c8fb90345000632080b91b92000417d84f9101622940624027817e2eaa00dc189004e0054027801b0de638f40398eed052602bc3d88379006d01ce00d8e5b009e009c735840d1cb601060b18037903e372a00dc04f004e004401b801b09ea174c02088391c8901067768293016208ac27a85d3026a20e46cd859b015e083440487b105722d1c1bc84a11ba22b143c08082803713d42e9807d0036045c486401b8ba6166c40488cd1e62237477480af09ea24343328839168e122c6218e81081a04041dc80db003500de0278027006e398c71d848d00823bb4149821f1b9200447d08026808338ec24680150a8a397c2da890d1b92139c020404f802a39cc733845b1d1d01060b2804f100a1ab201bc0110562089c0e940278312009a019c4f502b9009e0138e45002a392471d88e11c79009e01380150066005401b86f319ea034472d403788b600dc7254027802a009c019c6e11d1e39bc7318cfd081e0eba013c015002201040138e730de633d472d8665081e01146c988ed02c6139c73480731b95009e2468041002a00441ff807f0172023c0138d91029a3972013c033004e0362047c0d70bba07bc0c78f4a80ff005424683ff1cce01d47a284571016052c23d822909ce372472e8073804e1652020c01501c6) (ReplayFast.packedGroup 6 0xc5c2ce80c31b9a330c07f817a80bb03ac0314049801601ca016c0170046017401880ef08e639dc0ad80711a8d005e0dd805f00d201fa007c58107d5002e0408189010204ac001800f0016005c02485ad03ea1d4c0588143005a211c06e806c8093020400b80011c2900f60008e0c802f003c04080010256168c2cf859d0f161fec14984f11c3604243e0803d090e005c242403d81523bc4000800309ce02e47088113025a036c673804919c9003e04080010006003c2d48e111c1e02a400080f70186060c69789331935004e3218dc4801f003c0cc8158801f02040078013007a168c03380a90186060c64e403d825624cc21080748027000400185b11c1a008c707400f8102000409585ad0b3e1694009800f045602c47bb821104f617dc20b8e0d00620d5406340138002384405c8013081e04c40188cb91c4600f400a40138002000c6738ceb0026326a040c12b0102119c0de80748103017c0c0812b00ef054c23340498046012400185b080cb02a40c18ce280bb008c03a8e5d1e920202024c02300ba00040038049006212e46e68f49173a02b40c0827f031a045c67e405d804616b470a4049806212e40328c0e8047039c00080070092049401880bf00ba01dc65f8f49004501de47181248093039c0008007024a01dc6a580491cc101de071815b006203bc2398d4300e3090421980a9015e041406b80d9028a1f843d8879f05820af415d81e90e1a231c1e2814907ae1524256881d0fd218a444f807100ed038e21480d50092038c21080ff01d2327a073c5a300ff386403f80071c22033c0738e1108523c940748cb680ff01fc65b817d0027246400989330d2501fe0058005817a0012036c48509061424261403180ea00fc03f803080b3091412383b2806300c40018e0f1c96065c001801902ca09fc094876106dd00c601880590186055465b4059822200c60618165010600640188059199a062c7928d5080b300040b7809e80630594018800100da01645ce814b0942058467d4031857e020c0708e6300323a3c000816f01da0424054811908ce0c343ac8183052600c467e41659b2205cc0ce819f0016001401f84bb02ca16a46cc419f82e632ac1ec80e900ea0fc4060416582ca067602f819501aa006c025809e82ef3d5408241438b4607d40bb406f8e5e126c037814305cd066e06180f7027232dc13380a4832f000c0a58cf080b3065c3b080590b3a020403a405980b216a40be4199818632fa02cc06d00b238ea036cd910006392c02f8e11057e030c08c8cbf1cba0a4c0364197832e126c15a88770b3a169432d83090d8d065e0cb80a308ce01a404d8124832f16a42338153000602bc0cb835b1c95065e09280c30172012c7928cbe832b000c6ee80831bc9064e2c9819c832333cc10d8e5e831f3c94052418b830203dc733409d83e62b6c04e411f81763bfc10d8413027a0714324811e808b011425d41878372120a067c0cf1a5d06167928d2e8307011439440db81b614ca016c0090059021e043874282fb000470840f5899217ec07a802100b605e67a480a282ef000c13541758c4e05120b8c5a31c1d05be18b812882db2f1c05d4169800206040034165800236220b1c4ab059102ce1a680b3090904ae095816302bd04ae0c0812b003200046f1416380ea017c3b0885f01c5057e3b08111822201d20aec7a900e904ae19387611ee218ec095818119be185410e8de68257057c31d83271ee200844248e1b1c2204ac3b088291f920a4c2078ce902ba1b0c0b18aa082bb1afc35d815d0be60dd413b818682c71f04084415f8c760c9c7b880211092057a095c63b064e3dc40108849081604ac0afce1b004220a4149832702be139c35f86c302c504ae0c086150255058e709848d10c22a820afc0211e52384a0aec5f90bea11a463041559e4a384407b8d2e82a7034c70841519c26386c0a7c48d025505360018e0e81a3142c0c98fc4804f009c0684079804e01e20a5c02705290526013861281ef009c07b4145804e0522055c0270155030e01380c28283009c1c5413d804e076a09cc02708d504de0138450826b009c2604133804e0b42098c027069104be013876e825b009c406412b804e0a0a094c0271689049e013879a824b009c1794123804e20e2090c02709f9047e01388408233009c1064117804e062a089c02711f1043e0138ede8213009c46f4105804e2332080c0270bd103f601386b081f7009c35740f9804e183a076c0270e4d03ae0138f0a81d3009c2a540e782220352070c0270a4102be01380ae80b3016402d40df804e1862021c04300e9036e06d8e25085e389a06dc433085638aa06cc0270c59035e013872081ab009c31540d3804e0e1a067c02709c5032e0db82d907260fa414840c9804e0ba2060c027063102fe0138834817b00fc03a40bb804e2372054c0270b35023e0548027014634bc047859d02620bca054c08f000216a4697408f8152353401380bb00de139c24d808f11be009c3288d508153023c054801f0176137c6a840bb814a34fa056c027035d02a60008d2f0b4635cc0478d51014a34fc2d987b1000234bc1bc829303ee351a052cd431a8e02940018d410b3a352c25d80e301fe1082052c0d51a5e009c0008257003d0266013851c8127009c2b3408f81aa34bc043c0010302007a03ac02700e9)) (q (ReplayFast.packedGroup 6 0x5600a80170ec2054c6df401d803a000c7a48125015200fc39780cd0059000e0018801000d005e00a8016803b00547a48017829a00e400ac5a9000f005c2d18015000e05a4011801d1f920a341548076800f007401185fb000e01240058e671cbe00947314007800e38440218014800f000c0058023003a0cf424b80150002001c018803d014a093c12a824108662b3c00a8433003a008c1468293001603dc04981450bc6397a01ec03100023c9400a8007003a008c14682930016024c0c8809d008a33e2018c023000200540038e61027203dc01e402f9e4a3332012c01d00460a341498291061a009456d82f68047005c00a8023005d007600a801700460074017ce3b002e0054011802f1c86002c720840d028e10a469f84e91e4a32ea016c00b198a003c64e401d805a00740188e11002a002c70b8e19008232da018c01d002a00c400380470093005400580c3198a02746634047826a32fa00ec015005a0ae40058047003a397c730800f01ae33cc7928376803b005402380090572002c00e8e7f001e051c01ec18f19f50076005803d008a0294792801d0db233e2023c015005a3844021c00b1c2e00e40a38184807b1c2c0574031831200c201cc00b1c2e003c6714031802e00b400a8023007900be00b80150046002c720800f19dd005600a802d8b46005a00ac00b00063944729806b1c1e1a640008de50062395c47e802f1dfe005409a8cbd00720ae434f8585094235042438f2509ce1d241c2802c807300c40018e0f00d61a6472b802f002a394c0878f55001639443748291061a00b407d84e70d8a121424d8e548063167c00b402f800209fc0018e570062379200bc067005e005c73b8e5d081a10a40a384e90072351a017c00f002f002c73a400f801e005c273802f00a6047c0418e10805f104c0974017802e1212007c00f002f122409e400f8826030400786c307b2104c00b8101042a086c0178cc31bd600045b88e14805f168c2ce8007000203c465b400f81523bc4007848509ce04b4731400f87b2010c00184850906139c2a9812d1cba167c32b84db0986003c2b7806f197d003e32e82930bfa008c0578f2308b2001c799800e802f1efc082400f800231a2005c00b0b5200bc034800b805e017470a805900160154051400b80b61984007805d00b2002c00b804700920ae40848e770fca39f40b18d94802f017402d800f002e059c05f8e771db636541268e5c80933c9402a80170016000c146833d03f208bc61b834d030d011e02c805d1e4a005c00580cb05b20e4c19e81f9008e08bc2598c370092195404b823c80b70174355805a80bb168c02dc00f002e016c0c4800680b7005c017800f0336384202cc00f0186330c2d1802f196e030c00740558122005a017c02f00aa00046f5800f002e04d402c802f00ba015615c800f002e167405f8ed100b601540078001002e167400381051e6204d40058f25198e333465f81ad0119015615c859d00be015415380b900e9015600780170002001c09a8055198d017e00780bf1da2005c2ce805b814a03dc7868e6080ab003c64e8045197d00be02d8055002e003c000802f1bd604d402cc039014a014607b8e5c805f005c146805900be003c082879f002e00042ce8007026a0a34028862700c63c946638cbf02c210a425080f9005e188a031c00f03aa005c05280f71cc20ddc219814480bf003c00b80010b3a001c09a800b1d16333479280a5010e0144219817480b7016c67b805d800237ac09c8e5c80b7005c148830d051a0a4c19e800f0002056c00585d70b3a001c02d832d06a6017409980930156041405481e903d60f5c1ea879f1eaa33cc10c805f00da018c2cf806480db15dc6ea4063824e097c03140658aee374a031c1270dd21c9407d80f90a3610c4359405f8aee373a02ec05b0b3a06ac000800f000e04e425d8cfa80b7005c1488321067a0a3415083b30c6e016c028c001001e167400382930016024c10a8536801f003c00080031bca014467881391c95016600b800b09920ab42fd849b06d20182028c00f0002000c00b8de5015e04d465e8f25014a1d844878dc6801f005c0c4800e805b000c0818e58801f05340bc8017029a16b40ac800f00a20a3c186802d08ce16a400580031cb2395c08d8e5280a301442d1814c80a3005c152814d002e03d400780170b5a002c05980491f0e00b40518825045e09141cc8277105e064c2f980a701e60432024c5a9001602cc61b85370bf218e4298841c801f005c0058049005a003c1d3839f059a041c11785a9051a02cc41d400f802e0adc00b802d0146059c02880490b5a000c1d98059001e0a3c02e80950142043413a850b0b520224220405d8b2630a409f400f802e00b4051805d0b46059c02885ad05160acc06885050b52003c03e827504fa21d42fb400f8016000c2b18441001e117c11a848280bb059c02885ad052207e42c882790ada01f4614810c80930c8416a402d8312005e0018017005a01240008e0e8093005c01680150016000c7078de500ce0804018c1090f5a00c400182c11e06038409b836f1caa01bc65e402d80061a1400bc01700be02f479b4017802e06540be802d12660004032402d8002033a00bc017001600b47218e491c76047405b84291b8a33bc07480ff197500b60858017802e00b402480d500ba) (ReplayFast.packedGroup 5 0x280070022003466f8003000e00d40008de7001602646f184f5003237d2000c003000e37a4000816b1c25001e001800f000e06ec010801d03020024009801519de340467980d503f606ac08481371e2e0ae415f8b47058e006a00ac0030376008400e801303da003c06a80af017605b47918f411dd20a4c44b8057077a009c00a814f09122b3406240138006003c00980070376008400e8181193a32fc01b8ccc802b003c003800902fd004e47180d4801f000c00b8007803e000c0dd8021003a060400381091e2e02bc3d8876d0026003c330876108ce04840118f251aa234fc00a80b51a1d008e00181bb004200740c0802301a6399a011c0030376008400e81091e2e02bc79182290912123401180750616012c14980c48047050465f401f8012001a009c007001206ec06a876108ce02140094007800602bc0038cc11e4a1d8419f4007800602bc79180a90376008400e8e69001a013c2d08006801f000c00f8e710152396c0078cc11e4a03946a2400f800606ec010801d015e3d040f68acd001e38f200fc0030376008400e8181003e3a4405480091cce392407282c11aa204dc017401f800606ec010801d0012007c7328e3b01d60c5c04f401f8376081c04f40098006002c0dd8021003a02a4004876119e6245c6a18135054e32fa00ec1bb1c22057c0698466800f001c0ae8e4a800f1f0c00e801f000e027a00fce4f000205c200ec0a9000237f43b0802b1b79005e67a80791cb5005604d86d68017005400587611092005c0138d00802f003c27a801509920c340bb80fd0d860ab43dd8253001d005600b800f00161d84000845b1be233f40c0840f0029005e007800b00061d840c4802119c6103c38a80171c1e21241568e1f1c2a00cc0d284890d16387200bc00302a100561db814f1d1d003e0018e5b0016000c7b180030ec233d405b838e8017000c0058015001e002472d8e131cda00046f4810503023cc47398157022a10bc67a8f491a89002600a800f002e38440be8de7030204140548e670ed2202401d847d08f6048c2448e630bf60ab4264813506d20c3465f8061001202e409d4017802a034c00740158006002c00a80170052372a00bc00b002a000c01080f505b6236415481f7002e08fc7444017803a123400b401d9d0e374403d8d9a802f037c6ca40158006008472d80f505b623647318e6501923642007cdbf0002119a005c0030099001e0a08e4a8007007c0018051002e001c0dd801d0016023c68c800f0ec2022a007c017000e0054001801d015e3c8c0478d19112e327c07f800f19a1001e003800b0b3a39d200fc59d000d005e00e801f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28951 : (runProg 6 (evenMask 217) (s28951,get4 s28951 0) p28951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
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
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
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
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h52 h57 h67 h73 h74 h85 h101 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s28951 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3697,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1029,Z5250,Z1029,Z1029⟩,⟨(R Z1892 u33 33),(R (R Z6404 u21 21) u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2795,Z7547,Z2795,Z2795⟩⟩,⟨⟨Z297,Z3869,Z297,Z297⟩,⟨Z1255,Z5395,Z1255,Z1255⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6660 u52 52),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u115 Z3045 115),(R (R Z7679 u21 21) u85 85),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z545,Z4885,Z545,Z545⟩,⟨(R u96 Z1450 96),Z5683,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2319,(R (R Z6981 u21 21) u85 85),Z2319,Z2319⟩,Z3261⟩,⟨⟨Z742,Z5130,Z742,Z742⟩,⟨(R u32 Z1629 32),Z5978,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2474 112),(R (R Z7308 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3467⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3735,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1133,Z5271,Z1133,Z1133⟩,⟨(R Z1976 u98 98),(R (R Z6460 u21 21) u85 85),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u115 Z2831 115),Z7581,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R Z347 u67 67),Z3886,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u74 Z1336 74),Z5501,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2189,Z6737,Z2189,Z2189⟩,⟨Z3113,Z7717,Z3113,Z3113⟩⟩,⟨⟨Z600,Z4971,Z600,Z600⟩,⟨Z1504,Z5731,Z1504,Z1504⟩,⟨(R u48 Z2361 48),Z7084,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3322⟩,⟨⟨Z775,Z5151,Z775,Z775⟩,⟨(R u96 Z1649 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z7345 u101 101),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3810,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,Z5298,Z1167,Z1167⟩,⟨(R Z2024 u101 101),(R (R Z6481 u21 21) u85 85),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2946,(R (R Z7638 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z380,Z4768,Z380,Z380⟩,⟨Z1375,Z5549,Z1375,Z1375⟩,⟨Z2238,(R (R Z6822 u21 21) u85 85),Z2238,Z2238⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7833 u52 52),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z652,Z5064,Z652,Z652⟩,⟨(R u96 Z1546 96),Z5792,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2403 48),(R (R Z7109 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3372⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5179,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1770,(R Z6148 u52 52),Z1770,Z1770⟩,⟨Z2672,Z7414,Z2672,Z2672⟩,Z3615⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3848,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1215 32),Z5338,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2061 112),(R Z6580 u52 52),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,(R (R (R Z7663 u21 21) u85 85) u101 101),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z504 74),Z4818,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1408,Z5580,Z1408,Z1408⟩,⟨(R u112 Z2280 112),(R Z6953 u52 52),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3207⟩,⟨⟨Z695,Z5087,Z695,Z695⟩,⟨(R u32 Z1579 32),Z5852,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2435 112),Z7127,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩,⟨⟨(R u115 Z971 115),Z5203,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1854,Z6288,Z1854,Z1854⟩,⟨Z2748,Z7499,Z2748,Z2748⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3704,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1036,Z5257,Z1036,Z1036⟩,⟨(R Z1897 u33 33),(R Z6428 u52 52),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2802,Z7557,Z2802,Z2802⟩⟩,⟨⟨Z308,Z3874,Z308,Z308⟩,⟨(R (R Z1280 u9 9) u57 57),Z5401,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2136,(R Z6672 u52 52),Z2136,Z2136⟩,⟨(R Z3077 u52 52),(R (R Z7683 u21 21) u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4900,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1457 96),Z5689,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2333,Z7032,Z2333,Z2333⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z747,Z5134,Z747,Z747⟩,⟨(R u32 Z1635 32),(R Z5998 u101 101),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2478 112),(R (R Z7320 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3495⟩⟩,⟨⟨⟨Z182,Z3760,Z182,Z182⟩,⟨Z1139,Z5277,Z1139,Z1139⟩,⟨Z1989,(R (R (R Z6464 u21 21) u85 85) u101 101),Z1989,Z1989⟩,⟨(R Z2862 u52 52),(R (R Z7606 u52 52) u101 101),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R Z352 u67 67),Z4729,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u74 Z1341 74),Z5524,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2205,Z6746,Z2205,Z2205⟩,⟨Z3120,(R Z7774 u101 101),Z3120,Z3120⟩⟩,⟨⟨Z621,Z5017,Z621,Z621⟩,⟨(R Z1513 u85 85),Z5744,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2375 112),Z7091,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3326⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5160,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z6084,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7375 u101 101),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3821,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1193,Z5303,Z1193,Z1193⟩,⟨Z2028,(R (R Z6486 u21 21) u85 85),Z2028,Z2028⟩,⟨Z2965,(R (R Z7642 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z391,Z4775,Z391,Z391⟩,⟨Z1383,Z5561,Z1383,Z1383⟩,⟨(R u48 Z2248 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3167⟩,⟨⟨Z660,Z5068,Z660,Z660⟩,⟨(R u96 Z1556 96),Z5816,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2407 48),(R (R Z7113 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3385⟩,⟨⟨Z923,Z5184,Z923,Z923⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6160,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2682 49),(R (R (R Z7426 u21 21) u85 85) u101 101),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3619⟩⟩,⟨⟨⟨Z276,Z3856,Z276,Z276⟩,⟨(R u32 Z1221 32),Z5359,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2070 112),Z6588,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,(R (R (R Z7667 u21 21) u52 52) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4847,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5586,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2302,Z6964,Z2302,Z2302⟩,Z3222⟩,⟨⟨(R u74 Z704 74),Z5103,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1599 96),Z5865,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2457 48),(R Z7145 u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3445⟩,⟨⟨Z990,Z5213,Z990,Z990⟩,⟨Z1869,(R (R Z6304 u21 21) u85 85),Z1869,Z1869⟩,⟨(R Z2759 u50 50),(R (R Z7505 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3712,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1040,Z5261,Z1040,Z1040⟩,⟨Z1934,Z6446,Z1934,Z1934⟩,⟨(R Z2810 u51 51),(R (R (R Z7570 u21 21) u85 85) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z315,Z3878,Z315,Z315⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5407,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R Z2159 u10 10),Z6692,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3092,(R (R Z7687 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z565,Z4912,Z565,Z565⟩,⟨Z1473,Z5703,Z1473,Z1473⟩,⟨(R Z2342 u101 101),(R Z7060 u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z764,Z5139,Z764,Z764⟩,⟨(R u32 Z1640 32),Z6014,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z7335 u21 21) u85 85) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3501⟩⟩,⟨⟨⟨Z186,Z3764,Z186,Z186⟩,⟨(R Z1143 u85 85),Z5287,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1994,(R (R Z6468 u21 21) u85 85),Z1994,Z1994⟩,⟨Z2867,(R Z7619 u52 52),Z2867,Z2867⟩⟩,⟨⟨Z357,Z4754,Z357,Z357⟩,⟨(R u74 Z1350 74),Z5530,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2219,Z6789,Z2219,Z2219⟩,⟨(R Z3130 u57 57),(R (R Z7804 u52 52) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z632,Z5053,Z632,Z632⟩,⟨(R u32 Z1521 32),Z5752,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2385 112),Z7096,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5167,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u115 Z2626 115),(R Z7385 u52 52),(R u115 Z2626 115),(R u115 Z2626 115)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3827,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1198 u85 85),Z5308,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2038 48),(R Z6502 u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,(R (R Z7655 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z404,Z4789,Z404,Z404⟩,⟨Z1390,Z5565,Z1390,Z1390⟩,⟨(R u48 Z2255 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3179⟩,⟨⟨(R Z669 u73 73),Z5072,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1560 96),Z5830,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2411 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3395⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5189,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6248 u21 21) u85 85),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u49 Z2693 49),(R (R Z7431 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3635⟩⟩,⟨⟨⟨Z283,Z3860,Z283,Z283⟩,⟨(R u96 Z1236 96),Z5374,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R (R Z6608 u52 52) u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3031,(R (R Z7671 u21 21) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z518,Z4861,Z518,Z518⟩,⟨(R u32 Z1426 32),Z5649,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2310,(R (R Z6973 u21 21) u85 85),Z2310,Z2310⟩,Z3235⟩,⟨⟨Z724,Z5108,Z724,Z724⟩,⟨(R u96 Z1603 96),Z5872,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2462 48),(R Z7151 u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3452⟩,⟨⟨(R Z1014 u52 52),Z5227,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1875,Z6340,Z1875,Z1875⟩,⟨Z2780,(R (R Z7509 u21 21) u85 85),Z2780,Z2780⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨Z160,Z3719,Z160,Z160⟩,⟨Z1112,Z5265,Z1112,Z1112⟩,⟨Z1970,(R (R Z6452 u21 21) u85 85),Z1970,Z1970⟩,⟨Z2821,(R (R Z7574 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R Z322 u3 3),Z3882,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1316,Z5422,Z1316,Z1316⟩,⟨(R u74 Z2169 74),Z6712,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3105,(R (R Z7706 u52 52) u101 101),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z593 74),Z4932,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1490 u21 21),Z5712,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2350 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3318⟩,⟨⟨Z771,Z5144,Z771,Z771⟩,⟨(R u96 Z1645 96),Z6026,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R (R Z7339 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3509⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3771,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1154,Z5292,Z1154,Z1154⟩,⟨Z2002,(R (R Z6474 u21 21) u85 85),Z2002,Z2002⟩,⟨Z2882,(R (R Z7634 u21 21) u85 85),Z2882,Z2882⟩⟩,⟨⟨Z372,Z4762,Z372,Z372⟩,⟨Z1360,Z5540,Z1360,Z1360⟩,⟨Z2231,Z6807,Z2231,Z2231⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7813 u101 101),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z640 u9 9),Z5059,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1532 32),Z5777,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2389 112),Z7102,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5173,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z6136,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u115 Z2662 115),Z7394,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3575⟩⟩,⟨⟨⟨Z261,Z3831,Z261,Z261⟩,⟨(R u32 Z1206 32),Z5330,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2047 48),Z6528,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7659 u21 21) u85 85),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4799,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1400,Z5573,Z1400,Z1400⟩,⟨(R u112 Z2269 112),Z6933,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3184⟩,⟨⟨Z680,Z5081,Z680,Z680⟩,⟨(R u32 Z1575 32),Z5839,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R Z7122 u52 52),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3427⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5198,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u34 Z1822 34),(R Z6272 u52 52),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2736,Z7483,Z2736,Z2736⟩,Z3642⟩⟩,⟨⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u96 Z1244 96),Z5389,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6622 u101 101),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3035,(R (R (R Z7675 u21 21) u52 52) u85 85),Z3035,Z3035⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4868,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5671,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,(R (R Z6977 u21 21) u85 85),Z2314,Z2314⟩,Z3251⟩,⟨⟨Z738,Z5116,Z738,Z738⟩,⟨(R u96 Z1607 96),Z5934,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2469 48),Z7167,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3460⟩,⟨⟨Z1021,Z5236,Z1021,Z1021⟩,⟨Z1885,(R Z6380 u52 52),Z1885,Z1885⟩,⟨(R (R Z2785 u114 114) u117 117),Z7518,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,Z5251,Z1030,Z1030⟩,⟨(R Z1893 u33 33),Z6414,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2796,Z7548,Z2796,Z2796⟩⟩,⟨⟨Z298,Z3870,Z298,Z298⟩,⟨(R Z1275 u9 9),Z5396,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6664 u52 52),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z3048 u121 121),(R (R Z7680 u21 21) u85 85),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z548,Z4887,Z548,Z548⟩,⟨(R u96 Z1451 96),Z5685,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2327,Z7007,Z2327,Z2327⟩,Z3262⟩,⟨⟨Z743,Z5131,Z743,Z743⟩,⟨(R u32 Z1630 32),(R (R Z5981 u21 21) u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2475 112),Z7316,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3756,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1134,Z5272,Z1134,Z1134⟩,⟨Z1977,(R (R (R Z6461 u21 21) u85 85) u101 101),Z1977,Z1977⟩,⟨Z2833,Z7584,Z2833,Z2833⟩⟩,⟨⟨(R Z348 u67 67),Z4509,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1337,Z5505,Z1337,Z1337⟩,⟨Z2197,(R Z6740 u101 101),Z2197,Z2197⟩,⟨Z3114,Z7723,Z3114,Z3114⟩⟩,⟨⟨(R u74 Z606 74),Z5001,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1505,Z5733,Z1505,Z1505⟩,⟨(R u48 Z2362 48),(R Z7087 u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3323⟩,⟨⟨Z777,Z5152,Z777,Z777⟩,⟨(R u96 Z1650 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z7362 u101 101),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3813,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1172 u21 21),Z5299,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z2025 u101 101),(R (R Z6483 u21 21) u85 85),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2958,(R (R Z7639 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z383,Z4769,Z383,Z383⟩,⟨Z1376,Z5551,Z1376,Z1376⟩,⟨Z2240,(R (R (R Z6823 u21 21) u52 52) u85 85),Z2240,Z2240⟩,⟨Z3158,(R Z7837 u52 52),Z3158,Z3158⟩⟩,⟨⟨Z653,Z5065,Z653,Z653⟩,⟨(R u96 Z1547 96),Z5801,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7110 u21 21) u85 85) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3375⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5181,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6152,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2673,Z7419,Z2673,Z2673⟩,Z3616⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3852,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1216 32),Z5339,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2064 112),Z6582,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,(R (R (R Z7664 u21 21) u85 85) u101 101),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z505 74),Z4821,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1409,Z5582,Z1409,Z1409⟩,⟨(R u112 Z2285 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3208⟩,⟨⟨(R Z697 u10 10),Z5091,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1580 32),Z5858,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2436 112),(R Z7137 u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩,⟨⟨(R u115 Z980 115),Z5204,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1863,(R (R Z6301 u21 21) u85 85),Z1863,Z1863⟩,⟨Z2749,(R (R Z7501 u21 21) u85 85),Z2749,Z2749⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3706,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1037,Z5258,Z1037,Z1037⟩,⟨Z1924,Z6432,Z1924,Z1924⟩,⟨Z2803,Z7562,Z2803,Z2803⟩⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,⟨Z1281,Z5402,Z1281,Z1281⟩,⟨(R u34 Z2141 34),Z6680,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z3078 u52 52),(R (R Z7684 u21 21) u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4903,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z5691,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2334,Z7033,Z2334,Z2334⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z748,Z5136,Z748,Z748⟩,⟨(R u32 Z1636 32),(R Z6006 u52 52),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2479 112),Z7328,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3496⟩⟩,⟨⟨⟨Z183,Z3761,Z183,Z183⟩,⟨Z1140,Z5280,Z1140,Z1140⟩,⟨Z1990,(R (R Z6465 u21 21) u85 85),Z1990,Z1990⟩,⟨Z2864,(R Z7608 u101 101),Z2864,Z2864⟩⟩,⟨⟨Z353,Z4742,Z353,Z353⟩,⟨Z1342,Z5525,Z1342,Z1342⟩,⟨Z2209,(R (R Z6767 u21 21) u85 85),Z2209,Z2209⟩,⟨Z3121,(R Z7782 u52 52),Z3121,Z3121⟩⟩,⟨⟨Z622,Z5019,Z622,Z622⟩,⟨(R Z1514 u85 85),Z5745,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2376 112),Z7092,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3327⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5164,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z6092,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R Z7376 u101 101),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3823,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1195 u85 85),Z5304,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2029 u101 101),(R (R Z6488 u21 21) u85 85),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7652 u21 21) u85 85) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z392,Z4777,Z392,Z392⟩,⟨Z1385,Z5562,Z1385,Z1385⟩,⟨(R u48 Z2249 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3168⟩,⟨⟨(R Z665 u73 73),Z5069,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1557 96),Z5819,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2408 48),(R (R Z7114 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3392⟩,⟨⟨Z926,Z5185,Z926,Z926⟩,⟨Z1796,Z6168,Z1796,Z1796⟩,⟨(R u49 Z2686 49),(R (R Z7427 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3620⟩⟩,⟨⟨⟨Z277,Z3857,Z277,Z277⟩,⟨(R u96 Z1229 96),Z5361,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2071 112),Z6598,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7668 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4848,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5597,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2303,Z6967,Z2303,Z2303⟩,Z3228⟩,⟨⟨Z706,Z5104,Z706,Z706⟩,⟨(R u96 Z1600 96),Z5868,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2458 48),(R (R Z7146 u52 52) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3446⟩,⟨⟨Z991,Z5217,Z991,Z991⟩,⟨(R Z1870 u98 98),(R Z6318 u101 101),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2774,(R (R (R Z7506 u21 21) u52 52) u85 85),Z2774,Z2774⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨Z1041,Z5262,Z1041,Z1041⟩,⟨(R u34 Z1943 34),Z6448,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R Z2813 u51 51),(R (R Z7571 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z316,Z3879,Z316,Z316⟩,⟨Z1307,Z5413,Z1307,Z1307⟩,⟨Z2165,Z6704,Z2165,Z2165⟩,⟨Z3101,(R Z7697 u101 101),Z3101,Z3101⟩⟩,⟨⟨(R Z588 u10 10),Z4916,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1476,Z5704,Z1476,Z1476⟩,⟨(R Z2343 u101 101),Z7063,(R Z2343 u101 101),(R Z2343 u101 101)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z765,Z5140,Z765,Z765⟩,⟨(R u32 Z1642 32),Z6018,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R (R Z7336 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3503⟩⟩,⟨⟨⟨Z187,Z3765,Z187,Z187⟩,⟨(R Z1145 u85 85),Z5288,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1996,(R (R (R Z6469 u21 21) u52 52) u85 85),Z1996,Z1996⟩,⟨Z2870,Z7623,Z2870,Z2870⟩⟩,⟨⟨Z359,Z4757,Z359,Z359⟩,⟨(R u74 Z1352 74),Z5531,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2228,(R (R Z6794 u21 21) u85 85),Z2228,Z2228⟩,⟨(R Z3131 u57 57),(R (R Z7806 u52 52) u101 101),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z633,Z5056,Z633,Z633⟩,⟨(R u32 Z1522 32),Z5760,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),Z7098,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3335⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5168,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u115 Z2659 115),(R Z7386 u52 52),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3828,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1199,Z5309,Z1199,Z1199⟩,⟨(R u48 Z2039 48),(R Z6510 u52 52),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2988,(R (R Z7656 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z405,Z4790,Z405,Z405⟩,⟨Z1394,Z5568,Z1394,Z1394⟩,⟨(R u48 Z2259 48),Z6899,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3180⟩,⟨⟨(R Z670 u73 73),Z5076,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1572,Z5831,Z1572,Z1572⟩,⟨(R u112 Z2428 112),Z7119,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3397⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5192,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1818,Z6252,Z1818,Z1818⟩,⟨(R u49 Z2698 49),(R (R Z7432 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3637⟩⟩,⟨⟨⟨Z284,Z3861,Z284,Z284⟩,⟨(R u96 Z1238 96),Z5376,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,(R Z6610 u101 101),Z2083,Z2083⟩,⟨Z3032,(R (R Z7672 u21 21) u85 85),Z3032,Z3032⟩⟩,⟨⟨Z519,Z4863,Z519,Z519⟩,⟨(R u32 Z1430 32),Z5652,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2311,(R (R (R Z6974 u21 21) u85 85) u101 101),Z2311,Z2311⟩,Z3236⟩,⟨⟨Z735,Z5109,Z735,Z735⟩,⟨(R u96 Z1604 96),Z5879,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2465 48),(R Z7159 u52 52),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3454⟩,⟨⟨(R Z1015 u52 52),Z5230,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1879,(R (R Z6353 u21 21) u85 85),Z1879,Z1879⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7510 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨Z161,Z3722,Z161,Z161⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨(R (R Z1971 u98 98) u101 101),(R (R Z6457 u21 21) u85 85),(R (R Z1971 u98 98) u101 101),(R (R Z1971 u98 98) u101 101)⟩,⟨Z2822,(R (R Z7575 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R Z323 u3 3),Z3883,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1325,Z5453,Z1325,Z1325⟩,⟨(R u74 Z2172 74),Z6718,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3107,(R Z7708 u101 101),Z3107,Z3107⟩⟩,⟨⟨(R u74 Z594 74),Z4948,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1498,Z5720,Z1498,Z1498⟩,⟨(R u48 Z2351 48),Z7073,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3319⟩,⟨⟨Z772,Z5145,Z772,Z772⟩,⟨(R u96 Z1646 96),Z6030,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7340 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3510⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3773,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1155,Z5293,Z1155,Z1155⟩,⟨Z2010,(R (R Z6476 u21 21) u85 85),Z2010,Z2010⟩,⟨Z2890,(R (R (R Z7635 u21 21) u85 85) u101 101),Z2890,Z2890⟩⟩,⟨⟨Z377,Z4763,Z377,Z377⟩,⟨Z1362,Z5541,Z1362,Z1362⟩,⟨Z2235,(R (R Z6818 u21 21) u85 85),Z2235,Z2235⟩,⟨(R (R Z3153 u117 117) u121 121),Z7823,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z643 u9 9),Z5061,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1533 32),Z5784,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2390 112),Z7103,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3351⟩,⟨⟨Z883,Z5174,Z883,Z883⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R Z6138 u101 101),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u115 Z2663 115),(R (R Z7399 u21 21) u85 85),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3589⟩⟩,⟨⟨⟨Z262,Z3832,Z262,Z262⟩,⟨(R u32 Z1209 32),Z5332,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R Z6570 u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R (R Z7660 u21 21) u85 85) u101 101),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4805,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1401,Z5574,Z1401,Z1401⟩,⟨(R u112 Z2274 112),(R (R Z6934 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3189⟩,⟨⟨(R Z692 u10 10),Z5082,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1576 32),Z5841,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),Z7123,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3428⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5200,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1825,Z6274,Z1825,Z1825⟩,⟨Z2742,Z7484,Z2742,Z2742⟩,Z3644⟩⟩,⟨⟨⟨Z293,Z3866,Z293,Z293⟩,⟨(R u96 Z1245 96),Z5390,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6632 u52 52),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u115 Z3042 115),(R (R (R Z7676 u21 21) u52 52) u85 85),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4875,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5679,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2315,(R (R Z6978 u21 21) u85 85),Z2315,Z2315⟩,Z3252⟩,⟨⟨Z739,Z5122,Z739,Z739⟩,⟨(R u96 Z1608 96),Z5943,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2471 48),Z7168,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3462⟩,⟨⟨Z1025,Z5242,Z1025,Z1025⟩,⟨Z1886,Z6384,Z1886,Z1886⟩,⟨(R Z2786 u114 114),Z7520,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3701,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1031,Z5253,Z1031,Z1031⟩,⟨(R Z1894 u33 33),(R Z6418 u101 101),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2797,Z7550,Z2797,Z2797⟩⟩,⟨⟨Z299,Z3871,Z299,Z299⟩,⟨(R (R Z1278 u9 9) u57 57),Z5397,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6668 u52 52),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3052,(R (R Z7681 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z557,Z4892,Z557,Z557⟩,⟨(R u96 Z1452 96),Z5686,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2328,(R (R Z7010 u52 52) u101 101),Z2328,Z2328⟩,Z3264⟩,⟨⟨Z744,Z5132,Z744,Z744⟩,⟨(R u32 Z1632 32),(R (R Z5982 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2476 112),Z7317,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3489⟩⟩,⟨⟨⟨Z178,Z3758,Z178,Z178⟩,⟨Z1137,Z5273,Z1137,Z1137⟩,⟨Z1981,(R (R (R Z6462 u21 21) u85 85) u101 101),Z1981,Z1981⟩,⟨(R Z2837 u117 117),(R Z7597 u101 101),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z349 u67 67),Z4705,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u74 Z1339 74),Z5508,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2203,(R Z6742 u52 52),Z2203,Z2203⟩,⟨Z3115,Z7727,Z3115,Z3115⟩⟩,⟨⟨Z616,Z5007,Z616,Z616⟩,⟨Z1508,Z5738,Z1508,Z1508⟩,⟨(R u48 Z2363 48),Z7088,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3324⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5153,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z6058,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z7371 u52 52) u101 101),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3817,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1180,Z5301,Z1180,Z1180⟩,⟨(R Z2026 u101 101),(R (R Z6484 u21 21) u85 85),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2959,(R (R Z7640 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z385,Z4773,Z385,Z385⟩,⟨Z1380,Z5558,Z1380,Z1380⟩,⟨(R u48 Z2243 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3163,(R Z7839 u52 52),Z3163,Z3163⟩⟩,⟨⟨Z654,Z5066,Z654,Z654⟩,⟨(R u96 Z1548 96),Z5813,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2405 48),(R (R Z7111 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3380⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5182,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6154,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2674,(R (R Z7423 u21 21) u85 85),Z2674,Z2674⟩,Z3617⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3854,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1218 32),Z5353,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),Z6584,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,(R (R (R Z7665 u21 21) u85 85) u101 101),Z3006,Z3006⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4822,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1411,Z5583,Z1411,Z1411⟩,⟨(R u112 Z2287 112),Z6960,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3210⟩,⟨⟨(R u74 Z702 74),Z5097,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1581 32),Z5859,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2437 112),Z7141,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5206,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1865 u98 98),(R (R Z6302 u21 21) u85 85),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2750,(R (R Z7503 u21 21) u85 85),Z2750,Z2750⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3708,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1038,Z5259,Z1038,Z1038⟩,⟨(R u34 Z1930 34),Z6440,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2807,(R (R Z7567 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z310,Z3876,Z310,Z310⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5404,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u34 Z2144 34),Z6684,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3080,(R (R Z7685 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨(R Z563 u67 67),Z4904,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1466,Z5692,Z1466,Z1466⟩,⟨Z2337,Z7055,Z2337,Z2337⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z749,Z5137,Z749,Z749⟩,⟨(R u32 Z1638 32),(R Z6008 u52 52),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2480 112),(R (R Z7332 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3498⟩⟩,⟨⟨⟨Z184,Z3762,Z184,Z184⟩,⟨Z1141,Z5284,Z1141,Z1141⟩,⟨Z1992,(R (R Z6466 u21 21) u85 85),Z1992,Z1992⟩,⟨(R Z2865 u52 52),(R Z7611 u101 101),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z354,Z4744,Z354,Z354⟩,⟨(R u74 Z1343 74),Z5526,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2212,(R (R Z6781 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3125,(R Z7784 u52 52),Z3125,Z3125⟩⟩,⟨⟨Z627,Z5028,Z627,Z627⟩,⟨(R Z1516 u85 85),Z5746,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2377 112),Z7093,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3328⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5165,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z6118,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7379,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3825,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u85 85),Z5305,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2030,(R (R Z6490 u21 21) u85 85),Z2030,Z2030⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7653 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z398,Z4779,Z398,Z398⟩,⟨Z1388,Z5563,Z1388,Z1388⟩,⟨(R u48 Z2253 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3175⟩,⟨⟨(R Z666 u73 73),Z5070,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1558 96),Z5824,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2409 48),(R (R Z7115 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3393⟩,⟨⟨(R Z930 u81 81),Z5186,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u115 Z1797 115),Z6240,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u49 Z2687 49),(R (R (R Z7428 u21 21) u52 52) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3632⟩⟩,⟨⟨⟨Z281,Z3858,Z281,Z281⟩,⟨(R u96 Z1232 96),Z5362,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2073 112),Z6600,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7669 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4854,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5603,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2305,Z6969,Z2305,Z2305⟩,Z3233⟩,⟨⟨(R u74 Z714 74),Z5106,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1601 96),Z5870,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2460 48),(R Z7148 u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3449⟩,⟨⟨Z992,Z5224,Z992,Z992⟩,⟨Z1873,(R Z6320 u101 101),Z1873,Z1873⟩,⟨Z2775,(R (R Z7507 u21 21) u85 85),Z2775,Z2775⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨Z158,Z3715,Z158,Z158⟩,⟨Z1095,Z5263,Z1095,Z1095⟩,⟨Z1948,(R (R Z6449 u21 21) u85 85),Z1948,Z1948⟩,⟨(R u115 Z2818 115),(R (R (R Z7572 u21 21) u52 52) u85 85),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z320,Z3880,Z320,Z320⟩,⟨Z1309,Z5414,Z1309,Z1309⟩,⟨(R u74 Z2166 74),Z6708,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3103,Z7701,Z3103,Z3103⟩⟩,⟨⟨Z590,Z4917,Z590,Z590⟩,⟨Z1482,Z5706,Z1482,Z1482⟩,⟨(R Z2345 u101 101),Z7064,(R Z2345 u101 101),(R Z2345 u101 101)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z767,Z5142,Z767,Z767⟩,⟨(R u96 Z1643 96),Z6020,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z7337 u21 21) u52 52) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3505⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3767,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1147,Z5290,Z1147,Z1147⟩,⟨Z1997,(R (R (R Z6470 u21 21) u52 52) u85 85),Z1997,Z1997⟩,⟨Z2878,Z7627,Z2878,Z2878⟩⟩,⟨⟨Z360,Z4760,Z360,Z360⟩,⟨(R u74 Z1353 74),Z5534,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2229,(R Z6800 u52 52),Z2229,Z2229⟩,⟨Z3141,(R (R Z7807 u52 52) u101 101),Z3141,Z3141⟩⟩,⟨⟨Z634,Z5057,Z634,Z634⟩,⟨(R u32 Z1523 32),Z5766,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),(R Z7099 u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5170,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u34 Z1723 34),(R (R Z6124 u21 21) u85 85),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u115 Z2660 115),Z7388,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3566⟩⟩,⟨⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R Z1200 u85 85),Z5312,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2044 48),(R Z6512 u52 52),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2991,(R (R Z7657 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z496 74),Z4791,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1397,Z5570,Z1397,Z1397⟩,⟨(R u48 Z2260 48),(R (R Z6920 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3181⟩,⟨⟨Z671,Z5077,Z671,Z671⟩,⟨(R u32 Z1573 32),Z5833,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2429 112),(R Z7120 u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3399⟩,⟨⟨Z936,Z5194,Z936,Z936⟩,⟨(R u34 Z1819 34),(R Z6262 u101 101),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R Z2705 u21 21),(R (R Z7433 u21 21) u85 85),(R Z2705 u21 21),(R Z2705 u21 21)⟩,Z3639⟩⟩,⟨⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R u96 Z1241 96),Z5378,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,(R Z6616 u101 101),Z2084,Z2084⟩,⟨(R u115 Z3033 115),(R (R (R Z7673 u21 21) u52 52) u85 85),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z522,Z4864,Z522,Z522⟩,⟨(R u32 Z1431 32),Z5658,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2312,(R (R Z6975 u21 21) u85 85),Z2312,Z2312⟩,Z3249⟩,⟨⟨Z736,Z5110,Z736,Z736⟩,⟨(R u96 Z1605 96),Z5883,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2466 48),(R Z7161 u52 52),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3455⟩,⟨⟨Z1018,Z5231,Z1018,Z1018⟩,⟨Z1880,(R (R Z6354 u21 21) u85 85),Z1880,Z1880⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7511 u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3724,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1119 u21 21),Z5267,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1972 u98 98) u101 101),(R (R Z6458 u21 21) u85 85),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨Z2823,(R (R Z7576 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R Z326 u3 3),Z3884,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1333 u10 10),Z5459,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2178 74),(R (R Z6719 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3108,(R Z7711 u101 101),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z595 74),Z4950,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1499,Z5727,Z1499,Z1499⟩,⟨(R u48 Z2352 48),Z7082,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3320⟩,⟨⟨Z773,Z5146,Z773,Z773⟩,⟨(R u96 Z1647 96),Z6040,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R (R Z7341 u21 21) u85 85),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3512⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3774,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1165,Z5294,Z1165,Z1165⟩,⟨Z2021,(R (R Z6478 u21 21) u85 85),Z2021,Z2021⟩,⟨Z2891,(R (R Z7636 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z378,Z4764,Z378,Z378⟩,⟨Z1371,Z5543,Z1371,Z1371⟩,⟨Z2236,(R (R Z6820 u21 21) u85 85),Z2236,Z2236⟩,⟨(R Z3155 u117 117),Z7827,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z644 u9 9),Z5062,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1534 32),Z5785,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2401,Z7104,Z2401,Z2401⟩,Z3352⟩,⟨⟨Z894,Z5177,Z894,Z894⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R Z6140 u101 101),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u115 Z2664 115),Z7402,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3613⟩⟩,⟨⟨⟨Z263,Z3842,Z263,Z263⟩,⟨(R u32 Z1210 32),Z5333,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2050 48),(R Z6572 u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R (R (R Z7661 u21 21) u52 52) u85 85) u101 101),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4816,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1402,Z5575,Z1402,Z1402⟩,⟨(R u112 Z2275 112),Z6937,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3201⟩,⟨⟨(R Z693 u10 10),Z5083,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1577 32),Z5848,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2433 112),Z7124,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3430⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5201,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u34 Z1833 34),Z6282,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2743,(R (R Z7489 u21 21) u85 85),Z2743,Z2743⟩,Z3645⟩⟩,⟨⟨⟨Z294,Z3867,Z294,Z294⟩,⟨(R u96 Z1247 96),Z5391,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6650,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u115 Z3043 115),(R (R (R Z7677 u21 21) u52 52) u85 85),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4878,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5680,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2316,(R (R Z6979 u21 21) u85 85),Z2316,Z2316⟩,Z3253⟩,⟨⟨Z740,Z5127,Z740,Z740⟩,⟨(R u32 Z1627 32),Z5951,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2472 112),Z7170,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3463⟩,⟨⟨Z1027,Z5247,Z1027,Z1027⟩,⟨Z1887,(R (R Z6401 u21 21) u85 85),Z1887,Z1887⟩,⟨Z2787,(R Z7531 u101 101),Z2787,Z2787⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3703,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,Z5256,Z1034,Z1034⟩,⟨(R Z1896 u33 33),Z6422,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2801,(R Z7553 u52 52),Z2801,Z2801⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R (R Z1279 u9 9) u57 57),Z5399,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6670 u52 52),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3075,(R (R Z7682 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4899,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1456 96),Z5687,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2331,(R Z7015 u101 101),Z2331,Z2331⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z746,Z5133,Z746,Z746⟩,⟨(R u32 Z1633 32),(R (R Z5984 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2477 112),Z7318,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3493⟩⟩,⟨⟨⟨Z180,Z3759,Z180,Z180⟩,⟨Z1138,Z5275,Z1138,Z1138⟩,⟨Z1984,(R (R (R Z6463 u21 21) u85 85) u101 101),Z1984,Z1984⟩,⟨Z2840,Z7601,Z2840,Z2840⟩⟩,⟨⟨(R Z351 u67 67),Z4717,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1340,Z5513,Z1340,Z1340⟩,⟨Z2204,Z6744,Z2204,Z2204⟩,⟨Z3119,Z7729,Z3119,Z3119⟩⟩,⟨⟨Z618,Z5014,Z618,Z618⟩,⟨Z1511,Z5743,Z1511,Z1511⟩,⟨(R u48 Z2364 48),Z7090,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3325⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5156,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),(R Z6080 u52 52),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z7373 u101 101),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3820,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1191,Z5302,Z1191,Z1191⟩,⟨(R Z2027 u101 101),(R (R Z6485 u21 21) u85 85),(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2962,(R (R Z7641 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z386,Z4774,Z386,Z386⟩,⟨Z1381,Z5560,Z1381,Z1381⟩,⟨(R u48 Z2247 48),(R (R Z6825 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3166,Z7844,Z3166,Z3166⟩⟩,⟨⟨Z658,Z5067,Z658,Z658⟩,⟨(R u96 Z1549 96),Z5815,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7112 u21 21) u52 52) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3384⟩,⟨⟨Z920,Z5183,Z920,Z920⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6156,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2680 u114 114),(R (R Z7425 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3618⟩⟩,⟨⟨⟨Z275,Z3855,Z275,Z275⟩,⟨(R u32 Z1219 32),Z5356,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2067 112),Z6586,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,(R (R (R Z7666 u21 21) u85 85) u101 101),Z3009,Z3009⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4824,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1418 32),Z5585,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2295,Z6962,Z2295,Z2295⟩,Z3211⟩,⟨⟨(R u74 Z703 74),Z5100,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1582 32),Z5862,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2456 48),Z7143,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3439⟩,⟨⟨Z989,Z5211,Z989,Z989⟩,⟨(R Z1866 u98 98),(R (R Z6303 u21 21) u85 85),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2754,(R (R (R Z7504 u21 21) u85 85) u101 101),Z2754,Z2754⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z5260,Z1039,Z1039⟩,⟨(R u34 Z1931 34),Z6444,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R Z2808 u51 51),(R (R Z7569 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z314,Z3877,Z314,Z314⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5406,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u34 Z2150 34),Z6686,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3081,(R (R Z7686 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4910,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1472,Z5697,Z1472,Z1472⟩,⟨Z2340,(R (R Z7056 u21 21) u85 85),Z2340,Z2340⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z761,Z5138,Z761,Z761⟩,⟨(R u32 Z1639 32),Z6012,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2481 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3500⟩⟩,⟨⟨⟨Z185,Z3763,Z185,Z185⟩,⟨(R Z1142 u85 85),Z5286,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1993,(R (R Z6467 u21 21) u85 85),Z1993,Z1993⟩,⟨(R Z2866 u52 52),Z7614,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z356,Z4751,Z356,Z356⟩,⟨(R u74 Z1347 74),Z5529,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2214,Z6784,Z2214,Z2214⟩,⟨(R Z3127 u57 57),Z7792,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z628,Z5052,Z628,Z628⟩,⟨(R u32 Z1520 32),Z5749,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2378 112),(R (R Z7095 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5166,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z6120,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z7384 u52 52),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3826,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1197 u85 85),Z5306,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2035 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,(R (R (R Z7654 u21 21) u52 52) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z403,Z4782,Z403,Z403⟩,⟨Z1389,Z5564,Z1389,Z1389⟩,⟨(R u48 Z2254 48),(R Z6848 u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3176⟩,⟨⟨(R Z667 u73 73),Z5071,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1559 96),Z5827,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2410 48),(R (R Z7116 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3394⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5188,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u115 Z1799 115),(R (R Z6246 u21 21) u85 85),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u49 Z2692 49),(R (R Z7430 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3633⟩⟩,⟨⟨⟨Z282,Z3859,Z282,Z282⟩,⟨(R u96 Z1235 96),Z5368,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2074 112),(R (R Z6606 u52 52) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u115 Z3030 115),(R (R Z7670 u21 21) u85 85),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z512,Z4860,Z512,Z512⟩,⟨(R u32 Z1425 32),Z5624,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2309,(R (R Z6971 u21 21) u85 85),Z2309,Z2309⟩,Z3234⟩,⟨⟨Z721,Z5107,Z721,Z721⟩,⟨(R u96 Z1602 96),Z5871,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2461 48),(R Z7150 u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3451⟩,⟨⟨Z1010,Z5225,Z1010,Z1010⟩,⟨Z1874,(R Z6328 u52 52),Z1874,Z1874⟩,⟨Z2776,(R (R Z7508 u21 21) u85 85),Z2776,Z2776⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨Z159,Z3716,Z159,Z159⟩,⟨Z1107,Z5264,Z1107,Z1107⟩,⟨Z1966,(R (R Z6450 u21 21) u85 85),Z1966,Z1966⟩,⟨(R u115 Z2819 115),(R (R Z7573 u21 21) u85 85),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R Z321 u3 3),Z3881,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1312,Z5417,Z1312,Z1312⟩,⟨Z2168,Z6710,Z2168,Z2168⟩,⟨Z3104,(R Z7705 u101 101),Z3104,Z3104⟩⟩,⟨⟨(R Z591 u10 10),Z4926,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1485,Z5707,Z1485,Z1485⟩,⟨(R u48 Z2349 48),Z7069,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3317⟩,⟨⟨Z768,Z5143,Z768,Z768⟩,⟨(R u96 Z1644 96),Z6022,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R (R Z7338 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3506⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3769,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1148,Z5291,Z1148,Z1148⟩,⟨Z1998,(R (R (R Z6472 u21 21) u52 52) u85 85),Z1998,Z1998⟩,⟨Z2879,Z7628,Z2879,Z2879⟩⟩,⟨⟨Z365,Z4761,Z365,Z365⟩,⟨Z1355,Z5537,Z1355,Z1355⟩,⟨Z2230,(R (R Z6806 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3147,(R Z7812 u101 101),Z3147,Z3147⟩⟩,⟨⟨Z638,Z5058,Z638,Z638⟩,⟨(R u32 Z1531 32),Z5772,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2388 112),Z7100,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5172,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6134,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u115 Z2661 115),Z7392,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3572⟩⟩,⟨⟨⟨Z257,Z3830,Z257,Z257⟩,⟨Z1201,Z5328,Z1201,Z1201⟩,⟨(R u48 Z2045 48),Z6516,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7658 u21 21) u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4795,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1398,Z5571,Z1398,Z1398⟩,⟨(R u48 Z2261 48),Z6931,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3182⟩,⟨⟨Z679,Z5080,Z679,Z679⟩,⟨(R u32 Z1574 32),Z5837,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2430 112),Z7121,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3424⟩,⟨⟨Z941,Z5197,Z941,Z941⟩,⟨(R u34 Z1820 34),(R Z6270 u52 52),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2734,Z7459,Z2734,Z2734⟩,Z3641⟩⟩,⟨⟨⟨Z288,Z3863,Z288,Z288⟩,⟨(R u96 Z1242 96),Z5380,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6620 u101 101),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u115 Z3034 115),(R (R (R Z7674 u21 21) u52 52) u85 85),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z531,Z4866,Z531,Z531⟩,⟨(R u32 Z1432 32),Z5670,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2313,(R (R (R Z6976 u21 21) u52 52) u85 85),Z2313,Z2313⟩,Z3250⟩,⟨⟨Z737,Z5113,Z737,Z737⟩,⟨(R u96 Z1606 96),(R Z5930 u52 52),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2468 48),Z7163,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3456⟩,⟨⟨Z1019,Z5233,Z1019,Z1019⟩,⟨Z1881,(R (R Z6355 u21 21) u85 85),Z1881,Z1881⟩,⟨(R (R Z2783 u114 114) u117 117),Z7515,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3733,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1121,Z5269,Z1121,Z1121⟩,⟨(R Z1974 u101 101),(R (R Z6459 u21 21) u85 85),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R u115 Z2830 115),(R (R Z7577 u21 21) u85 85),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z328,Z3885,Z328,Z328⟩,⟨Z1335,Z5480,Z1335,Z1335⟩,⟨(R Z2183 u98 98),(R (R Z6736 u21 21) u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3109,Z7714,Z3109,Z3109⟩⟩,⟨⟨Z599,Z4957,Z599,Z599⟩,⟨Z1502,Z5730,Z1502,Z1502⟩,⟨(R u48 Z2360 48),(R (R Z7083 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3321⟩,⟨⟨Z774,Z5147,Z774,Z774⟩,⟨(R u96 Z1648 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z7342 u21 21) u85 85),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3514⟩⟩,⟨⟨⟨Z194,Z3806,Z194,Z194⟩,⟨Z1166,Z5296,Z1166,Z1166⟩,⟨Z2022,(R (R Z6480 u21 21) u85 85),Z2022,Z2022⟩,⟨Z2892,(R (R (R Z7637 u21 21) u52 52) u85 85),Z2892,Z2892⟩⟩,⟨⟨Z379,Z4766,Z379,Z379⟩,⟨Z1374,Z5547,Z1374,Z1374⟩,⟨Z2237,(R (R (R Z6821 u21 21) u85 85) u101 101),Z2237,Z2237⟩,⟨(R (R Z3156 u117 117) u121 121),Z7828,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z646,Z5063,Z646,Z646⟩,⟨(R u32 Z1535 32),Z5788,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2402 48),(R (R Z7107 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3357⟩,⟨⟨(R Z905 u50 50),Z5178,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1765,(R Z6146 u52 52),Z1765,Z1765⟩,⟨Z2671,(R (R Z7411 u21 21) u85 85),Z2671,Z2671⟩,Z3614⟩⟩,⟨⟨⟨Z267,Z3847,Z267,Z267⟩,⟨(R u32 Z1212 32),Z5334,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2058 112),(R Z6578 u52 52),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2998 u114 114),(R (R (R Z7662 u21 21) u85 85) u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z503 74),Z4817,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1407,Z5576,Z1407,Z1407⟩,⟨(R u112 Z2279 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3206⟩,⟨⟨(R Z694 u10 10),Z5086,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1578 32),Z5849,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2434 112),Z7125,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩,⟨⟨Z967,Z5202,Z967,Z967⟩,⟨(R Z1843 u52 52),Z6284,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2744,Z7497,Z2744,Z2744⟩,Z3647⟩⟩,⟨⟨⟨Z295,Z3868,Z295,Z295⟩,⟨Z1254,Z5393,Z1254,Z1254⟩,⟨Z2110,(R Z6656 u52 52),Z2110,Z2110⟩,⟨Z3044,(R (R Z7678 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z544,Z4881,Z544,Z544⟩,⟨(R u96 Z1446 96),Z5681,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2318,(R (R Z6980 u21 21) u85 85),Z2318,Z2318⟩,Z3260⟩,⟨⟨Z741,Z5128,Z741,Z741⟩,⟨(R u32 Z1628 32),Z5956,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2473 112),(R (R Z7295 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3465⟩,⟨⟨Z1028,Z5248,Z1028,Z1028⟩,⟨Z1891,(R (R Z6402 u21 21) u85 85),Z1891,Z1891⟩,⟨Z2789,(R (R Z7540 u52 52) u101 101),Z2789,Z2789⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28951 ok28951)
