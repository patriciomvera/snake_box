import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s22110 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 90169080578056) (lf 90117) (lf 90117)) (lf 1433647) (lf 14027448465) (lf 13946306040904549089338)) (node (node (lf 24740957921293) (lf 7748371179367729233934) (lf 24740957921293) (lf 24740957921293)) (lf 134702322573477) (lf 16711884953) (lf 3522847)) (node (node (lf 12147990681) (lf 2015350) (lf 12147990681) (lf 12147990681)) (lf 4094074925) (lf 1990851) (lf 3228003)) (node (node (lf 1026919682362613892) (lf 135253218738246) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1468216364308684866) (lf 16577896691) (lf 1080956277062393896))) (node (node (node (lf 4630585349) (lf 7305793433487435923464) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 8929206032956583854226) (lf 139105000128700)) (node (node (lf 25840603766799) (lf 134149948997646) (lf 25840603766799) (lf 25840603766799)) (lf 105015642841255) (lf 1126020867820241050) (lf 3408175)) (node (node (lf 118759605084296) (lf 97867541135396) (lf 118759605084296) (lf 118759605084296)) (lf 4228341807) (lf 16577781927) (lf 3162487)) (node (node (lf 26940786663461) (lf 9224480049914646020200) (lf 26940786663461) (lf 26940786663461)) (lf 57729259986953) (lf 1675407239156768852) (lf 981891933230809140))) (node (node (node (lf 13355786375) (lf 135249326424076) (lf 13355786375) (lf 13355786375)) (lf 11879686313) (lf 14832804037) (lf 3195139)) (node (node (lf 927828394321764486) (lf 115459727441956) (lf 927828394321764486) (lf 927828394321764486)) (lf 12416639145) (lf 6376087631) (lf 3408193)) (node (node (lf 10537361549) (lf 107763280150566) (lf 10537361549) (lf 10537361549)) (lf 9371806279240076607646) (lf 9150666052579048063176) (lf 119859854393379)) (node (lf 101716168335497) (lf 8560262142083443769540) (lf 69826975031351) (lf 1135019264605519907))) (node (node (node (lf 110511187370119) (lf 127552744914956) (lf 110511187370119) (lf 110511187370119)) (lf 837769598330101906) (lf 1108004270019068102) (lf 3326217)) (node (node (lf 114908697043081) (lf 108864805060676) (lf 114908697043081) (lf 114908697043081)) (lf 138001394393267) (lf 17114587295) (lf 3162451)) (node (node (lf 319523) (lf 127555295051826) (lf 319523) (lf 319523)) (lf 1613893) (lf 1639371844128178220) (lf 1134986279256612880)) (node (lf 12483674284) (lf 52232104501263) (lf 66528306077753) (lf 7379409277394614468624)))) (node (node (node (node (lf 548875) (lf 1114120) (lf 548875) (lf 548875)) (lf 1360121175480778766) (lf 16174948553) (lf 140204578857179)) (node (node (lf 81000834017446539126980612) (lf 7305712371992677990414) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16443187381) (lf 12765570287955625000986) (lf 3260709)) (node (node (lf 810733705035399300) (lf 135255500439656) (lf 810733705035399300) (lf 810733705035399300)) (lf 8389107757) (lf 15638241445) (lf 3178857)) (node (node (lf 10846928735012546469922) (lf 9076897071433748742214) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 113812943986823) (lf 16846348531) (lf 927836086473162787))) (node (node (node (lf 9463472261) (lf 115457848393736) (lf 9463472261) (lf 9463472261)) (lf 3288719377) (lf 64327135158341) (lf 1720444884831944766)) (node (node (lf 43433863536651) (lf 9002956941965119864846) (lf 43433863536651) (lf 43433863536651)) (lf 855785096552530086) (lf 6241820701) (lf 3162419)) (node (node (lf 10404369013426501156891) (lf 9076689887159191650340) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228243487) (lf 66528037642281) (lf 3309943)) (node (lf 57728185999399) (lf 119310502125765) (lf 139104933028021) (lf 1135007169977434147))) (node (node (node (lf 891803995215036551) (lf 90169349013516) (lf 891803995215036551) (lf 891803995215036551)) (lf 16174686377) (lf 1761367) (lf 3260675)) (node (node (lf 1187857) (lf 107763280150566) (lf 1187857) (lf 1187857)) (lf 12416622745) (lf 6376054815) (lf 3178821)) (node (node (lf 12684861581) (lf 127554489745446) (lf 12684861581) (lf 12684861581)) (lf 1564849) (lf 9150666052579047833768) (lf 756683906732064784)) (node (lf 128104984289445) (lf 8560262142083443769480) (lf 1684415537855774774) (lf 1117009263874179139))) (node (node (node (lf 110512261243017) (lf 9002956940865608237068) (lf 110512261243017) (lf 110512261243017)) (lf 1089973376620322962) (lf 5973385289) (lf 3162383)) (node (node (lf 936845489248256140) (lf 134153572876356) (lf 936845489248256140) (lf 936845489248256140)) (lf 105015911276699) (lf 1827025) (lf 3293523)) (node (node (lf 29139809902597) (lf 9224480020227832070194) (lf 29139809902597) (lf 29139809902597)) (lf 117111747322053) (lf 16174932143) (lf 981870486713819164)) (node (lf 1523886) (lf 14966972615) (lf 136905775325369) (lf 8043600163634562908200)))) (node (node (node (node (lf 1597573) (lf 6567788562548890320904) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 1522263958689046594) (lf 1144052860663316666)) (node (node (lf 112711552868493) (lf 9002812826777043746830) (lf 112711552868493) (lf 112711552868493)) (lf 1499191) (lf 138003542139035) (lf 3211559)) (node (node (lf 954862087519223940) (lf 97866870046746) (lf 954862087519223940) (lf 954862087519223940)) (lf 16980091067) (lf 1908967) (lf 3342697)) (node (node (lf 100617059377319) (lf 135254024044626) (lf 100617059377319) (lf 100617059377319)) (lf 8486466157489772093634) (lf 16846315699) (lf 1116987273641484332))) (node (node (node (lf 1155205) (lf 137448081276936) (lf 1155205) (lf 1155205)) (lf 7583703085) (lf 121510330785989) (lf 17114816735)) (node (node (lf 87420906365063) (lf 107762474844186) (lf 87420906365063) (lf 87420906365063)) (lf 1107989974220161190) (lf 14832853149) (lf 3326259)) (node (node (lf 102815008776339) (lf 135250937036836) (lf 102815008776339) (lf 102815008776339)) (lf 12819325087) (lf 1621361843598065704) (lf 3219847)) (node (lf 89464347826477860678582308) (lf 128107668906183) (lf 9298276040563618513076) (lf 1117002666804314147))) (node (node (node (lf 40134926016521) (lf 7305712370893166362636) (lf 40134926016521) (lf 40134926016521)) (lf 1378131176279400482) (lf 135804250415315) (lf 3350935)) (node (node (lf 10035389090457605750792) (lf 135251071254566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16711622809) (lf 14967070927) (lf 3342661)) (node (node (lf 105014032031887) (lf 7305793456577180106802) (lf 105014032031887) (lf 105014032031887)) (lf 104466222612656) (lf 8389484621) (lf 927820693310300176)) (node (lf 128104984289417) (lf 114912724033677) (lf 9372063017957968363734) (lf 1117012562409111587))) (node (node (node (lf 7379454317793297612932) (lf 1163278) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11363716797751741530148) (lf 14564384969) (lf 3490065)) (node (node (lf 1466515) (lf 115462009143366) (lf 1466515) (lf 1466515)) (lf 16845856947) (lf 122060556402896) (lf 3440987)) (node (node (lf 10773132750418740527108) (lf 134153572876356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 125908377247941) (lf 131956832059566) (lf 981871586225446942)) (node (lf 11879686309) (lf 999913480378695822) (lf 1121531563521802424) (lf 76974940848136)))) (node (node (node (node (lf 106662426886276) (lf 97865662087176) (lf 106662426886276) (lf 106662426886276)) (lf 12819226767) (lf 120410953375891) (lf 8389615733)) (node (node (lf 918828891648401540) (lf 7748524301755060109326) (lf 918828891648401540) (lf 918828891648401540)) (lf 11437260579666835947558) (lf 138003407855771) (lf 3424553)) (node (node (lf 12416393353) (lf 91270471270436) (lf 12416393353) (lf 12416393353)) (lf 12684992669) (lf 2023655) (lf 3482023)) (node (node (lf 1035923583082487942) (lf 137454523727976) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8486466157489704943750) (lf 68727597867093) (lf 981880382318559267))) (node (node (node (lf 1613957) (lf 107761535320076) (lf 1613957) (lf 1613957)) (lf 11879702701) (lf 14295916741) (lf 140204310257855)) (node (node (lf 113810124972175) (lf 97867541135396) (lf 113810124972175) (lf 113810124972175)) (lf 3825639465) (lf 16980353229) (lf 3424567)) (node (node (lf 981886983818403986) (lf 97867675353126) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114325175) (lf 136905372803273) (lf 3359103)) (node (lf 92919941079177) (lf 114912455598217) (lf 9298276040562678857908) (lf 927853678659469347))) (node (node (node (lf 84122371432583) (lf 107761535320076) (lf 84122371432583) (lf 84122371432583)) (lf 133603213615283) (lf 135804116164807) (lf 3178761)) (node (node (lf 114908697059469) (lf 127555295051826) (lf 114908697059469) (lf 114908697059469)) (lf 67623924949019) (lf 17114587351) (lf 3293511)) (node (node (lf 122058542669978) (lf 8560181060790966075442) (lf 122058542669978) (lf 122058542669978)) (lf 680003) (lf 8389533741) (lf 981863889644314640)) (node (lf 8560118005452542083208) (lf 114362968211596) (lf 9372063017957162926262) (lf 1117024657037197379))) (node (node (node (lf 1812045835) (lf 135249460641806) (lf 1812045835) (lf 1812045835)) (lf 134702591025331) (lf 16711885013) (lf 3277083)) (node (node (lf 14161436819) (lf 137452242026566) (lf 14161436819) (lf 14161436819)) (lf 1548349) (lf 1990885) (lf 3473761)) (node (node (lf 125906229502117) (lf 9224416979728653418564) (lf 125906229502117) (lf 125906229502117)) (lf 8412634141899923931268) (lf 16175145169) (lf 774711499381112872)) (node (lf 12684992653) (lf 7583965201) (lf 69827377979451) (lf 6051171642093026263048))))) (node (node (node (node (node (lf 286725) (lf 97865662087176) (lf 286725) (lf 286725)) (lf 11142112670088899641358) (lf 14027432137) (lf 140204713140443)) (node (node (lf 42334217707533) (lf 6567788565847425204238) (lf 42334217707533) (lf 42334217707533)) (lf 16443154611) (lf 1794139) (lf 3178789)) (node (node (lf 14295670937) (lf 2048122) (lf 14295670937) (lf 14295670937)) (lf 4094074909) (lf 133056343867586) (lf 3260771)) (node (node (lf 1026919682631049348) (lf 137452242026566) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1468220762355195970) (lf 16846332147) (lf 1116985074618228776))) (node (node (node (lf 2483134469) (lf 107761266884616) (lf 2483134469) (lf 2483134469)) (lf 11745419407) (lf 8929206034056095482002) (lf 139104999932092)) (node (node (lf 43432789811215) (lf 135249460641806) (lf 43432789811215) (lf 43432789811215)) (lf 135802505322675) (lf 1126021967331868826) (lf 3440943)) (node (node (lf 1269787) (lf 107763145932836) (lf 1269787) (lf 1269787)) (lf 4228341791) (lf 15503777959) (lf 3211639)) (node (lf 22542605918217) (lf 57729259970569) (lf 1675407239156768820) (lf 1135006070465912884))) (node (node (node (lf 11208351879) (lf 6051225687487578062860) (lf 11208351879) (lf 11208351879)) (lf 11879686289) (lf 16443482325) (lf 3219847)) (node (node (lf 927837190414786694) (lf 134151425392676) (lf 927837190414786694) (lf 927837190414786694)) (lf 12416639129) (lf 6376087583) (lf 3473729)) (node (node (lf 12684861595) (lf 9002893904764476096550) (lf 12684861595) (lf 12684861595)) (lf 1441185969646010416) (lf 9150666052579048063144) (lf 684626310546522128)) (node (lf 128105521160359) (lf 7969930299079227113608) (lf 1684415537923154006) (lf 981897974504865827))) (node (node (node (lf 110510650499205) (lf 134149814779916) (lf 110510650499205) (lf 110510650499205)) (lf 1089973376620331187) (lf 1108007568621101254) (lf 3178765)) (node (node (lf 114910844559501) (lf 1605700) (lf 114910844559501) (lf 114910844559501)) (lf 12685107355) (lf 1585318752055656528) (lf 3195219)) (node (node (lf 417827) (lf 134152364916786) (lf 417827) (lf 417827)) (lf 11953832472922519257092) (lf 1639378441197944876) (lf 981868287690563608)) (node (lf 12483674284) (lf 12322848423588720590862) (lf 136905775554793) (lf 8043744265628499492880)))) (node (node (node (node (lf 1161964990027087876) (lf 127552476479496) (lf 1161964990027087876) (lf 1161964990027087876)) (lf 11879702695) (lf 14027399313) (lf 140204578660539)) (node (node (lf 81000834017453136196747268) (lf 97866064740366) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 12685058213) (lf 12765696389844770185242) (lf 3309861)) (node (node (lf 954848893111255172) (lf 137455329034356) (lf 954848893111255172) (lf 954848893111255172)) (lf 12685107381) (lf 16443547845) (lf 3211625)) (node (node (lf 1324083581899038754) (lf 9224480031222948347974) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 127008023060679) (lf 16577880275) (lf 981879282806915107))) (node (node (node (lf 1122437) (lf 127552476479496) (lf 1122437) (lf 1122437)) (lf 7583703087) (lf 102762974726248130400632900) (lf 1720444884563509310)) (node (node (lf 43433863667727) (lf 9003056021156922195982) (lf 43433863667727) (lf 43433863667727)) (lf 1107989974287311026) (lf 14832853205) (lf 3195187)) (node (node (lf 10404369013426366930954) (lf 115459727441956) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 8523341871) (lf 62129453998121) (lf 3342711)) (node (lf 57727112241161) (lf 128106595147973) (lf 136905641205973) (lf 981886979388424227))) (node (node (node (lf 1122313) (lf 6567788564747913576460) (lf 1122313) (lf 1122313)) (lf 16174686353) (lf 52232641470535) (lf 3293443)) (node (node (lf 9346855575561) (lf 108862791794726) (lf 9346855575561) (lf 9346855575561)) (lf 16711622837) (lf 8523604047) (lf 3195205)) (node (node (lf 14832345229) (lf 134151559610406) (lf 14832345229) (lf 14832345229)) (lf 1548473) (lf 9150666052578913616040) (lf 783705503086960656)) (node (lf 101716168319113) (lf 8560262142083443753096) (lf 136905775308983) (lf 1135023662652096579))) (node (node (node (lf 6198790635083801870468) (lf 91268994875406) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1482805) (lf 5973385241) (lf 3244303)) (node (node (lf 936845489248256136) (lf 135253084520516) (lf 936845489248256136) (lf 936845489248256136)) (lf 12819325083) (lf 1810649) (lf 3342675)) (node (node (lf 10773132750418941878306) (lf 108864805060676) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 125907840344261) (lf 17114456239) (lf 1134992876326117404)) (node (lf 1417261) (lf 122609439662223) (lf 136905641238745) (lf 8043744278822639026216)))) (node (node (node (node (lf 1204359) (lf 9002758780282980319240) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 1522266157712302146) (lf 1135045111048782010)) (node (node (lf 112711552966797) (lf 9076599803072016171022) (lf 112711552966797) (lf 112711552966797)) (lf 31339772796967) (lf 138003676356819) (lf 3260711)) (node (node (lf 954862087519273092) (lf 107762474844186) (lf 954862087519273092) (lf 954862087519273092)) (lf 12685058221) (lf 16577798375) (lf 3178861)) (node (node (lf 96218610196615) (lf 137453047332946) (lf 96218610196615) (lf 96218610196615)) (lf 7896134315035445444742) (lf 16309182643) (lf 1135001672419213347))) (node (node (node (lf 11074117765) (lf 78074720927756) (lf 11074117765) (lf 11074117765)) (lf 3288670225) (lf 134705007206611) (lf 17114816703)) (node (node (lf 96216999387271) (lf 1261594) (lf 96216999387271) (lf 96216999387271)) (lf 1515577) (lf 14832804045) (lf 3391797)) (node (node (lf 120409073901723) (lf 137449960325156) (lf 120409073901723) (lf 120409073901723)) (lf 17114325179) (lf 128108608430249) (lf 3244411)) (node (lf 89464347790445215167578120) (lf 119310502125705) (lf 9298276040563618382004) (lf 1117002666804314179))) (node (node (node (lf 40134926082057) (lf 97865930522636) (lf 40134926082057) (lf 40134926082057)) (lf 1378133375302656034) (lf 135804250415303) (lf 3449251)) (node (node (lf 10035389090457605734408) (lf 107764085456946) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1531963) (lf 17114587355) (lf 3162439)) (node (node (lf 122606218076303) (lf 107764085456946) (lf 122606218076303) (lf 122606218076303)) (lf 1597507) (lf 8389484589) (lf 954842291477438480)) (node (lf 128105521160329) (lf 121509793800333) (lf 9372063017957968363702) (lf 1135026961187029027))) (node (node (node (lf 7379454317793767399558) (lf 115458251046926) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11363716799950966136868) (lf 16711885015) (lf 3408153)) (node (node (lf 1728659) (lf 127556637229126) (lf 1728659) (lf 1728659)) (lf 138001260109979) (lf 876611) (lf 3539291)) (node (node (lf 99517413531813) (lf 135253084520516) (lf 99517413531813) (lf 99517413531813)) (lf 117111747289221) (lf 139654084542638) (lf 981891931754414110)) (node (lf 11879686285) (lf 5436465225) (lf 1121531562716496056) (lf 6567671468958578475016)))) (node (node (node (node (lf 1089541) (lf 8560090965708674318344) (lf 1089541) (lf 1089541)) (lf 1564847) (lf 8929206034056162730178) (lf 139105067245789)) (node (node (lf 918828892453707908) (lf 8560181040999756775438) (lf 918828892453707908) (lf 918828892453707908)) (lf 101717107957927) (lf 1126021967399051474) (lf 3506473)) (node (node (lf 14563877001) (lf 9002758795676143108132) (lf 14563877001) (lf 14563877001)) (lf 16980091053) (lf 1892551) (lf 3178869)) (node (node (lf 1035927981128999046) (lf 135256305746036) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1646665) (lf 68727597867061) (lf 981891932828155950))) (node (node (node (lf 13221798021) (lf 108861046964236) (lf 13221798021) (lf 13221798021)) (lf 11879702697) (lf 16443416787) (lf 1148555360443547838)) (node (node (lf 96217938911367) (lf 107763145932836) (lf 96217938911367) (lf 96217938911367)) (lf 3825639449) (lf 14832738461) (lf 3391803)) (node (node (lf 981886983952621714) (lf 8560090982201348735014) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819226783) (lf 136905372803241) (lf 3383707)) (node (lf 128104447402149) (lf 128107668906181) (lf 2023543) (lf 981896874993221667))) (node (node (node (lf 92918464454791) (lf 7748515293456293724172) (lf 92918464454791) (lf 92918464454791)) (lf 133602810945683) (lf 135804653068487) (lf 3211529)) (node (node (lf 97316511015049) (lf 134152364916786) (lf 97316511015049) (lf 97316511015049)) (lf 11584834534455804051482) (lf 14967038111) (lf 3342663)) (node (node (lf 999903581552459918) (lf 9002902918560800620594) (lf 999903581552459918) (lf 999903581552459918)) (lf 1614019) (lf 7583932461) (lf 1080943082922860560)) (node (lf 8560118009301034123400) (lf 120960239378572) (lf 9372058511608756486326) (lf 1135039055815114787))) (node (node (node (lf 1812062219) (lf 6051225688587089690638) (lf 1812062219) (lf 1812062219)) (lf 103915996995749) (lf 14564368537) (lf 3391773)) (node (node (lf 12147957907) (lf 1720402) (lf 12147957907) (lf 12147957907)) (lf 4094124085) (lf 1876163) (lf 3514795)) (node (node (lf 810742502202318980) (lf 115462009143366) (lf 810742502202318980) (lf 810742502202318980)) (lf 8412670170696942895236) (lf 16175145137) (lf 900812289283219496)) (node (lf 97318390243469) (lf 14027448525) (lf 69827243499579) (lf 6567680476157833232392))))) (node (node (node (node (node (lf 548869) (lf 107761266884616) (lf 548869) (lf 548869)) (lf 1360121175547961382) (lf 16174948557) (lf 140204713140411)) (node (node (lf 42334217805837) (lf 91268994875406) (lf 42334217805837) (lf 42334217805837)) (lf 12416622757) (lf 52232909905947) (lf 3195173)) (node (node (lf 14295474309) (lf 127557442535506) (lf 14295474309) (lf 14295474309)) (lf 8389107765) (lf 16443580645) (lf 3309923)) (node (node (lf 1368103) (lf 9224317901636362715206) (lf 1368103) (lf 1368103)) (lf 1468220762757849154) (lf 16443662547) (lf 1134999473396146216))) (node (node (node (lf 4630618117) (lf 7748515291257270468616) (lf 4630618117) (lf 4630618117)) (lf 1450033) (lf 1744981) (lf 139104597278908)) (node (node (lf 43433863553039) (lf 137448483930126) (lf 43433863553039) (lf 43433863553039)) (lf 135801968418983) (lf 6241869909) (lf 3457327)) (node (node (lf 32437673631771) (lf 8560172045895129923620) (lf 32437673631771) (lf 32437673631771)) (lf 8523341883) (lf 1908841) (lf 3252619)) (node (lf 57727112241189) (lf 99135754527527676485861384) (lf 1675405039931916340) (lf 963877534855512118))) (node (node (node (lf 13355835527) (lf 6567734521552385032204) (lf 13355835527) (lf 13355835527)) (lf 16174686381) (lf 16443416773) (lf 3227907)) (node (node (lf 927837191354318991) (lf 135250937036836) (lf 927837191354318991) (lf 927837191354318991)) (lf 16711622839) (lf 6376054863) (lf 3522881)) (node (node (lf 103914386186381) (lf 108862791794726) (lf 103914386186381) (lf 103914386186381)) (lf 1564861) (lf 8855486620552901755048) (lf 711647908310794256)) (node (lf 128104447402121) (lf 8560226109437932765320) (lf 1684415537923153974) (lf 981897981551394894))) (node (node (node (lf 92919001391241) (lf 135249326424076) (lf 92919001391241) (lf 92919001391241)) (lf 1089971177462849682) (lf 1108007568553951430) (lf 3195149)) (node (node (lf 792713258540826760) (lf 115461874925636) (lf 792713258540826760) (lf 792713258540826760)) (lf 16845873339) (lf 1827037) (lf 3227987)) (node (node (lf 1351717) (lf 135251876560946) (lf 1351717) (lf 1351717)) (lf 11953868501719538221060) (lf 17114734799) (lf 1134990677302861848)) (node (lf 1425580) (lf 14027448519) (lf 136905775456473) (lf 8043744270026546003992)))) (node (node (node (node (lf 1106053) (lf 135249057988616) (lf 1106053) (lf 1106053)) (lf 11879702671) (lf 16174948497) (lf 1144052860663513306)) (node (node (lf 95117487743109) (lf 7748434229762512535566) (lf 95117487743109) (lf 95117487743109)) (lf 16443154597) (lf 138003542139091) (lf 3326245)) (node (node (lf 954862087519273106) (lf 90170288537626) (lf 954862087519273106) (lf 954862087519273106)) (lf 12685107373) (lf 16443547813) (lf 3260777)) (node (node (lf 1324087979945549858) (lf 127557442535506) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 118210990497927) (lf 16577880243) (lf 981891932693938220))) (node (node (node (lf 11074084997) (lf 134149546344456) (lf 11074084997) (lf 11074084997)) (lf 3288703017) (lf 119311307530437) (lf 17114816759)) (node (node (lf 9961593097067841052682) (lf 9076842997451894620174) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 1107986675685277862) (lf 14832853197) (lf 3277107)) (node (node (lf 102815008792731) (lf 127554355527716) (lf 102815008792731) (lf 102815008792731)) (lf 12819325111) (lf 66527500509225) (lf 3449251)) (node (lf 57727112224777) (lf 110514274869385) (lf 136905641074869) (lf 981894675969933347))) (node (node (node (lf 22541666230281) (lf 91268860657676) (lf 22541666230281) (lf 22541666230281)) (lf 1466419) (lf 65426781003847) (lf 3318163)) (node (node (lf 26939175854093) (lf 1359910) (lf 26939175854093) (lf 26939175854093)) (lf 12416524441) (lf 8523603999) (lf 3260741)) (node (node (lf 990895282651873420) (lf 135251071254566) (lf 990895282651873420) (lf 990895282651873420)) (lf 1548465) (lf 1007723) (lf 900799095143424016)) (node (lf 128105521160357) (lf 1679437) (lf 140204310421687) (lf 981902372551442467))) (node (node (node (lf 7379382255801213173892) (lf 97866064740366) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 64324987412517) (lf 5973286937) (lf 3440913)) (node (node (lf 936845489248239752) (lf 137452107808836) (lf 936845489248239752) (lf 936845489248239752)) (lf 16845889723) (lf 1810641) (lf 3424597)) (node (node (lf 10773096719422698307588) (lf 115461874925636) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 112713432342661) (lf 139654084739278) (lf 756691603313459230)) (node (lf 3020201997) (lf 13893165199) (lf 136905641238713) (lf 9298140890235679752232)))) (node (node (node (node (lf 1597575) (lf 7231925392399170682888) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 1522266157846519874) (lf 1144052310303523002)) (node (node (lf 774704907479523460) (lf 107761669537806) (lf 774704907479523460) (lf 774704907479523460)) (lf 34638307680295) (lf 122610245066907) (lf 3309863)) (node (node (lf 1253401) (lf 8560172040397571784730) (lf 1253401) (lf 1253401)) (lf 12685058205) (lf 15638257863) (lf 3244397)) (node (node (lf 819750800968704134) (lf 134155988795496) (lf 819750800968704134) (lf 819750800968704134)) (lf 8486430125394151096454) (lf 9224480056519836713138) (lf 1135001672419401772))) (node (node (node (lf 13221601413) (lf 84671790792716) (lf 13221601413) (lf 13221601413)) (lf 7583703081) (lf 14832804051) (lf 140204578693311)) (node (node (lf 113809185431687) (lf 127553684439066) (lf 113809185431687) (lf 113809185431687)) (lf 3825655861) (lf 16980353237) (lf 3424565)) (node (node (lf 837756402579759250) (lf 7231925408891845099558) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819292335) (lf 132506789388489) (lf 3277179)) (node (lf 97318121824421) (lf 128106595147913) (lf 9150688575524852891828) (lf 1135017065582231587))) (node (node (node (lf 9740205152083120300036) (lf 7748434228663000907788) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1378133375436873762) (lf 122609976631495) (lf 3482023)) (node (node (lf 79724190736521) (lf 108863597101106) (lf 79724190736521) (lf 79724190736521)) (lf 33539064487963) (lf 14967070879) (lf 3211591)) (node (node (lf 104464276209806) (lf 8560172053591711318066) (lf 104464276209806) (lf 104464276209806)) (lf 565315) (lf 7181279277) (lf 963849490866397200)) (node (lf 6789194545579406164104) (lf 120960239378628) (lf 9372063017957968232630) (lf 1144034160575987747))) (node (node (node (lf 7379454317793767399556) (lf 127552879132686) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 101716973740197) (lf 14564384921) (lf 3424537)) (node (node (lf 12013756563) (lf 134153707094086) (lf 12013756563) (lf 12013756563)) (lf 16845856923) (lf 194620672196642) (lf 3318163)) (node (node (lf 95119098552453) (lf 137452107808836) (lf 95119098552453) (lf 95119098552453)) (lf 8412670172896167502018) (lf 139653413453998) (lf 1116979577060089886)) (node (lf 12684992677) (lf 5436465169) (lf 1121530463204868280) (lf 76974940848136)))) (node (node (node (node (lf 872488965) (lf 9002812823478508863496) (lf 872488965) (lf 872488965)) (lf 1433743) (lf 8043744303020015894674) (lf 139105067245757)) (node (node (lf 1171471) (lf 115458251046926) (lf 1171471) (lf 1171471)) (lf 135802102669491) (lf 999920078253867162) (lf 3391789)) (node (node (lf 14564139161) (lf 9076545771971115532324) (lf 14564139161) (lf 14564139161)) (lf 16980091037) (lf 1892519) (lf 3277173)) (node (node (lf 1035927981531652230) (lf 137455329034356) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 57729259987013) (lf 66528305913909) (lf 1135002771931029550))) (node (node (node (lf 9597689991) (lf 1146892) (lf 9597689991) (lf 9597689991)) (lf 11879702673) (lf 14564368581) (lf 3162371)) (node (node (lf 113810124955783) (lf 108862657576996) (lf 113810124955783) (lf 113810124955783)) (lf 8120639529) (lf 16980353181) (lf 3350935)) (node (node (lf 1286173) (lf 9002812839971183280166) (lf 1286173) (lf 1286173)) (lf 17114325167) (lf 132506789159081) (lf 3473791)) (node (lf 97318121824393) (lf 119310502109321) (lf 69827109511223) (lf 1080976068271767587))) (node (node (node (lf 110510650499207) (lf 108861046964236) (lf 110510650499207) (lf 110510650499207)) (lf 133603213631667) (lf 999917878962176198) (lf 3227913)) (node (node (lf 114908697059465) (lf 135251876560946) (lf 114908697059465) (lf 114908697059465)) (lf 12685107379) (lf 17114587343) (lf 3457353)) (node (node (lf 122058542669966) (lf 9224263847445717893170) (lf 122058542669966) (lf 122058542669966)) (lf 1630403) (lf 8389238829) (lf 1116971880478695440)) (node (lf 8560118009301034107016) (lf 120960037978252) (lf 2039929) (lf 1135043453861691459))) (node (node (node (lf 1155085) (lf 6125012664882062114830) (lf 1155085) (lf 1155085)) (lf 12685058227) (lf 16711885001) (lf 3440925)) (node (node (lf 14295441555) (lf 1900648) (lf 14295441555) (lf 14295441555)) (lf 4094124061) (lf 1990887) (lf 3162467)) (node (node (lf 1026919682631073957) (lf 127556637229126) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8412670172895966150788) (lf 16174948529) (lf 981877083783626787)) (node (lf 103915460010125) (lf 14027448521) (lf 13946306041455445885018) (lf 78074452492296))))) (node (node (node (node (node (lf 286731) (lf 108860778528776) (lf 286731) (lf 286731)) (lf 1360113478899384334) (lf 14027432081) (lf 139105067032763)) (node (node (lf 81000833945388945089052676) (lf 9224119712466432475150) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 134702591025317) (lf 67626072694811) (lf 3227941)) (node (node (lf 14295670941) (lf 134155988795496) (lf 14295670941) (lf 14295670941)) (lf 4094009373) (lf 15638241477) (lf 3342691)) (node (node (lf 30239724216359) (lf 9076843028238220197958) (lf 30239724216359) (lf 30239724216359)) (lf 118211393167559) (lf 16443662515) (lf 918828887084204067))) (node (node (node (lf 4630814725) (lf 108860778528776) (lf 4630814725) (lf 4630814725)) (lf 3288719401) (lf 51132995625029) (lf 2089087)) (node (node (lf 43432789794827) (lf 8560235084195285319694) (lf 43432789794827) (lf 43432789794827)) (lf 135802505322663) (lf 6241820749) (lf 3506479)) (node (node (lf 50029859676187) (lf 108862657576996) (lf 50029859676187) (lf 50029859676187)) (lf 4228309039) (lf 66528037642313) (lf 3277175)) (node (lf 57727649128487) (lf 114912455614661) (lf 1675407238955171892) (lf 981884780365135907))) (node (node (node (lf 13356032135) (lf 6125057699778824273932) (lf 13356032135) (lf 13356032135)) (lf 11879653521) (lf 9003002018649834406084) (lf 3252619)) (node (node (lf 927837191354310790) (lf 97867675353126) (lf 927837191354310790) (lf 927837191354310790)) (lf 12416622761) (lf 8523604055) (lf 3547567)) (node (node (lf 121506572230797) (lf 115459861659686) (lf 121506572230797) (lf 121506572230797)) (lf 1564857) (lf 9150634525732254580904) (lf 756683904920084496)) (node (lf 97318121808009) (lf 8560262138234951729288) (lf 1684412239320891446) (lf 1135020364117164099))) (node (node (node (lf 110512261177481) (lf 137448349712396) (lf 110512261177481) (lf 110512261177481)) (lf 1089973376486105234) (lf 5973401685) (lf 3244301)) (node (node (lf 936828446616682632) (lf 127556503011396) (lf 936828446616682632) (lf 936828446616682632)) (lf 12819325107) (lf 1827033) (lf 3277139)) (node (node (lf 29140078370853) (lf 137450899849266) (lf 29140078370853) (lf 29140078370853)) (lf 11953868503918561476612) (lf 17114734767) (lf 1134990677303123992)) (node (lf 1523884) (lf 114912858267791) (lf 136905775456441) (lf 7895990176750040891422)))) (node (node (node (node (lf 1204357) (lf 90169080578056) (lf 1204357) (lf 1204357)) (lf 1450159) (lf 50033618231379) (lf 1144052860663513274)) (node (node (lf 95118293082253) (lf 8560090969007209201678) (lf 95118293082253) (lf 95118293082253)) (lf 9002857885867424759972) (lf 121510733439131) (lf 3162407)) (node (node (lf 954862087250788484) (lf 91269800181786) (lf 954862087250788484) (lf 954862087250788484)) (lf 12685107357) (lf 15369543845) (lf 3309929)) (node (node (lf 1324087980348203042) (lf 134154512400466) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 127008023109831) (lf 16846315731) (lf 1080958476085461027))) (node (node (node (lf 13221568645) (lf 135249057988616) (lf 13221568645) (lf 13221568645)) (lf 3288702993) (lf 14564368595) (lf 140204578889919)) (node (node (lf 9961593105863934074890) (lf 97866870046746) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1107989974287311014) (lf 16980353243) (lf 3309875)) (node (node (lf 102814874558611) (lf 134151425392676) (lf 102814874558611) (lf 102814874558611)) (lf 12819325103) (lf 1621357445551554600) (lf 3187075)) (node (lf 89462576903014139050622984) (lf 128107132035271) (lf 9298276040563618513108) (lf 1080973869248479299))) (node (node (node (lf 40133852274697) (lf 7231925394598193938444) (lf 40133852274697) (lf 40133852274697)) (lf 32439284441139) (lf 119311441748167) (lf 3326211)) (node (node (lf 10035389090457605750796) (lf 115459861659686) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 16711622825) (lf 14967070935) (lf 3293509)) (node (node (lf 1288081174635470862) (lf 137450094542886) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1515697) (lf 7584178253) (lf 900799095143686160)) (node (lf 128104447385737) (lf 5167947789) (lf 140204310192311) (lf 1080983764853276707))) (node (node (node (lf 7379454313395251101828) (lf 108861181181966) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11363464596172608782372) (lf 14564384981) (lf 3457297)) (node (node (lf 1269907) (lf 1622086) (lf 1269907) (lf 1269907)) (lf 12550824091) (lf 1777873) (lf 3391835)) (node (node (lf 10773132748219717271556) (lf 127556503011396) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 125907571875973) (lf 139654084739246) (lf 783713199668355102)) (node (lf 11068316686594672459788) (lf 14966972559) (lf 1121531563521933528) (lf 9298077847537477845046)))) (node (node (node (node (lf 1597587) (lf 7305712368694143107080) (lf 1597587) (lf 1597587)) (lf 1433767) (lf 120410953392339) (lf 2072701)) (node (node (lf 918820095555379332) (lf 108861181181966) (lf 918820095555379332) (lf 918820095555379332)) (lf 65424633258023) (lf 138003676356763) (lf 3326247)) (node (node (lf 1261056277933662216) (lf 108861986488346) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 16980091061) (lf 15638257831) (lf 3285391)) (node (node (lf 1035927981531660455) (lf 135255500439656) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 8486466154191170060422) (lf 2007157) (lf 918841538044854318))) (node (node (node (lf 1351813) (lf 97865930522636) (lf 1351813) (lf 1351813)) (lf 7583703057) (lf 134704470319301) (lf 17114783935)) (node (node (lf 96217938927759) (lf 91270471270436) (lf 96217938927759) (lf 96217938927759)) (lf 3825655833) (lf 14832803997) (lf 3506485)) (node (node (lf 981871590655615122) (lf 7305712385186817523750) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819292319) (lf 128108474212521) (lf 3416479)) (node (lf 101716168335525) (lf 128107132035269) (lf 9298262528114529304756) (lf 1135017065582231619))) (node (node (node (lf 9740205152083657170948) (lf 8560090967907697573900) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 102816619602099) (lf 135804653068499) (lf 3547567)) (node (node (lf 97316511015053) (lf 1458226) (lf 97316511015053) (lf 97316511015053)) (lf 34638576115739) (lf 14967038159) (lf 3260743)) (node (node (lf 122056462254222) (lf 108863597101106) (lf 122056462254222) (lf 122056462254222)) (lf 581699) (lf 8389533773) (lf 981863889644052496)) (node (lf 8560081976655523119240) (lf 990906280989720716) (lf 9150697582724241866934) (lf 1144034165206794330))) (node (node (node (lf 1006739467) (lf 134149948997646) (lf 1006739467) (lf 1006739467)) (lf 12416622771) (lf 14564368585) (lf 3244315)) (node (node (lf 14161240211) (lf 135253218738246) (lf 14161240211) (lf 14161240211)) (lf 9224227824150620029082) (lf 1892581) (lf 3408225)) (node (node (lf 125905692598437) (lf 9076843027138708570180) (lf 125905692598437) (lf 125905692598437)) (lf 7822338331541218279556) (lf 1974385) (lf 1134993975838007326)) (node (lf 11611185293) (lf 5436416017) (lf 2056315) (lf 7748263089678137262088)))) (node (node (node (node (lf 2483101701) (lf 9224173752363426136072) (lf 2483101701) (lf 2483101701)) (lf 105015105872015) (lf 8929188018558074372242) (lf 139105000128732)) (node (node (lf 43431850270731) (lf 127552879132686) (lf 43431850270731) (lf 43431850270731)) (lf 135802102669479) (lf 1126021967399051418) (lf 3359023)) (node (node (lf 119309428007049) (lf 9224119724561060380708) (lf 119309428007049) (lf 119309428007049)) (lf 4228341815) (lf 16577781959) (lf 3309941)) (node (node (lf 1384489) (lf 137455463252086) (lf 1384489) (lf 1384489)) (lf 40136939708425) (lf 68727329169461) (lf 981883680853491747))) (node (node (node (lf 11208302727) (lf 134149814779916) (lf 11208302727) (lf 11208302727)) (lf 16174686383) (lf 16443449557) (lf 3187075)) (node (node (lf 783713206245908614) (lf 1343524) (lf 783713206245908614) (lf 783713206245908614)) (lf 12416639157) (lf 1826911) (lf 3375425)) (node (node (lf 1279072875734867980) (lf 9224173768856100552742) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 17114325151) (lf 136904835670185) (lf 3539327)) (node (lf 128104984289447) (lf 128106595131529) (lf 66528440148023) (lf 1117004865827602499))) (node (node (node (lf 92919001325703) (lf 115458116829196) (lf 92919001325703) (lf 92919001325703)) (lf 133602945163411) (lf 1108007568621101266) (lf 3293449)) (node (node (lf 97316510998665) (lf 137450899849266) (lf 97316510998665) (lf 97316510998665)) (lf 103916399648923) (lf 14966972575) (lf 3490127)) (node (node (lf 303139) (lf 115460666966066) (lf 303139) (lf 303139)) (lf 1728707) (lf 1639378441600843820) (lf 1134986279256350736)) (node (lf 12550791341) (lf 1695823) (lf 66528440393833) (lf 6420178585559972954128))) (node (node (node (lf 24740152582155) (lf 6125057700878335901710) (lf 24740152582155) (lf 24740152582155)) (lf 12148170917) (lf 14564270233) (lf 3490079)) (node (node (lf 12147990675) (lf 1998964) (lf 12147990675) (lf 12147990675)) (lf 8389107771) (lf 1892547) (lf 3195235)) (node (node (lf 1026915284316102788) (lf 134153707094086) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1630279) (lf 132506722107568) (lf 981891932425502760)) (node (lf 846773498580074636) (lf 16174948559) (lf 13946297033705294348346) (lf 7748272096877392019464))))))
set_option maxRecDepth 524288 in
private def p22110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8e1aa836282db057c0b6438386ae0e0a0b8c15f02e105be0af816e82d7057c0b546bd8df61b7a33fc6fb0cfd002e35e800a8d631af435846618d7a198232fc6f50cbd1a9638c86a48ddb1cb437646b98e5a1ae2377c7370ddd1aee39b86ba8e131c5c38e46798e2e19e2382c7250e29199e39286668df31cc4385465b8e62196a37bc72f0e351b0e397870889eb1c1427a44e38df2138a327c6f709c50d0e36183428017193c00546418c82002a208c359082110561ac8414939f0d6c4e749bd82c626f2129c16304a506360b0818c831305840c4418b82c2062a1c2c35707090dee01d837a8cdb0d6c336413f86b604fa32ac35f0ca9289e1ad8a42943f11dc52449f7806627da50bc35b144d26ee1638a1e8e6700dc50b437986b60de21bbc35b06ed0df61ad837c883f0d7c20f441d86be107220dc35f08350dd61ad8374872f0d741cb439386ba0e4a1cac35d072910861af842088470d7c211411386b6044a380c31914651a6639686988d8f050409c46bf8d7e0d0a362c3430d8e1b12374c51b07da01141cc45c189ea26ec38287010dea1c9437487330b821052554c20103d11a5e1ab86968e771614281469f8e761a7a553c03d14c92a964d486848d2f058434b4aa385a62a860f581e6953f0bbc0f44a9d842a010c0ce4a9b85ea07a254bc163152d2a660838138952f09b40b54a95808227ca549c5df0b8d1c9e38b872693bb057c4ee47358e2e1cd2548c2ef04d109560b1825487030d5c1c04a8f811a07fa546c9a50d95191e323873294cf058c4dd418f86ae05840c7470782c6299a325c4f50016192c38246438402190a36ac357070a002c36a87310c811a46348818c8c031c1c27a45c18b8218024f9c02d0031279e01e89e680eb05844f9407380ea00340394a8b848603a2544c119021d0f1e206824b01d50f161e284ef078d2a1e18e862294c3100c25684f0822700bc2838a60821b044c007810c950b139427483da950711c426b83fd09e1292e01b8a4a950316141af80f30876108234bc697031929fe1ed837694fb08540f44a558756295208bc4a9022d19c637d867094f708dc1fc80ce94f316042828a778a26140a299c5330a0529d61ae802f075a0de2539c5810a051a0628585028caf195c3404a71875a01ba537c03900310dee287837a94db00c40fb817e94d700c43394a698062006252ac5070a8119be02180188cab03cc20f454b89c6033c37c86550cdd04fe01c8a54822f045c2a5813e8e471cc43914a6785b226ea324c6490015299601580188ceb0d6c33a4a638a1a060233ac4450ce929861df8378935708540cc46fd935613d236ec50d051a276233dc6fd09e919ce07780188a9719ec39b86728a93152c27b85488b731c6436e45b38b7213e42d94a5f805a26b252ec4fd0a8119d6285866d80720df2329c2170339034e069866d0ca619d408b4a5b936a1b4a52cc68b0d9f1bd436746c989ea1b2439786fc85e7164417980f504d127ae28c856c8cb31cbc32c418f8d22063a34bc69713d60e0a52bc0f700310e661ae83989493100c524412f825e006252ac50706f9294e1af845c94a30c3c51dc32d06a128d619a8191147628d2527ca41093929362878180949714240c04a4986d20f0a523c35b09a2290c51e4a45881215fa521c4ab095a0df2360c6c1068528f61fe8a3d09e1290620e841f0b1e127a51fc35b06f528b6516834283bb05cc0ee4a3d87520fc21c4c35d071200622ecc0ef021117562ea84fd0bb128ee1578a398b1a099a51bc501003128d60c882a88d3b1cdc34e4a338976024c0a64a3189ce0fc2517c389009128b635f87398e761ce2359c3430d661cdc3604a2b88fa17ca514c32d065e28560238a148cef1c9433b4a278a0e0dea512c53f0be919f609f82730cfa1ad639686b4944716242814a218b06140a50fc173143b0c4c1474a1b862609041a84a198972189250bc285036e06024fec35b13f92856291819c942709fc1334a1188f60482507c51d032d28362c88502941711fc0904a0986620552503c0490031281628d850294071464281466b8e4a19aa500c62d0a32176a4ffc2f103d10e461ae83908997132c31549fd887210824fdc7250e6527e61ad83ab072127de0fb809493eb143428147138e5e1c4a4f9c69103151bfe37f84f493e314642eb46d98dea1b62322c645001527be341868e93db03c400c464d8016192e326864a8ca3194434b49eb8ca21b6a321c1610c86063a4f4c6d90dea1a524f3c02f0031279636a87310dc5278e03c89e186ce18fe364863f0c7b18f400549df83ee060a4eec02702e127160b089c48d1b1944346441386b2104a4d7c00b135e05c24eac297089a27524edc6f50dd11c0e27a84130e061b9e38b86e693b300dc0c149d787561502348c4f50d221cc437f49d586b2105412a89d38dd21bd435749d182c20a5c4ddc4f5137609524e7c0350031190e34886430d5609524e6c0370221272e02f8120939300dc00c49c7934a1aaa4e2c29704a9270e38184f493831aa4341c72f0d0526fe4de89bb09e926f613682528cc71cbc33149bb8e061ab638b86ac9373035401e80c2936f011400c49b58e5e1b224d9c0f904d126c600589af8d061cbc31e49ad807a00624d5c6ff13531cc436a46478c8e269e38084f4934b1cc434849a382c2063a128c16304a1) (q (ReplayFast.packedGroup 6 0xc3c0f34c458ba6176c23985f498870e7c1b14c4188ea048261fc03f0382065261ec2c7021d30ee2ef8bf197e214c261cc39d06c9307e10a80430a3a307c53e4c3782c6057c45c4c3583d20c340f24c33841609140f24c31842e0792617c2e3028604d2616c3c7049615fc28e81c516bd30ae28e8574985311c45304c27842e0662612c2171535308e17281e69843148c0238c16983f066460ec1e518370cb460cc2c11809305e0cc82c103d20cb4603cc0703d1305626d815c982713540ae4c11842e14746068bed181f0cc40ae4c0d89be13842ba4c0b84260782604c1f903cd301e0f28c0584820c341a84c03842a010c600c51d03312ffe160835097fb06dc39984f703312fee0f881e497f30e1c1f84bf78dd610425fac1a303162c043474bf38b26107a5f8c6d90e1d2fbe291839497db085c0f44beb89b6055a5f4c5190c5a1742524c56f0aea29240cc46658112015432d866497cf16441334be5866213540998158951f090c54745bf934a26a41c185bf03192e560138b9497c70a041314be18b2209925efc0ed17bb08f40f24bdb88e617ca5ecc51115dd2f5e189830d06960d1415582b108bd28961678a248b9f136419c85cf0c752f5618d862297a7092c0764b77835614c45bb818c8a6f120423a85d48a6714dc2994bd18a6a15fa5e7c149179b00c40844bcb890217d25e4c50902f92f1e1dd85468237046c1de806c978b16245014bc383ca0cbc0f34bc1895a12cc2104bbf8136025c12180ea977b13ac0a584351777044408582c902412ee635689bc976f0b4c0f445c182c617025dac0770c992ece019809a94b3009c1b28a5902dd2ec61ef8380975f067c0c04bad83d6079239cc3db006a0f52364c6c906cd18a639c8628975703dc24c8136975303540364ba785ea079a364c15f0d911a460b08690974b06ac0c54ba3806e06025d0c6cf06c92e7e2c3850293fb03cc4fe4b9d804e0d8a5cdc04703352e664e18b978d5a09425cac36514b22d9a5c9c03113d92e4610081e4971f00c40a080ef02212e3607a82ef02752e2e01e8a5697131a0c4ee4b87807e0062069c04f01a52e1602383969707163c2814b81805601ba5bdc02d16f52dfe1ae850296072c0c2b146f580821bd25bec1a503152dee0dc817e96cb2d941294b7993de062a5bbc6510e212dd6148826b04c92cbe0cf8b2e96e7010458d45c38bbe170a5b8c07b0c9929961ae8a6496df01041cb4a65808229925b6c0f908452dae0788266963f2c7c2984b698242043a5b3c02702d92d964e9841296c71a144d2818c96c306e45afc03f03312d761b18a5b07010c560a68315021d2d6e25b830f02992d66255849e942716440788a1296af00ec1bc4b558b1e126407b842096a700dc0bf45c78bba171a5a8c44d07092d3e0dd8b290336060415f833505552d36148819a969714fc2da4b49852e06325a3c449168b109420f4b4384fe0ac25a0c5110a052be624c80f715f12cfe1ff857e94af0d7c52b4b3d862608e41a84b3b8a360e5259cc6150c1e12bc5894189852e062259bc4290b4d2cd614b82508b47177c2d14b338076143c593824906f22cc6202857e85c3164413d82e0965f09ac0c04af3852e06340cf8af303012ca628b8b28965b11341c14b2b87fe0e52594c1bb033128b65168628964f00ec2878a45049209140bf4287839a0a1c5314b25884a120c2094b23880e2a2a590c411163f0e6c2248396963b11241c24b1b8052006258cc4490872107a571c3bf15c52c5e1f28ae8936326c40b64b158c2a1834188862496270c5c3124b1187ca0ebc1ca42b181f2099a156c2b1068e0ab2587c437147d2c360d5818c9617141c1d58378961303cc21a8420960f142c21b837c8b7310e450b44e3859e17c21d2c3a50b72138a57ecafd08412c1623884628927123424984f096071c4c33d4b018d06290257fc437083e2bf6007837c95f703cc2114af98b1e108a57bc0d7012918fe31f836295eb1b641c24af384d60942578c039142d2bbe2c185050a052bb61df8a1695d700bc1d68a3e95d30e9c1ca4ae78a2a0eac1ca4ae580720dda520c1a314812b8e0178a1695c30fec1bc4adb8a2a2b6a56fc01f0c992b76393871c95b70eac1cb46fd8dfa0e0a56cc42506f92b5e2838035142e2b561bc846f15a712cc2784ad188e617c2567c35b0a0e140a566c02b00e12b2e136825095930e6c2128a3e958f171c296818c95770e6c55d8a3e958b0e741c14ac387420e0a560c1b902f52afe1c189e593ca104255ec6af04a12aee212841085c30b841334ab985820aaa30ec5830c2a184c319861d06a12ade14381b714c51cb6287872c956b101c0754ab38902043a558c28b03052abe0db82aa8c6318c42b64aad8a3a08440da819895570f4c1be4a8984d605ea53fc33702b929c61cf83829003200401088ba94930ffc124857e948706b4520c01f02d928d618d8624946708042bb8570943709b412889c1938205c24fac02302d91a061ad85830d0127561ae851b0e49272e21484108e6f050404d47318a1e00ec1be472f81ea099a396c03b03051c962c189f48d8f03bc363471d8b92105431384830c291c6e1ad8a7e8cfb0c0c33e4719858228d238bc35f14811c560b089d4822f11ac08b470b859a272a37dc02b15111bd60178a708dbf0b1c50d436786aa0d9a1b2c35506c9) (ReplayFast.packedGroup 6 0x2f524d9c59313652d5e2878b568563164c1584a87897a2a1a660c5bf0a6132fe21489e5965a11344f24cbd80420e8c1b24c61833606740db81b518c132ee16e827b04c532e618d84b50c45128e1ce8b9c8943128c27284a0996f161c2da46c185761b021a1c2fb056a0d0a65ac581140532ce4e3818c996300e451f4caf8a222b3a656c58b08b2108a655c0f104d12dae2c3828316d532a60e7817e8a8714142f18542960715345814ca784220d4216fc0f505be099a652c2dd03cd328e267845c8dfb0d5c1ce86fc994312c40a64c9f89b605622d6c2cb0b5a17d264ec24301d9326e03d800a993305840054c97872e0ff41cc45538aa6169a64ac02f06ed324e25683da99230e8c0d68a430a5e1be43424c8f8a1e10e43364b6f875a2dba621c02118852ffe177803704fe098413384f9153e079c0c08239066a07d45ff4c8d884a0442645c2ef03cd3226270863a985312b41bd84031851321e10c820d06a12aae01a8aaa990b03d413382bf04d1320e0b88aa304a532062168a1686f70d6c1bd4c7f805226b2364c3550d9131f62898ace8e070d643814c7b8a2a0eac283854498f31b8c37589a518ef1ac463a49f583da27d24f5c62d13d531d64d1825518e708045db4c7184d60b4c1294c6f8a3a085c2b84c6d8a360e42635c39b033e151a634c505168127be4f7816c938300044e0825298cf08740f44c658a32162c2814b038c322c0a625c505186f178c2a34bfd8b0e09925ebc26b02192cae16382bf03351fee1d185df06ca1fec2984ab183ea2ac2560c487082929261da804107291196038806b08e2102c278446188ca139c230489381420ca40a74891858208ec0c881da911f13840ae488986aa25aa209c4870825215e23b846f072d096e27c825b0305206e22f859317ad07ee0fd81fd06a11fee367870e8d671acc13847b9948a2cac2bf47b185160d423a6c4730bdd196632c80548e8f050409a474583360cd415f8b3c80071ee410b80028e8707dc0f346698e660d422fdc33f09c2056a001c00303d10f16212810e800f12bc31140038f7230dc001820b0426077c1e28351000e0c2c0c887a8878b30dc3dc81b71582014e142817a800719a43dc8c3702c617ec1a781b703ca07dc3a3800d0086011c01f80e50006215c447805305920b0c0c084f7032d014e0b1881b0f7230dc0db8053078a143c39940038f7230dc0db80030e86065a001c34f01ca30dc3dc8ab7036e19a40b182c5057e0b0c14f81810a1e0f14608874d0fe61fec3a280028e9b058c3a68889112622441d085df0f611d360b18053106d1d1e61b87b917fa17ea3a1c4f70e65000e1e2816300a6205c40a881b079e0e74001405381961d0c3a680530e8d17ee2fd81e4941f147452445fb8f7230dc0fa81f106a20cb450787b90a3a30dc0fa81f106a20ccc3348c4b09de17ea625c7b9186e07d40f88351065a07dc0dc817502e60bac09087b9033a004c0878b5b02111d4631185b68cd31ee461b85090376145c62585430cd2318c3a881e5179307c45e447518416077c3a84c6383ce07a40fa81f118c3084c1a847458ede1d12625cc370f7230cc3a88bc917d919a628b81bb0a120b2c162866903012f260fa8517037614240ef8b29032e00341968181057e0d423a8c1bb0a1207940f387511792084c15f8c4a927b07dc49e456987fe15a25aec2c506a1000e0018b5c98bf142462ec5131445316e2868a728ad315a45fd857e927b24f40f24c59873a0d8a2fdc57f0add17e62fc85fb0fa5182e269860b0c75315e19e833303d1315630886150b061892629c4dd18a30ce431d4c4f8ada31362ba823f0afd30a626784f108e211bc1bd474b899e30a23a2c74b01561d123b7c0a501461dba49ec21b03ce00cc0fb8a6d109624f40c14c4b86160d4249fc00d03ce07940bf8183126e0c2c49f4c498902048249ec30b12792fbe28d8570979f079c0f2893f865e24f611d8350926f060c163817e926b0a1401681cb0301220e1d18362909707dc0198a6d058e060a3dcc16302c2231a3dac46f08c5001e61b81f5000e2b045584789808e2fba3b2c0cb00a91d7e01681b90ec9064e021851d04460672003cc370f1230dc0fa81930a1e1424286800707be0d2c1a6816302c224f449d81e70ebe0c2c0ed87a9806e05ea3afcc37005a05840b1893503ea079c187830b06220b940bd893f0c321d7c42583cf07b21f023afcc3702c605844fb806716761ed41ce8936832730dc284850d06960d340b18161001a07d461a81e7061e0c2c18882e502f6064c49f81db127a186402d87930ed627dc624875e8f1f0a2c5e7476582fe0c4c0c047518376145c0bf8669801a066a17cc0470731045e0fa81e6800f30dc0fa82f9069a001c0b1800302c21d443c487b900fa00cc61a81e704020874187830b06220b9444180950136060c0bd878f127e0324203850d0a1e02bc075893d126a19a402580650c3226d43b287a90ed60d9c15b81168f7330dc3a881f50f721e1c3dec31103cd1ee661b81f507b2143c01d8ab08f13085c1ee4751986e07d41a681630f7a2b040c185090afe10141ff840d0f721e2404c87510106214a560c037186d1ef61458c3687bb07d40f243d987ba13b41ec47878f1e1ef43c385590f811f6e0168ac08f1f1e3c2ad85570f251e3e3c7855d0fb53126040884a988f))) (q (ReplayFast.packedGroup 6 0x327e00983ed18ce1ba410e80c70662327a6acc97f0a0a25f207fc0f101fe235a2fac2c50be926e606a8013137202fc0f484df066205624d8c1a513612cfe1228b3e952f0bb40f44a4589f22c522bec9eb189a15f452240ff952e03fc689c50f117d2a5e07f85071a26059447e8bb1119a06944e3c9c703d6363454b49c783ce07941698201137a271c5be4bb985a62ee2689c0ff1a1b142c47f40ff81fe238a648c4e702b930766868a09111e18525d8cd131af12a2654489950a0e25c2544c5050a1625ba1b1c8ff0a1a22fa07fc363004a20f41b185550042058c1ab800f03ee1d0c0f28bc305a6080460e80ff119a2a242a689031012308c6ac4363976214246c8816306c620f46c088fc86c72ec428483631b22058c0fb81e501e623f447d8c39043a1b446b08870983b07dc5e18c1d1ae12ec645f83630aa6156a1b1c3630a1a23fa1b1c3631b262ec46484d93804e00944244d81879e01e46c94c9186c623f41ce8d9102c632446c08848992336440b18d791922359c3678c59107932464268d9518b10d8e1b18bb18a0a23fa2adc0f311f50d8e47e83630aab009c45f43639b22058c2ad839d02c6365c36c86cf16e20d8c43888bf0aaa153c648821d10122ec44dc4d979b2e359c45f4d979a2623326cac6d11ac221c460e88cc8ab70d5c27a867b16e221c445f8c1d0ab606944664d93873a18fa6c8c0ef116531de3288c769b1f03c40014d8d8d0a1a244d286ad16fa31cc4de4d8b89be056258ec3df163936261e781ed0115361e31686149b0b06944f78b7c93c70f3c4f14d8380f2002a323c163090e0b642a6864719b135e627b80131af131d634a86af18e936061e780790c7d35fe122857e9afb085c5b04c59879e316261cc429187135ee03c864c9af3085c68181e5033209040ff4d7783b605ea6bacd17190d03fe0fb800f047a08ec4fb80ff02f535c600781f7190235c455a80ff029205ec6b9c1b706a135c602987b10fb5335666a86009adf068c6b6cb6302dd35ae03d864a8e0f15343834b7186ae2dc26b4c64d1acf0694345869519cf05b46738b7c9513003c30080750d62067c54482529acb03c445c4d1389ee004c68982171ac7067416081989ac30d5c64d4d5f81e2236a6aec0d50129356e0fb8cc718462f0c6acc35100a7072c0294b378c322cda6abc62d0add35560cf8b489aa70a7c0ce4d51852e1a5a6a2c4f7189d307627b8215153a26ac60e8a7c99071a343588c828aa710a413685529a3b003c0d18a411a8a01522b0cd1d0ac1353e2a7852e9a9b10f41de8c949a970e7c1c04d4985e2079a626c4f70c5a31344f54d478afe15c26a2c1eb019202626a1c21d03c9156e1ce8683136a1b0c5b384a30ab614ba6a0c2e706a134fe0fc8ca49a7b18142e94d3b89ca13ac22e4d3989a22d6269bc141021534d627d8b729a6713b42598bbe9a6313e417382691a5f0cd40f44d2d85ba0c4c0f34ab5812a2ad404d4d2b8026003c1da807098830b246204d29827a04aa693c65f0d1534960e181969a470a940cb4d21880e0f5268fc1710ac63476382868699b318642ff4aa5954a0e02364c20f06a1154e01386c919b2154a4e9c9d30821346e19a8b3c94b30e7c52c4d198db60e0a68bc031029207e404a4d1587aa2efa689c01309ee340c10b8cc7033a28ec0f44d1189f213dc2278857083d1836316860c9a1f13dc0ae888f067615d2686c4d502ad342e19d815c9a1308f40754d0784aa067c1488196972f05bc5cb86889a0b12bc30f4d03842e30d2680c1e519ff07cc1a84cf981f233e250ac217142933f610b89fe969b2d340b74cfb89f213dc2eb85d308ea136422e4b4d833e2d341284cf9854a09920e2c1c500e133de16785f499eb057c300868d03462904673807499e703e41324cf19346080454d453589ee14d2677c26d166914d61d8853509e2134c2b64a5b86ca296c5964ced85e20ac2675c1e50402062a674c1a31482062c673c1eb172132fe1ce8cbe99cb12ac2784ce38bba2fa2670c6830d5226f25aeca0118462d745f44cdf80820ed41cb4cdd88b2107a397c2ef0e5d336e0798a688aa7154c1b346c9804e057c1aa89c30c021b24384868d0b4e15740b84c219842180266cc0270aaa15440b88b370e121a2266bc20116f922962a688a499ab194453386cd98e6268a2a9c6d10d9a1a34384855302e1334e212865499a3079c667cbc305ed308e0fc8c22999b09b416c848716c9332e0908a0b08ea0e42508c10914220442664c6eb0825331e0f98cc5841e07925ccc4af14691fee01087fa937f058c5cc4665803a199231fc3550c7d0d0e0af89be863f0c7c1a14c9982c6326a364c0270d9130a61ad8c28977b00c45de4adf82be2b7a610c35719312ffe07a8bfe823700e408d4bdf993a2f7a50acc2114292f1e2838bc69903082c5fd4c2d881a30b25d4c02917512bfe2858afe8a87144c2a149ab808626aa5b6c50b0072111451f41d98b262db20ebc1d9069e075a60fc3bb1901096e007825a8e6f00c439b4193983e064a500c58914012fa62c48be897c7161c5f14bd188122f42615c21718552d0e2c98b429623146c58845ad88f216b217cc52305f1292628a8a4899130cfc644488f867e223a5c2c523170922261ab8888944b11f45124bcb85a22f2a5e9c40d17a52fce07c8bf28c170ccc3054cc38972) (q (ReplayFast.packedGroup 6 0x17ba318c5830b6e16bc23e82cb0be5100628d83e90c6102d604b8401016a2efa63bc585086e107a62ccc59147d2ace55985b498b30df43a5842095ab2b5451f4b9f8a0a2e7a5b2c26b16c930a61468a628c8f0d64323425f89fa097a600c02518b12fde1ab864c8ebf00fc3af43b18a2a0ec2111c51b0445071601f81c4977b30a43984baf81e62ef2558c03715612ea61af8b828ca714743294053806e014a5d0c58b19f12d3e01e8ba895ff161457f4b218a2a337a037c02901aa00f40374af385920a3a1e2c11507892ae60218019043f13fc10f49b786ba26da4f2c2171801087e54e89ab14fa087c1968ab88ad315a42b747b984921ee24e9c5cf141d2746532882a937330cc2bf421f8a42010c10a8d53043d23de28d8a20908306945b1483f83d620de16981e08e8b14243a2480d824213ac0a64703805a060210fc9ab042a087c60346e585520b042a446b7839e292a225c047139100060008da2852b1444506412981e22352000c12908961b9438185bb049a00045d88017119a2d3c47e86b708520a52381c44b0dca04a422688cd117e147401380010bee2ec400b85031b5610a45908bf6852b0a5447f41298dca0a5c2258001002e04a463b84290db62cb41ce88ff17b223f2372c0011762368235bc39d13c919f636b86db0d5a19e63288af28527113414945ff88522afa2e0c28d0b6d112e2a988ee884f005c5ec42958a3a2882149c29308221b8c37589a50d622cd4127c26b049e2eba149c44d13a62712139c46f0bad087e153821f033900060008d90829f11342084129889a0a5c63c4123873a2e846b340019206048c07889d10a9a000437280f10252000c5d883551aca13d46bc893d106d04a60018027090e005c1aa8d7b1b6a270c37f86011abe1b9c4d2868d158211343928da714f217aa000c001024603c44e840018a9a0004078883f05b2121c0018bb106aa170447b88d08003153440686e501e220fc2cb800305b2121c1aa80010c961c0c4e18a671ad601e421386790d5a1b9c39a8293052a094c56085ff0cfa112c182812904e6053c33f86b6901b153401386e5090e0b6438a80f1107e048c0018bb106aa192c38189c309ea1bfc3008d6b00f2109435687350cbe1b3c4d2868d1ab6094c2ff858104d6185c43c85b30e4a24242f68027108226e468e880c999b0d540128d82907f121c41f854d01e2371a41fc0f11186153441f48c3999a23fa41fc00317620d5446184f51af224f441f4d1d873e310c1e68d1c937303546ba89b89b8f000c6da47458a2e1d1247bc5811b921c0a372c12301e22744372855311a91b962a98bb1002e0d5447b82d9090e10a420986e513f633662a68cd891ef23dc65a88f493a3004c68182170a3a07a46e3819c91ef0b6447b88cb0a9a27426e4c4251386356e35687351ab6094a5a7c517169d356e6ad85fe9b8f0cb417b4dc58ca21c926e1c487130537064d286830e4936fe03b88529b7b0b8c0f34c37833e30da6ddc24701d536e60f586438c86079a6bcc3551af11b3636689c49b6f005c5104669956219a25a7c013001e2d3a5a6c07b11392c861368b4c825710a45904001804e0094000816306aa269c4e18a671b6a1c0c33b86ad0526109c095867d04a533362148ccc9b6b10a43814db38852104a6d8c6cf197936be28f801714452d8e5b1816c8ac315840b64dad9a9227fc673c1eb04023612392c1a519cd17ae07888d88aa7368c2ad851b1b2217ac3928bb1002e0d546d482970aa61c1c2818dab91fe160c4814da9942a23322f5cda912010ec61d885eb0a8136a63928bb1002e147c28185810aa623fa5a6c6b10d1a004c5a64da781e223726bdc0f1118d35e60128d7a98f331e420847258a36156c39288bf142a2ec4009835501de03c449e8131121e000c49c884d110a00941e789e1193235e421486eb0736252c1cb89d508922b044a74a73921e03d449c473f8b0229ca32bc62b029e195c39f4a738bc616d2392cd91117e156c3928a731b4b15344814a7386aa2ec43928da3002e240c16c89d1120236942148a7311fd1c9600b872511fe10a46d2c161176224f44f1883c9b4703c446b4da1802e34ae5e289008ac70f3c2b149e3804a278a66ac16119a903ee0e78a4b01f634aa6cfc5e3030636762da8cb9997216c26cdc351190e2dee17581e08ebf1d7c5b081b916f6066c0c08239066a2cac1a84b2987da29223a2cb29037606043a2817e975f2ebc0c64d9996562cf26b8c5b70b5e0b2c5ed4d6982c235aa12fc01304be096c0fa8c609ab7185c6ad45c78b8e16d26adc26b0b6d35160f581e0976303fc47780f11762235a64fc1eb174d22be07780f1115d2ec66c8855b176205941b183550c8e327c0128021001e240c41e8d5b1011327e2ad8bb102ca0d8c21483551ae2326464f4bb18ab6058c45f8d6911fe35145d888cc9ad3009c6cc4d45804e0d5428288fd1ad2327e098887093c70d544f14c4d9a8a313426c845e826304c464f4d81804e36021f3c3eb07ce13c2060c4db018136060af8d809b3310a46b8826d1905365e03c88329b2b1a540c649e186aa0f3c03b89e09b1b0c6c3074d8186aa192a6b4c07b1ad135e603d863e98070d544f0422387da088c60180c300ce0e52098c01318ce08741f68131018d190e0f282d30c8535c627b80130dd61b44590cb2106c9) (ReplayFast.packedGroup 6 0x3340b181af99020d420c8c00305ce0b7414e8c8717f60d420bac0bf1b16030a0b1c08100060b9c15780cd80060bc40b1879902ea0cac19480cc82eb0204160877d02c61e6411382c50fa20acc00182570f3e0bc4026809d02c2080c0ba869f0fa61afc54383030ed1058e04082c10006095c068815d83be1ea2068c04d043a000c040819104ae1e7c17382dd009a02740ae829d06a20794112815f02c2301412182450efa1d5c3e782b909960fe40d780d10ce21a6a0aec799000602040c882570f3e0b9c0ae804d013a057c0b0891d055e057c0b1816105660b1416087d10efa089c10386a30d321ad40d885df04e10646633804c82e70bec33f415d83260132040c04d03260584040815f116d04962c98cf2819f0b9c0f44081800609fc04040cd824a1dc2040c7a70102033c35180cc819f1e9c04086b902ba033a092cc890fa9033e3d3808302c61e7c15a86b500060b9c116815f06a207c40b9878a819b013404e8161043a08243cc4081809a0c9c10e8798809b000c067804d010209ec1164081819e000c13f804d0102020e0f780028103013406780830102000c17381df06a209d406681b70102000c1738351019e013404181df04ea033416787d105e227643cf800302c213e4286850f04ca18845d887d30b36250a066c17d02f613e40078264809b033c04180810006058419a823306a20a6c13a82c505860b043cf87d10ec61df406687ab05e2077c0be817b0a1a00cc016862101ca1f4c3ab859b009a204a066c08101060cd400180cf04660d440c8877104ea0b0c3b1879f019a058c17d83230d82049435d82da84670b7408b422d85ba07d465d825b04c108ae001826304be0982092c083066a033c066808100060d441598275058a0b043cf87d102ea1f4c09282f103be05f42868620824b1dc40018b8d0f561d0c0928769040b12f40a64191866a000c5ff815482eb057c0b183050b361aca0b9c30104dd033e0d9821701050336041821b019e1d5c119877d010608bc3c581df02e605d43d580810006057c0b086df06a20c640fc8769040a09840c8887f019a211a102c00302be03d40aa8771024a21ec066884282eb000c16382c103dd05ce04180cf0eae08bc3c581df046e1f3c119877d01021d04001817302ee0ac40ba82c1059e07343d387d10afe159c67c84e909de1f5422f85bd099105d60678757045e1e2c0fa80830102086c1a840cf81021d0400180cf0f9e08c411a878b0efa08140ba81f701ca016c4f642058106077c00181b30322084c36f81ef81e209820d9c15f02c222da067c0830102057c0b0840d01d2033c10b87431231033e1e380030102020c0af816105ba0b9c0ef83510f1608b43be81c1039622da041c799010608ac11487cf03de1d5a041c799040a0204001815f02c2020c3ab824b0ee2028410186a30d321ae406782dd05ce0d44159815d0f4e0b04161877d0ec601340d7415d8566058c0b08298819f1e640b0820501061d5c12587710142080c35086bb0d3e02040ae81630f5606cc3b482b7150e1f4c17f86bf0566033c1a842b786320782067c1630f320814125877102c2020c3ab80a104061a8435d87ab03661da4352869f02ba033c3d387ab150e1f4c17f831f0d7e1e7c15b81010ec5033e3d58799040a020c3ab824b0ee202840018b8d02ba058419c82a10faa21f44438125019e17e2125c1e900060bbc504420580060cac19083290faa1eac3b882ef0bf5020e3cc8161010608120f7c08102ba1d04001815f02c2103461680e90afe144461a81e5173e07dc48d8621123e18643e9415d93fe000a041c00313fe02040f2808301d2024404781f703f21eec3b481ef0f9e0574107c2ef01ea04e20f7c15f02c230b448c415d8d3e1a8435d800302c6155c3e986210c4613940ab877102ba35043d581b3824a0bf416d415d80060acc13c86bf06061e7a041c4ed080e10343dd87cf0aae2f543e9408180060d24112834d041e02043ab824b0486091c315877d010605543b84083800618ac3c5879902be058419482050d42020c34e807d03de352418483070fa6033e543876881071f3c3c5815f0d421a7c34e80830ed20c1c35f81ef05720af404285590f3e1f443dd87d30b522862041c14d097612f43c34081841e1e641a6822500060584067877d048209243c5862b0f9e0f8c3b880a10652080c353867114f601f404080830ed21eec25d814c819f083c1a48003036605540ae888f0c561f540f980ce83670d3c265819f041e1e64112815f02c21dc4050832904061a9c35186710d321af443f87f901a206cc0d78b5f07ee149415e85210f5a28ac3e844cb809a132c3b146bd841e1e640b0877101423204435467f85721afa265c04b00a2282c3d644bf84fe05ea1f1c34902a9033e1a6800309ca12fc26f84db0f8607643e6867f029a1da4067820f0f31033e1fa822502be0584052832b040a1a9c35286710d7a1cf406783e309960204226878b03e2220233fc003041e2a7a315c2ef03c113263e6867f0992058446844c98006058410b8c110f321dc411483290142132410386a517da1cf431587d509ba337a33fc7cd02c21f0c262894d042e30443cc876f0ee208a410386a70cfe224a67cc58d1405337e17382f10c7531e62c28013083e00342858c588bdf1614210423f866a08fc1a8447d88fa)))) (q (q (ReplayFast.packedGroup 6 0x1aee55d8b2c8d3b06ac34e46b9850633b235ac02309951ace1cd837a8d4f164417882688d4b0bc44d946a3843a2a6a0b5c1a502d51a860068a3e8d3f268c4f483828d3b0d5c0c589a5086519261ac86488d3726a418f4699804e05ba324c649082919061ab86408cff0c2455e437386e6108233dc01f034619c6119816e8c9f10a452c464d8756285a325c01d0611192600586ea8c8b01ec18446418016346231fc5df16ed18f65498727065518361c0800b0db508ce184868a8007000c119460180062ed2101c003040517e60018ccc8bdf000c6bc45bd800630822d4c00313c5166e0018db48acf000c4f04557800626c227ac0031935132e00189ae8993000c5b844bf8006358225ec00317ed122e00186fc88f7000c581445f8006192a219c0030c811036001863c87f3000c32243e3800619221e2c0030c010cae00189c2864f000c33d43238006269a190c00309e90c7e00186fe8613000c326400b8006002a182c0030da90c0e2c4860c8603000c31f42ff8006300a17ec43d088213c217dc58d04c909ee16782758482076a0cdc1b704ea09ec0c084f709f2066c009826485b7135c22f42bd888a142c65b42b98a42348a15bc5f317b611e420f42b58e121c32159c19b0476067214cc621000e08ac311428188ea11ec20f427b801a003c0cd84fd04c906ee0dd8a4a81db091c07642718a1232a2137c9f10c75098e48b8dc312f5097e32786ef0915096e01f82a884b308ec03542578a1e05fa047c319011e095c276814c84af023c545424b897a189211cc1f703c108d60f881c702fd08ce5da8d94845b095c07c8a99046d08ae21985ee84230b0c090420b857e28ea101c3590c9907be15f8d491a3627fa0e1c723134a26a42268297158e2cb20dfc29d04ee09920d9c65f0d9e015c1e28364835f042408784b7029904c60988018832311346a8417d8b0e099a0b0c4ab09a613c20afc01f03462de40b74117842206fc0cb409984361b22042c913010725b42438974809b0bc45094003809a020c00182f1032206ca026c04d0006020c2c882f1010a084c1058351053632aa026c00301061644026848305e2080c3094085800627fc041c04d0006057c0418085013206bc0be812513660b9c0e18161022d070e28e809882fb000c0af804d010602140d78593090603e421185cf01320a94150829b046e11bc0e18c2b02fa135c1a882dd1036078a0bec51d02f9070e04c800305420a6c105835105ba057c0268083010a081c0d7c90d1266121c495417d986615ba0b0c2170131045e0cb86df03c9026604181b2810b01342418003171a026408b8085066e058459e8c8a82c32a7c0014117800609dc04cc00301ea0bbc026848302722e34041815f02c2098419b8a9f03ce08e418c835105362462041c00317fe020c0018275022e026416087a88133020c04c800304ea01340b081250495045e041834b013209640fb814d000609d40268161049603e409282c3006e0422067c03b149902660d781ee8107000c04180cf01320b7417383511902188c02684830006058425a817c8133020c04c811682fb08dc1254117822e1882067cbff0005020e0018bff0105021600180f5009a120c5c682ef04c22a7c0f3833b1679020e042800303ce07a408b81f101060d42042c0cf010a0134001816105ba0b9c1a88c81049603e4001827f00060b9c16e835103e2070c27c8bcf02f9070e00182e705ba0d44640804d09060584132824b0846115c15740cf8006026416e82e7038502660f4850d00060a042c38099019e099c08b800f01c70d440f88182819f000c04c82dd03be0d4411d822a81330b9c19a8be2810b000c04281f103ea0d44173809901070cd413f80828133033c0014085800608cc042800319020d441738c0a810b0134241800302c208d4125859301f2108c11b825908de13c40428407013227dc1ec803b0a1e000c0b0804d049603e41af893f00310266001814d045a09fc5a1812505ce294411d8c06810b09640b0804d0496000c042814d006609fc5a18099024a038c528408582c22ecc042894e84b3000c026848302c2092c2c98b08810b058442686190109092e4a3894f090e243a11bc59301f2108211ac1611295070e1a881f1179e08aa042c76b0f8202143c941b18962127a0aec4ad093d01360e1800303620bc417382dd05de0134250823506a209d409282c102ba000c0d882e705ba08d41a8804d05de0bc425081c304ea049416180f903ca07dc6508109006e070a11ac1c303e23312116c033097d08ae140850d02f9070e0e181b2844f14642b841c38386000c0d882e7009a182c10b851d0b1a0a940cb819d0026301c16382648387085c00181b105ce0b74615851d0ade0ffc61983510536065c0e1857e844b077c06841af80060b9c16e8c8106a20a6c00182e705ba32041a881b704ea06bc27b84fd04ca003c0c041af80060b9c16e8c61001a06bc27c8259127e06040ef81b7180d06be00182dd18c2004c173826504ea06ba104c4d3185506c60f48bed0361081e69682b0836306c40d94203863632920f7c00304ea0a6c11541b19b1e000c0d8826104ce13e438c8ba2836309fc00141919426000a0b1c243011e07fa068c5750ae614442bf40cd81ea04d419b8268810313ac231404d809a319c0688081009a000c16e82e70322) (q (ReplayFast.packedGroup 6 0x29262c58a48942712b450947c188ee1f022dec193182109161228bd08a6b0d5c2de43af875e14d2334cc810cd1102e2eb84d90ba5019e20580671b7530de009800f162714545894c338bb6174c69d89b309b611cc2784c178026194c10b8c16985b07b45204c2989ae13642ba4c2189ae13642b64c1987fe15d2423c46f108d305622984f0981730f42324c05921e28420adc477021d04ce26a83310266056a601c61309a6183a0eec24103b92ff625684cf09e12fee25684d109392fde28f845907212f762118ba1892a13c20e7c3bf15c61adc0e78bdc833b2e84152852103392f8e267846309d6127a352c6a503de33b219fc2ef153e0cfc0f342a7891e10d420e429f854e0a7c1a8486b90d6107a5c5c02b17152f76081807283f70d440fd81c7838e05ea5eac28d13992f3e07a858d0f152f360228b3a96bf0bbc1304481807a03540ba4379890203b420583788ff709142a14541828202521d8c5150756141c2a083b10bca11e43fd4b2b8c360f6a318cbd90c612c4e1d58b5e8c530d5c22f436786be3192082c35f020a0bd454d8019027602ec266408b8cc626d40458367027a3232266c33b18290c965b6803906ee12e458984cd143102ae19480aa82e70c9431481728c0f181c00349b389d213bc22e4757806a1d5a0cec19d13650ace1ab832084f70a3436e89d904f616d20e2c4f903890676159819d1656095a5dac5070f252ece0a08bcc8847108c2108ba388aa10c42784b9f81e200e4287827f13da09925cdc58516fd2e36398837b08060f6a2e0c5850b812dfe285879296f313dc27e85b496ef00942b34b71976213e448bc39d122e2b125afc507072e0e543b589ff8a0e27fa16dc39705b60e525aac5930f252c362c7879286e7142c21b858506ea0dcc51f4b0389b6303a570ca3f09f219521f2c3e907c908160208b6f040a0e5256bc0390882043a568c5130a0a30da567c4b7088d2b1e1418bfc957b0d744134abb84fe28e2552c19b04fe099c1328a111902294254ccbcb19f52a2e1968337026929ee12b833b026908861108a0f06720672225c35d08951e7e1ce879e94eb008401287f094df14840db829f032d29661ce8b2c949b163c1af8b4083370a6c0cd4a3189de28c23c3c5910f0d2926007800d1477147c22c8423083e28ae1cc8c9709a212ac42b84f084170c2c1054a1389a20fec2784a0983e2315c1a8423b84760d3c1a48c0693ff135c56a49f98a0e00bc5908ae314ea292423784b309ae1dac27847718756145428384590b160e5c1c8800d002619343b8842293e3195427e839893db0cb40c18c19030109ce23c827281fb0d6c1df802f15c603f45c349e38a32355a39ac54d06561cd466c478785e2099c3c382688d671094359420589ae247a097c5870a1616d42db835b00722db4078810f02fa04441688311040a1f0c09749e1879e310a3c3c2bf0f0e07a2071c0371562038a32bc6570315276601b8c2881cb091c07249d7852e2c322d1c28d0dba160466185b6860712e418142b58bbe168c15a853093a7026454d49c3859a076a4d8c7330f572ac43d54937926e26be04c81e4934f0e845528a42929f349c02a4943974e339c54d491f80720de451f83fb05f90f06038806b08160f0248ec3a30c7d246e09b8c0f027124666d88d668c7f0a5c31f491788922d141b2410596aa126417a81050271244e0f381e505d60b8c653490f869a0d3c147490d834a1a6205ac00d016922de21784f09127036404b4887891e2c222d2c5a50dee0c9a440c43919b907160e2842290ff240422c88ee90fb10ec5aa4315862a042a43dc21713a6194a435cc410215211e23a810a8caf029402a40b5828202d219fc0f504ce321459e42f38b220bcc0f7872e82b30cfc0ac44cd863a044202ec40b00ba03aa1fec471070e0ff2055c4cd0156195a0eac2cd03a90c6e18d86209087142c2c28afc90370cf431d481386ee0dd400784f908411fee283864d13ae31ec00682cf15a22b6a3fcc51b16fd1f5623884f087ef0d7c269849a81a70fdc06947d3859e0d423e8c30d0f9f0bb41a847cd8b0a10ec32a47bd8776285a18dc31b0f7913861688c4882b313840ac47c380c2282a3e0c4b30e1b100c2784481880e1c32236c48105a217c215dc50b06e9034e23682bb01a50cbe2c584570845095e185832f06a1066601d80470a4606645cd80cf04ae0cd46cc47bb83e22f3c0bd4123804e048a3d6c42d09e11eae640835105d6318a1fec3fd07911a6e1ab869b165911fe009800d085a11fc14084f9147d1ea621b8c788f4f23fc45f826d11ad1e7e34d838087cb0f942784799861a04e23c9c0f3007210e439e478b95221cbc1778a9f04ee1e1e68d81e68efb148c17c8c9709a213c23b8c4d1095610b41f384f1148e2b8235dc0ff0a05070622680ff001e1aac35789a913b61aea0dec1bd03820d423b7c5891b0d1dae1fd83b706f11da626b837907f62b523b1c41f1a72108a3abc50706f20f4456b474186960b1c0d7473d98b2107a008c0110a051c660d587fa838b13dc1cc84d1192e107c6888ce481fb03f40e2470d8122327237fc367136a0c9a074c0e915162f7237ec51513f11bbe28f85d08dbf145456746d586b629ba1b9c00f06e509c601682708d9303bc53246c18b2610ec14185b68d7f153419046bd937601ca182c3df0609) (ReplayFast.packedGroup 6 0x218220bc45b182908461088b090e410846390858f0aba2dfc1088b14862b34a4088421186ae1c841aa896b082e2ef44938b7f12fe10642c78353000a1efc39e850712fa08440f581e70d4a0b4c4ab826d0bd6094c41386ab0d522e1c4d286830e4a2512108c72106ae0d544b584190b1e105c5bf8bbd0f7e1cf4283897d124e25fc2ae8005042226043a685df0f921e4451a860f0fba0b4c2cf81710d120bc435689bd12ad08463908357042221741aa896b0832163c20b87bf0e7a141c22884930eca2a0c2be42118e420d5c1aa896b0832163c20b8b7f09322ef43df873d0a0e25f427b8353124e133c2ae800500fa07b418a82811796118c2e98291042221045c389448f7f0d5c1aa803912d51c861ab835912f5180e1dc84f08abb0d641ab855d12f5170e00780ff147d15762c7862d0c4e2dfc1aa8357000a11244b5897f130232ec283850f12fa1d3449385df0b861c84341843913fa1f2430187dd0b3e05c40b785590aba06943ec87bf128a10144dc4cbb86ae0d54586896a996f0cf40f44cb387560dca655c031136d2dfe5cc858316fe32a61aa88e297330d541ac8357173225ec28d86808ac3001427981ed034a1582577c51515dd2c262c7848d1611329e1ac885f1052032c44e4ca586ae0d5421c896a992f303c0f4425f894a097a63cc50f161931ce4478c3298a7162c3c9477d8a4232b422c877d083d08ce00f8232989b0eb45b6481f8a9a207a2e6c5cd18a12efe0888bbf02151ee629e87b897f309a4185826494672e945198bf88797139c26783cb072131262698c4e9037313c40d863b0ae20d245984bfb804a0c025fcc1ab0a5d2efe1648cca8d33068c34c4bb18a3232220dac1b51ae523c647a842911e105f6141817c8fa709043e94b9986b225b212bc20d04322cf412b81e696770b7459d4b9189ee15bc2b884dd0c752cee18981e29023010440840db86a2321c06d41c7805a07c40e340db807a036c0ba42b788760ada591c2dd06a11f6e07f84f909ee2d8413f87db03be099a552c03715491df6023877c94e709ac015811094a70d5419383c50d06194434c8a45831a09ac1488124938f36e4420493b8056221249cc02d170d244607f8018902303fc40848c781fe2992303c4490f990ade07f84f9084214141338607056d04be141812e915f0e7c2ff42b9889a0acc4ed8ac0854b0a9415c8cf9002a194a17dc5cf115d0ae610b80ff09f20a9415c82fb04d20b1c1738c06915f314c1cc42df84fa0b7a442c4fb007a19ca408c4590389172e0138534867f1a2c34a8ce8846708cc52042c581fe13e4698833e856f03e42c9841f024a16cc16285cb056d1d9601a83d106ed1cee2038bfc8e6b0d74529472380ca0b3407584ef024102460488b228d9b0b04163812481cf101c073464588e211722f5cce1189115ae07f84f905860b2413244538a1a1cea05ac0b514d50c0e1d1876483bb077413242db85ce06fc1a8422f852e31d2094c2970d9903fe07f8d131761046e1d4844f072d03fe08d80ff138e04a20a5c4eb08ea2d3c38d411b81e62ec4283850b138e2f44078811b01de325c4af8961127224444b18967034a2e442a68c730e69046e5d8850b09f2004c08d80f715362e9c17a8a730ad62e6208dc0f3138e03c40098c9717622c5c007801702622f4428384f714e60fa408d839716de0dac51e814b177e08bc2f589c705b5052e5d88507138e325c0a5822f0bd60b6e45788c70c8a21b2117c01f00461fca03fc07f045e152a08dc01317622c5c53983e905fa003c00b813109ee2fe41bb8bfb02360b6c18184f08237004c5d88a73001e2c5c07883e905fa005c0988bf906ee2fec22489c7192e2f44285850709d6114c23a871b148a189c2b581e503d60434048826b02361c8c49d8811110a31e2391c9c71762142c283880314821a143918da70bd6170c46d4a73962e141c27b839916760ea46264885910a01ec53946458c8a359a650c475169d325e1ac895e9723121c4b349c797a2325c46681a5138e2e42639cc7300e9326e1e983768d6b01e435a4c979762141c47e4c8d84060d641904b998c2a2e643074b919a1a2ec218ec9a517222df2125c31d0495315e14b8c5697632ec44714c85803e201263ccb5d15be1a2a630c68d1b89316614b81a518af32cc5654c41852e310235ac1ed0d690436087810d01de1c02435c86b02210c061e78077060131261368b5c963f177c58f8a9298870e840d586f91981310600f8d6e987b12b4542849e95db0f641ed857f09662bb25fcc4d717f1215e0f48c23190d1df625588570ef9305e2f185050a26150c2a38409078516e601c85b897670a2437d4b5d835a007c0b74a7b869229ea559c4af0c4918361ab860c941310fc559410589320412110c51d044127fe0fa8a088b4714342d147bb869e1eea098c04502611e2e6638b5c8c970d5c325476b8ed627fa102c3ad040904be222812e8efb011c3be42e981de1e2a066c2e9019919a601b866883bb0b1c0ee42a781de0a9a55dc0f115752d7e0778bb28a8300c42a040f581ea2d7a421c43710852a4607a8a908d77005c35d476b8a0e1daa608c02706c92c5e28d8b16837f03c40df42bd85060af20aec4d102b9045e28b8116846b00b411a475f805a1d7a39fc5050e7d088e021822297a3147460b4bcd87da2f32303c3110c0d))) (q (ReplayFast.packedGroup 6 0xda41b5836d08e22bac1c58387014611542db84f0814701b41b4836b15d60e6c027821106b2028c20b84b9105226344c980dd0f0a168c30c898e81bb06b40d5892b0332251a051c0a300da0e1c1c58211014b2a1440d40a380da0e1c1c5847107a613c426c8c4e80db01b423780a317461662051c06d06b20d5c652897a80db2bc403385c306f60f3403687890146324c54280a5084213f427c8395001a2b52052c359000a24ac4c6894710be15840f685771b0a08045f740a380da170c1088359006a0f4c51f84f90146108447d40a3899e126c2278bfc80db170c1ac835712f601b401a8a3f09f2142c21084b508a22ff2036c35706b225ec1ed8c93178208ac2c584b480cf2db4033835706b225ec1c7821113260dec49584d70b86013c4c7861900da13c430f8473178e1e143db87dd0a5a2632036c3cd06b2001427984bb07a6217c0f68d1f04d600e4088406789ae170c0368067178101b626b84f1089e114439c876b147e142c25a406789f2247a027c35511c60c942cc8211009e13ac277847108de113c03380350e720aec07240678b32013c227845108de11c43de8756809f16640338431014632c403680670b32013c218838b070e17ac2cc8067086219b4051c04f0b32019c21884ed00da13dc27c80ff084612c4051838706de2efa051c06701fe166427c8bc108622b92027c59900ce10c427684e500da0c9410883571306209c23180a30b1603b462980ff0a16141c210897f014a0f246828619009d019e03680670b320d5c26680dd11dd03961ab885d171a249c0f689830c3e25fc30c8795048207fc18980f30072043a06ec455008a0f9c2788ae715d20e9c291837b03ad030607288fe80db0c94033806d018200bc238846f02950306033832500da16640608431174613c422b819c818303042cc82b507fa0672036c02f007a0ee406e806c87fb00bc033859906a6314c07f89ac833b00bc39e40c180ce00f41928599169e06743ba80d508e2118c26b80c0864b166423a82cd07fa1674090819d0eea01a42dc83248b3b0ff4166847500ce16641088121087200e40348a3f06ee13e44428c3d13f90ff6166847500ce222409080691799019e1aa88e30b3210e4033404f8ece013c3db438d842220c430c882f0e9a1c8441540e58c32240a033c59901ca11542278067056a0e341d583fd074e0e2c278859d0bd70db42dbc4bb01e62efa2cec0e5071a0eac2cc8455089e0e9c278838b00ce0ad41fe866d09f203fc1b78421095f12c45df447d8a1616146b884b9095e210a1c6c0e50b32019c01c838c877f266430c8994871b170c1bd82b5142e28fc1bb81d709f22f043c483fb0e350ad601783ad0aba2bac2e183770e3613e45e040e5871a019c2cc819f04220d5c4c084cd01ca00bc571897d08fa16744bf84b5073601a41df82b5150e2f5a2cec50b160e28fc5428b0488fb0d5c10889830c2e18644bf850b0b0a35c2072c4cd06ae019c42e88970422260c2cc882701ca032c23e87610c322e6c4bf447d8b3208445cd80a50c3e13e425c866c877f0d5c4bf8981077e11f43bb44cd887216621c6c59908720d5c033859908b22174108898308a2162c2668ae3071a25fc67b861918a603fc2878421124e34140f687dd0f961e542ce824103fe0c4c3d144cd86ae019c2cc845910ba225c2c58211104e039406580a5071b142c62940a586ae260c4bf86190ec2341430f84b9084203fc57e40678b3208441aa8357071a116422b8451130625ac44b85b712fe18640ce8ca5014613b430f8066814713c42f587830a0e0f22033c7cb0eca0edc1fe8067144a1f1c3b080a3014a13343ce419d86ae166422c821108ae11441aa896b08720d5c4c1835512d616dc4bf86190b16067c00284f315c633dc38684f701fe143c2108927090634143e587dd0b3a05bc34389fb0bfa189c2e982911ada2e5c4a28957007e0672386c0350bd6180c51f45b7806a142c21b8b070bd61c3451f438d8b3216dc1c6802919521dd439e47778e4225f239ec357130208444c185990eee11c41df846312fa13942678a8108fa1cf23bbc5990eee142c58747778b3216e425a4775889e11541d6878309e210e43b2438d8b320d541ab882710460e343bd45b78b32012c2db87750eee1dec6544783806a10c464d477b889e115421c8baf0eca13c23bbc5990b6e1dd41aa88e3071b0e3422a844f06a600d41d384f1122217aa3bac04b0b3208441aa8357130625ac4c0897d006a1d5c23883c909da0f44583874d0e7b25fc30f873c8eaf0c942cc44b586ae25f44c0835512d608444c1874d12fe18642ef87dd1a0a187c25a84b910250c961ab897d13020d544b58211130610e40798b6d064a1d344bf873d8c321c862ef87dc8b6f16dc36fc35711dd17ae2188aaa8b6f0d542cc845511c60eac3ab45a38b0212e42d785b70bba09ac29887110d1a2d742d1892a842308442ccc35911f508461aa88e316fe084422c844f08aa2c2427885990afa0d4c2c7851b0a060e9c2ae86df162e143c3a6800d03ae0ddc202859f91fa14a629487d90f6614ac3c145298a521dec29387808a5314b429487ae8b330d540238b1711c515f61aa843911c5028e2be80a30eba16643b0457d8eea16643bb445b874e28fc1ba800d08b515761d3804115d6325427b845b87f62ba220cc92d03da) (q (ReplayFast.packedGroup 6 0xd607c8593006a10e44fe8bc117e6115424f43758b0e32ba0aec3ab0a0e1ea421b8cb315ce05741ba43b183560e1a1d6cc7b14aa0ec42714395805e0d6c0208b6f075a0e5448887688863001433d43e7800a0f1434681a3003e0f9c5ba816e8857001467a442184da3102194c50716190aee19482ba87fb2f8c5f94343800a0d0a0f7c1ef002e28320f7c59105e207bc13343eb834a0e1a1f3c1a3070d0e4e1c9872c80d30a3436e8b6d00d20e4a1ebc00508f618641e68ad90b4d0f4e2c68b9f15750f2e5db825287930d6c53c43bf888a0a0c087438f8076143c33e838e875311341d08c3b15850e4e01d8445021a1cc21c7c03b0a1e0a4c3598b2c862703c401c82bd05061114189438d99c614c21c5c005052e19fc184826b0d2a35545314387800a1a421b9c44d115d0dbe00283cf0dfd0db614b8db916c50dae2848a76856300dc1584369873e30421acc005137d0d5e4d489a5070631ac0c6435586be2a9a15dc7a905762bfc08d8a1307310ca622c8455089e142c21b847d08b613c2170c2e106a10ac613f82b0860f0d7c22942f9997a2a345d242b5808e00dc3a242b3875616e2158c12513da0ac2125cacd08da151a124c58b0ef908c61ad8bc484570f7c5194211877a180a0e2c5190c5a2fa423c80ae833b0fec5694199852e2402099c4cf0fa9049e50484f080eb001403a40eb95ea0aca045c26b0115039e26e85cc81bb001421485a4800b0d5447180050dbd02be2e885f50bb500162cc8005006902b60ce8b0a81431a0c049c65119d1021e16c8252806b00e421c806f06ee0eb401c8035087203cc22a837706fa0e9c1c3838b09f2108c25784f080df00e421c80f306fa13e420f406d81fe0712028c4e90795013e27e8570806b10b41d485c306ea0ddc0068d1080132c9c5ab400586b20d5c028897b000a32a402783ab0dfa141c1f4891e800b013c1ac805106ae25ec65480050a362dba002c05106b22634654800907a6021c002803503ae019e287893c806b013c1ac806700a20d5c4bd803519510016028835919520f4c027835712f6019c0028947006b2e1417c83e9147900161ac835700a225ec654882901ba1e0428d83d300da013c033889d000a331c075806f014624ac01a87791b0a024c10080a10ae207a43b683e9026628f40cc4035998e0144654803500ce07ac2ac8ab50f0a092c5cc8a868147143c5364087801201b4663857e80130d640288829131a019c0738ca700de00241248b3080df0d641ab805112f6028c654400980ce039c0278051194e1d54654806f06d21d4c233836d06d60e6c3ad835910be20a44c6889d06ae25ec1e68355001200140cf80550cca197432f82310cce19ac38780870a6212a4183821105f20f7c52380ad015e1d642618329024e122437986f10d8a1bb42f0842a8423067c0288359073620a40338ca7000a015432f869500120f3442f866503d633ac4a3406f80ce039c0288ca70eb60d644c6804f06ae25ec6548b850e9e08ac295874903ae0b3c287803b06f6076c2d68241030501b6027835906ae01444bd83fb00dd013e1ac835700a225ec6548067009e01b41e88405080e31ec37a898d1052329c051c0dd0e91014665482b50dbe014420183ab01460e32028c0510dbe32a403383730422013c22c844f00da0f44202840718f61bd41b788a110c61d341c7436f89da142c21b836f08b50e3e4ca882d019608aa028c6df056a32a4028838d06e501460278050871b03dc20b840306d20ea45d0841c80a3165c36f8ca90422116403680510806101463d874d0a520efa028c5970dbe32a422c857d00da13b42018405080e157430f87b718f61d84028838c80db32a405183ab00d90dce6548353807210e457042b58dbe32a415a835308060eac051435399520ad422c8455009e084403684ed080a127c63d83730e9a167a15ac35319520ad4076843901e612b42688a4e856b32a415a8439071d0ad665486fd08060da40798417083e107438b84fd189101be2018c6c80cf0d541ab839307f60ff4033896b056a013c1c383d907aa01bc5d742b587260d541ab806712d60fac02283fd07f60d4c15a87c101e6105c38b8a6b07ad0ad61aa835700ce25ac02283fd072e13f432a839306aa0d5c033896b07d60ff41fd84b3116d019e1fe843908620ff41c983fb07de0ad403380f307cd0ad61c983ef0792141c15a842088630f241c983fb008a0eac0368ada87930e4c1ab83c907da25f21e4c39307f6028c1fe83570dd20fbc20d842109d610c463b841f0e2e25fc27c891f06ae0ff45f9895707360db41e48a56886303cc1fe442187fa0e4c50980ec883712cc3d643fd86b20e4c1ab83ed12f50e4e2cc8357072623ba1e4c357002600f4021841f104e25142c5863f13010e4e1fe83c9008a0e4c1b489f086df13f41b785f306960b2c3a8436f89fa2de41b785ae882f12b4259841c87fb0f241ab88ef008a2b9c58b80a287cf1d2c23884210b16118a1e4c35506a60d5c4b5804519b60f62028c0510f090e4e02283928777101c68443179986188c18b872c871f0e441c984f70d410dbe18b8622864b03c43c3431389c2043a076c43901d90aee21b858508350ad61dd891e84571d6c3a785270eb906760068ada83330e5c009891b02ad052e07f850281db03cc20e40e5842e065a051c6df00da) (ReplayFast.packedGroup 6 0x243c0d7441189ae1cd2044c08911f50c4e01388e481130224189855d06b60dfc00f8023030a10443fa804914d1104604483130aba0dfc0118411107a120c2428900890732bc2c4890088230224189855d0afe11340b484150822120c2128ae30b3e308c66385510b4723f462c88fe8b3f008c41e457f8f0e235a2aec02711c515465d987cf0c390a5622482948a73007c01187f0890b14641df862d1846331c20782ed0f1626cc2bf8c4f18420fc223ec09908a72a5c1a841698dd61ac437189a5169205a459a440f8c5a16243b783579566183a189c089003e008c47781ef907a07b4404413d91de27e440440c992d629944114089811203245a681ef131a069409e89910b5610ca09ec1ef131a2d340d28433027a26945a4895e83df2d343c3895f07c610cc35689a5025226442898493131e0d5c568812e82e7144c62540c990e2022406481ef00f610cc0b982f18a3204bc0d288fc82e713242fb82f102e6359c4cb42f19ace25820f7c089019201ec25f86eb099217dc18981ef0b1231f4178840d892623fa1abc39b0c1a19041ef844913d614e45f442f18e3e258c4a984291396360417f84490aa2114c5f441ef897e1bac36d807b03de05cc249899a83df07bc28382f0862701ec21985830a0a0c4c28985e30c5a2fa42e9844906ad0c4e26486af0d2a235c094890085e325940f780390b6d07be4b289630b5a254a0b9c4c90e521abc34a807b089a155c24281728193132434a807b0b220bc43538267052209ac4d182010191022604481ef169a0c4c44c840d0aba229a09ec309027910361ae8b4d15de1e1c0f688a9111a168c3ff431383de103c5a6878712f6257c1ae8aef0926263a09ec69502790c061d18d4f110507be438808903de0c4c47e41ef91de14541ae807b04061abc180850713f2288c0f78a21067e1032180c35d00f6080c3458aef0f0e07b446b849312e220b43d38698852b2f0c3c541ed86ba2dca09ec1a50b3d022609e80890c0225ec0f6885f08fa26320f6c35b0a0e27e428a8a0d03da21543fb843104da2f6443441ed83da08cc414413d8112180414a813d060220f4101868b0afb146c34081ed13ea11c40d2899504da2582180c13d04061a542be830110c115f60f6861f08e104f610186af0d2a1a2c1ad850713f215f42e188530fea068c5e2813c8b8727e4283835b0b862f14616840c8b871454510457d8a2a141c0f742958112180414a885d04061a2c2e1897c852b0d6c28382950b9221744ab857d12fd17261ad8bd88b3f06342cf84cc8b5306945a445678a3e0812206c819105a33bc4174301834a185c0c640898112180442c889512d60d74257868b03da27d423881a504d625bc577897104da180c4a941a1840220fa044c089107904f65a488648117022c20640c99a8a11c2044c8ef0c0204f444e840d0cc612bc34581ed185a0f3c18089f5011220a41cd819f019201045c0413d91de1804184840d0d16198c2d4840d0cc60c24345835d03da30b42b38d8913ea11c42128429027a06941358111005620b4577882a82e70a5c5a489c5166a17240d081728b5307b461685a91b1211c43fe8425027a29ca30fc26b0c05185e14886a68c070bc45f3460180f6365a2fec35d10c22bbc43140cb803a032c1d081ab0cb21032254c29709510c0e0d583028beb0c9445c440f8626241218ac425081e0c522f9c297097517ae0788aa6845f08bc2f0c6d913b616da249c3090d5e09b424989bc8b9b0c2434545c3834a27d22dbc14f15922cb22d7c0270346352c1cf86568b5b10a40a7408b811611c22d5c519025d167e135859e8b4b094c40e436d83460db22d1c26d08611686670817088fb07b423e459f85222f822cec0db190e2a5a26ec4dd031916665c483268afb09b4265456180f21572189c07b0ab900be01783128abb0c246b3431189fa1b9c56e417d8892334a003c0f90d822a040be8311000d13d627a8d4a8ab30a846034493954611c2246c0ff1a6908462c484390caa27f422b8451091a124c10887648aaf1134324452d97da340c17b452b806206ca294c3090d5d0bee023887b184e194c10b8b850f720bec2b742b785060ada293ccc706a110de21b841e877f0d6c2858cb4825f26944d4862d031a062c148820114022c742ba402f805e16341ad81bf01e22db409783bf0f8629a20d8c0f30b1600e421c89fd083e21ac22b81b089eb26a418f40af857611642c58cad083e10b45ac84d3015d13ce6638d3f1a620d42271c9b5064d014622c858b195a1d8c028841e89bb0c2434a405194562d64020805089b30c7c6e08326800b00143cf4233800a08ca266c0050ce1132e00286b48987001431e44bb800a19fa25ac0050d7d000e0028002895f001430044a9800a3352244c0051ad111f6002855688f7001427a4479800a1c1a238c005099511b60028c9888cf001423d445f800a2b7a219c00508651036002840c87f300141fc43e3800a0f8a1e2c00507890cae002832a864f00141934323800a0c8a190c00506410c7e002831e86130014184400b800a002a22dc00514cd11560e9806a88a717742d0444f800a117a21bc5ab17d107be0f786a686af0a441ab43758a0a0d7c62e42bd86ea161c2858039088a0c4c15e828301e228245d985f281431b4c05086da81271a3404943fd806a164c21c83fd13f9))))) (q (q (q (ReplayFast.packedGroup 6 0x1541b48b9d07ea131423584a700fe152c1148bf482531e1c4af82030612124c34a86af131e04a44c885130bc608743168be9042215d2101c07904be217a0f6c1eb06c1022e045808903da0d6c00d801f135a20220f6c027003e008c42c825f1045022e045857f011207b4283835b030e317448082970c8607ac50d8b63034620b20f6c58318fa24040c382970c8607ac5b181a31011061e1ad89e68117022c471412780f22162045c2330afe22cc04481870116087463381e505a607ac1888079138210fc135826d07c1022e288837f0b061414008821d18ce079416981eb03da01e44e0826b0406331c04585ed0b62186c302856f0aea15e41f78126840710843fa41ed8a0a080c0f684710d161a54357826b16ce04a40cf882f1412305a0c3c57f116609340448187043a319c0f282d303d610343d389c0830f2f6410e8c6705a60bb40c38079090220f20c3c1e503d6080c34586af16ce0954125818700fa0f641e7879687c30f84416443f8fea218c13681a30c9d10860d1839f03660cfa1f0c1a3073e14ac19f424b807a092c41e436184da1682119c57f116602241f0842106c2144429288270466217410e8c670346331c0f282d3011607ac4e08a4104d609b434286891ab225fc4d286ad0b0617b45a482550b6226041488d3c884301f403c8233008a2c441f6821d17be030a119c827043a2eb411943e1965223ba1b0ccab10790c4624981ed105907460e887fa84bf00f4125cc23006203542ce811908a907b6101833e81430284538408b98461f3c42b4089811222cc077808b011222cc24b859e8313217453287f48117022445981ed0116250c43a408b831207b4045824b011222cc12f81051139097e04488b306b6141c17a8a9b174e317410081eb11460a5c22689a314361a4c45083111441062612f81ed011222cc0c483e1128602244598ba705ea07b4045836111590f864a1889a8313092c12f81ed01160d6c04488b3052e2a6c5d3820103d6286c0c4889b1156142c47b4189834a27bc0c4425f8496022c0f6850706b6225c4fc8aef18ba1ff44508421114507b604488b303da250c47e41ed811222cc125808b03da097c1f0850706b63174526899087c30a5c2838cf1052e1a5434984af0d5a2b2c128826b161a217c2fe898e84bf120c2fb844d087e1b644ed8b2d16a2053c20a83f307c211a412f443f8d2a170a1b0c51f0d020f8a0f6c08b04960224459843f00ee15f4301836103da17221b0c36106b6147c54d8943144608044308a89091a09b40af882a83db0a5c54d8ba7128608040f58861134607b43478b01105517f62228b8e8afb0224459824b011610fc03b85070afa2c3424b885e8afb141c1ad857d076a145451189008afb14942e186950d26276c3568b3519de271413582d30afa16bc2fe457d8b5e217221fc43f0c060c24345824d0afa125c41e4603928625f22e4c943132d10fe1848695087e09b4283835b18ba170c4c08aef1335170e14b8cf08117022c43844998282126457c8bab16061b1a045c0891166125c04545af971e2c94363443f993e11c2045c83d0496022445984af0d5e1a543458077174e250c2d784930252238c47e81eb16ce27740cf826b0b860dfc045882f105a1cfc21f8c16811707ac04545c3811620bc4168abd14f1022e01583cf011516be5d381eb0465125e17a8a9b0d8e1d1c24b8d0a87c716243168d8d081d04160828af88497235c04482f31165022604480f304960f8c04445ab81fe36ba2d4c51b04090f8e2d583e311f6368c01388e302d303fc00b800f11fa06945e2890102d22d244f485b687c70f8c43880ff002e2f142d443e38b560f8c25f86db0dd603fc0078da111f600042db88e28b57368c07f801711de23f45e2851b034a24046db85aa87c7222c6d6889e849702240798089049621c447d83e3004e03fc00b8da311c62f645e281c191fe24040e08cee87c701ec18486af0d2a03c407f801707c6257c0948bc513210f8e03d800b01e203fc00b8c5d07c6000437586db01fe003c4a985b712c9092e0448013001e16bc12588951626225a125c5af01fe005c009800f00f6092c0d1845f0d2a03c42e18b1312ae2d245e289808b8703fc00b8953178a2d244b9424b8026003c078824b162623ba1dacc5d1301092e2d780ff002e004c411896b12a60ed428a8bd9178a25c44b9824b033e315a2d7c0010aa625ea2a8c39f003e002c32086d1060b11245a2836884231124182408990e208440448431803e20221d7c01f004e2012097c3af17ed0226108807b0112154421885c30866269440481a31692196c00586db0b5e163c47184390f26107c27b8449025e2b0c4cb45c380f610cc4d2865b00161b6c2c78bb50b8616bc47145c380f60d7c5ec8493105910c62a8807b042202244048433134a068c5a4824d086221fc3e687a68b5b0f945fb45518112084446b807b0aa210c41358cec8aa31a9440c43758c5a146460c89e285e3194435881288423154404482f1004e008c1ba88e3042220f21bac3750b1e23f448088e3034a1e4c28585ab98ae23fa1bac58f176a238a178c55100f610cc1ba85ab05e216a603d8433134a23f42d489008b572994477437580f61544044835f07c60dd420643e380f60f8c3568901052e2f6456588fe858f0b1c039455191ae1a940444485869a) (q (ReplayFast.packedGroup 6 0xf642c582b50115023616c82aa8117235c1568199107a03041e787ef1562188202ec035008e0ad44664051806a011c284851506ba2e0a023c37f008e014443f805d0b160dbc6d288e311fa08cc20f8041084a092c404405d808e2402028c047006a046c4804047808e061401a85bb055e235c0288da500a2011c14b83870a3600d41838903052e146c47e88ff0356130c23c805d101101b62a6886680bb112415388b280a3011c01a89d511c6235c47f88fd123a0ac2023c06d0a36011c50a8941129a154c02889410aa608cc020858b08b2107c2128a4916ee017442640478a3601b401a811b1752253407f8047044202341b4406d806a16ec03680af01160aba057c6a500d90236023819b015d022e2dd82fa80db233401a85bb06d900d645f8da900da00d4007808b120100d60368da9011a030c0078034811b01b41598da9001e01b404685a311ad01b645f806d10e1032618484b480db01b4352859311c60ba4459890300f615346c0406d91ae21c445f824901ee28541cb89030192238c46680f70a360d741bf83ad10fe24042c58a03083e204403684251012246447e424986fe22cc03d855d076a0b641248254855714a44e24255919a0c2435789c5137a21fc3e688fe849322cc1da82d90aba011c5e88653042e279412482910582067c12a86a90d0605b40f581e314520aaa1dac55d076a0e5c48143b5916601ec0238653042e2794148819f0766117c48182b1856220221d9c68b0d5e05b441f8254875b0bc41d3c54d078903261bf80c8816b320c1e2405d816a0172064c027003e03221cccd9310b2008c4914397917e003c466436f8aa6238a1b5c27f19d9001e35c800685c30dbc1b5414b990a2002045c58b0a3e0d743b8808b02960142045c4590b1603dc656841f091e1254216808b074e16b205ac45901e6147c170405d828203cc119835d016a1cdc04b8bf703e601721cac387165e0d621c8ca7510720074402436f804200943f9436b902a007442743398b0a10ec0b440ad96261ea405642bb8a360e5208dc58f06ba0dac08d4275830209d40c142b18a36231c5d442af856203e42c9827f168600dc132832d055e0d2c366856b02f600dc13f82e904f707dc0d741c589c60d92046c5850a36023415d415d850a292a08dc51b175203fc2c7835d08b210dc0e2408d8a2a05743d4811b0119092e6d88320825f03cc125406d88b22c842c580ff00da32b420f84ab025e28bc1f285e504e61bbc19c85650dc904be07f8cad0b16116420f84ab025d02b6182864d015a15e413d42e1882e0b82056c3050af202b2170c3d508060fec1c840af955a0b82046cb17011901460578050854f01041538399072e0ecc1f2436d808e08841b4c653155e27920e2c58b178a071407f841e850f00dc2848585051a0a1c21d8a0916d103ee07d835586ba2a5217dc52305f50cfe2028aec82fb16040be430381de125a065c07701950ade0128302800f0adc00341c58b120712194c02506dd0b6e16e82da863303c45524317868e29ea188c2cd0e810af607f84f2805f00bc15e43058a2a0eb2180c0ef1a6d09ee2168ba284bf12e418b424b8b162202123c34d0f7508ce2c58a3a80d301a44ec421181de1d1a101c2470e4507b6010888282c70c640b141bf81fe34c20d9c0f1158d069e2c681be801f05940074189804206ca0bec5091b3d05a6286827a826303cc435408d81ee0232056cadb0dfa02b400683e908361932061c59305d102365ee848f0845022e27880f7091e107425b891a811313a468a4063898e069c51640458a360d7409883ed179a08740228571018607942048063011a3272007c089001e022c011801f11f60d7c2ad880918fe20f2082c2890f85022e045817c814303bc082408b811205a40c4808b0b1e0d7c6308aa70db620240508ac31632238a045c18902d202244778cab020a022c41e4189801e23ea0b4c00f0ab5022e2b088b28037310c40c400f8036003c0458189000223f4471816901fe005c4e382971a55062647e81a5000223bc2d58901052e315c47f88e30312007c4e34189989a2022045cda30037022400d8187086215fc045808902fa069400d81871ace318436c871110120e8456181910a62112467189008117022400d86d5008a23ba00dc55d11c6006c0be81a5011505f600788fc8037022400d8cab11dd006e00d81a502fa0624215833f18c21b3c388830082fb006c6b3894300a9006e007808912fa05f400789d101120cfc2f7801a8383218463f882a82fb32ac430408b873a31843688711094614bc2a783c480ab17bc459401b8d4622ca007c01b00aa05f400780ff149a23ea007c0ff002e3174000800f12e630dc1da8001038225ca007c0ff001e0a5c0458c3711de178463a417d9b46006a045c00111c50156213801b81121a8c044808b00aa05f42c78bb50112015400d808b02fa0d7c4d683ae82fb007c011802702fa061c414417d90b6097c412405580aa0ca40448055030e1e1c045850706b631744af899106da20a202ac08900aa05f43c3852512a608746338a4d03ca0b4c0f68a8882fb015411980890b1e02841aa880881430cfc05086cf060904a636c86cf14e205f41b44055811625b4044823301160154459407f8af607fa02ac09d025220a40d1839f067e028436c865f0d9e0c242f78d4b00ae) (ReplayFast.packedGroup 6 0x143c558851302ba00e449e809905b622cc24382d9057a07c41a886370aea15bc1ff83f1150a2d5c336853d084a2d940c043018a9a143c1e9809d039e24f44298dbf12ae206400e8534856b144c28780390c9a10f422082b4820f29b408d81f70392041c55a42b582ba2ac415a42db813224dc16bc1e903e20b561758350857b143c49b41cf822609c404881ce856b02641f2893713fe15d212fc44516da276433a828d0a7e097c2d942a58b1a0b6a021c04315710a8601e82b482571604095405d86be017212ec28d07250736018830082bb07340ae4193832600fa110c5f906dd02262728088814b2db41d5867508060efc28d80ef04420e24052422186ba041453540a7814e33e201dcbeb00750856585864d060a2a1420282fc8413153419441c3852e070c52c86ab0dc61b5c10a89c483b30b8c60441bd88522dda08bc2fd0f7a13c207ec3a10c7d039e176840e814f069c15e403f807e22fa04fc0f114c900fe04f82a5013e00fc061803f013e33f428e859301f200d410b80e717c6029c5f940e7806a07646148220814f1d8c2558209093d00fe47d8871007e027c1528900807f00fc013809f075233f4053825d116500fe01f88e2814f085c54f403f814e10c401f809e814f23ec04f80a7007f03f401f865313ca0a945e8821719fa0a840de82dd1676099c5078c5101ce13a44dc8c6e814f027c1528117013e085c54f88b305aa21e467e80a7097e1bac36d882f03362b0c56089a085ab33f4438825d80f6155c2438902822f045c50a825d075a0b5a12ec35b003e008c04f8807007e2e4c42e4117822e28544374117942a238416a809f014f147410b8caf1a0607a4173825d022e029a16ac09f042e2a7c1b6803f186207ac459807b11e60b54403436f8da21b6c48b4361802a0db214dc29b1255027e04f88be842b1c9c1698214848b236c61c88d8835b237452c88d883371134480414b879e119a07bc07b07d1027e1d6809f003e200c07b809f004e052a07bc09f076a085c0f482d306da309400f853907ea0d0c082882c81931b6c0cd40a98a9a25a204fc09f11ad029e6928350813f0ed4612836f114a0d840d683b5075203dc12283df019202a404f80a70b7a085c63783c70fbd09161c586d90c0e0e1207bc3e110fa16141af80f707f60f7c04f80a7073e14746188c6f0b7a140c1e382450fc10fee1f0887d073e0e0436c838a81ef03dc4ba8551106106b61d4836111f6085c61881eb06da00542de838b0db212f41fd8a79101206b447e43fb86fe1184480844d16a202a405387e687eb153441841ad934e290c0d683a1013e253a1b7c32b0d5a0c9c341836e87db21945e2886686c30d8447f43e980ee21121f0c7a906d90f6625a8966876b235c218887111660ea4264838a87670d7c66d439f90620e7c4ba43b180620c045798b8e820b00c42228b6d171e041418041318b0a10ec09843ad807e0db21d4ca1511dd0e2e357868b06df147410b8c3103d207ac1698d0702d90db610b8c310ca6279460d81e886d30d3c6024361842e30c40f481eb05a60d82183c4af0fe90bee03b8d8085af009c00f882085ab173452142bb951e05d2153c8f111c10a6e498892d125e11345494215889a1c720eec1530935065625680968087085402182a7057613f428b8a7d03ca30d4173817504860d4414d8c3f03ba065215dc21500862a744d58d630ab10ad606a802900d50ace1ce839f10550ac623d8cc8855f13f417442a7842a2a7a14ec4b1093508b62c982ef15221cbc1168211092a29fa143c0b30a8103ae2c58439083e1124075427988520ca212ac2d90e29092e27584e70935092603b864a84670e74111422b80420e7c111c31f13520e0c5a381c4844308dc3da81d883df1504058821083c306ac1d4419b8dd616da097c079025d03d614880f481ff0e8407f412f890e155a095c29d025d03fe115838081f70b8c0f0408d81de1b52016c02d0d9222ca025c0ef021e2b3c2ec402d857600b2020c54d12cd00b646b80ff118e238c016808d0a3e03fc2a9804100960d740f788bf004a066c438846d0dd61b4462d812b11fd02361ae851f1446140c2c088c31205018e0018b2f097500b66d488e30aa6061402581ef1202009403c808d072e00b407d819b11fa21c4257838b0d2a018c47f408d811a240a0f6c54d12e906a62fc886681ff07b42d4803503da257c020835d01fe143c285892b131e09b458d84cb10bd018e236872b052e0aac04685df16922a4c16b82d50b8a06a403141ed806a25b42a9804106ba07b44a38221044627cc4954223806a003c2a68992844300d40f6894712be25b42a9804106ba088449583c51636066c42f889d004a11b2110c035004e0114244889c83db00d44af80350a3625b40f68d7d125507b6013803504462d34020865313ca085c148819f06120eca0cdc35d0aa6297a0aac6b10cf104be13c8264823700cc4ef40af879e07b2056c0f30da900d60228034811703cc143405d81e62722028c079089d011e00e84ae807717ec0aa83370bb500d6438803506ba011c287803b11ae164c502403b808e00ec0978900807700d4023850f0b7600ec47e8051142a233414b851b040a36941d88808807700d401d80ac80a3011c63c8034808f00d4023850900a2164c3fc4051808e014402e88e3006a142449e87f90b0a))) (q (ReplayFast.packedGroup 6 0x22fc287835b012603b444e4093803e002400788bf012603fc1c7898d10be032c41440ff905e265c065886481db2f1404040eb80de235a069c9611032214c065888a815b0d040ab8c1d09fa3032052c2ed0a1e162431786150c1e289c31240938012003c45f850f04610236046817f0476076a046c1f113fe1f4459c4081871e228a037c59101fd007e004800f117e057428780391562020403783b7003e1cc422082fd001e22fc287802f06a218d4176862518aa300c52384fd00c1007e0048081076e143c00f406f8012003c45f850f15620574040802f06a20bb41ad8c5f06f62d5c21e84410be22a141ed8a19093a01ba040c35b0b062db429989d880df184c2028a5c80c302642ba401f95620574017835105da324c50c8cb70c21002600f80670012007c287843906f6323c2018c53006a02041a9806f08060182040ca8501020f6a030c06f192603b200fc0090872007c11b8bf3099e2d5416280f300720ff424f81b1096212b4085837700c202b200fc8bf06b6002407980390126007c0048035014a06146d2831f1206034c024801b011a066423c88b281a7002401a8da5063e26a421c80f301a613e420f89fd17c6133c046846309de353423f81cd1925034e01a88ef087203cc01c879306fa28fc27e839b07720ef41c1838108920f7c20b80ed189213c2052c00901e600e41ad80a5012726b46d28092814b36940498009006a3694477800901e610e42c5841f08ae114422489fd18a613dc01c80eb063e0f7c4d48d0f07060e6c1bb8bc10e762ff424f8405185e15c404c8119058e1bea00fc009003e00e45da84fd0a0e314c2dc83b7087204fc60f80f3006a0874052841701da041450984d30ae90296614846281270f140498808803f002421c813f0a0e314c2dc83b715c600e460f818501e600d402483b3150a0f6c23184168013007c0b2800880af146461485d4805f07c40e48b528047095c0f2401f80120d6c02b80230a1600bc65a801f131a264c4af899100b70a5c2a683ea803f008c017850b06b632d45b6839b00ae002447e81a5003e066c04f8696803f008c00f8c4d11dd007e01c800900461114017850b06b632d45b6839b00ae23f44818185055a069433a81d7003e027c02d84a11166121c3f4409f8332235a02dc0390149008e47d80091206044c02d809f004620f406988b30a9a0f1446b86b10f4e021a069c1d9042a0ec2064c3070ff9027e6308da50789016e0048113120600e41ad80f1013e0dfc0af89ad019212844598487022a066c2308ac10dc61b844ed89a9134a1a0c1c18b7d1ace008c10081a50fd600640f2805f00b607ac3f287e302d608a406941158072032445980f106b6029c300859f022903261628bcf0192240204fc15f013e23ba0afc1130012240c02b818503ae057c250815f1166121c0d2831b01821fb20afc2051011045624381a506120fe40058649099a1a2c34a86770dd609ac0b68b7d0826068418a411380ae23f2083c2eb16be04641a840c98192335c54f405791f6044c00483c9195e161c2228ae316da0e6c01c86750c9a007c02b8107105e04362a6869a820f1534215405792ce267c0838830803f209c4c089570346007c14b8b490d2a1a4c32f86ad00ae2cd408a864304d60432089c8fb0012044c0af8ae3042b10946d2832b0e121e9c47f80c10b4d057e089803902be1534283842b06562064416870904da0d0c55183d682bf259c4ce883104da068c00f815f02de08043448bb903d1044e6d28112840b2a7c177820103ce07ac5fa413d8a9a260a089c13d06b6141c67c842b120223fc48188090572044c45983cd05de2a84233413d885604f20c8c0390429045e15c88b281931944064410783460642082c039022d03fe13f80f1020d018e00e8062808f143c01c81048013061400488bf008e03fa082c105019d041e5cf8266808f01a412f8046820b0c4413a40ff91f6041408388711206153402288ef063e26a44d286f911fa235c47f838f0c8e24046c8818701fe2022083c1051206057408388b311ae191c47f41078a1e2ac408341cf8a1e2ac40ae810780720b6a082c50f156200e413f818303e22ffc07880cf02360c441a882e71a5e098207fc51901fd0276082808c801322fc04e8009020e143c0e78039057a15341028199072908162a6850f063e0cac4d486e712ae25942db895e8037255c4b2801b12c1073e2878ab1030a00e40788bff04fe033c08d81af062209d402f86d4820f002404e88bf030a041c0168185020e143c02385950ff1041e287803901e22ffc13f80cf02360c4413a80e3040a0b9c27e8266808f1b744ec825d0482270a004c09d117e041c0e7850f156200e428c80090a9a0c7c37c89a513520c84287893d0492011c07f8808808f21740238826849325f4415824910c1073e2878ab1007224f44c1899910ce032c4188009926a143c11a83510a3224f404c86370ade0cfc0044107917e041c033850f0ace12d440480471079041e033850f0ace16ec1ad83ed106201dc00e8da5089d027604e88bf030a097c15a8107039e165465742bd933e264c4c1838f12cd073e0e780f100921b52083c1cf04be143c01c864d16160c142208405020e0f6a15ac8bf1206153415a8301057a143c558809d039e057401c893d05b6217c41488b3003a122215ec09d117e) (q (ReplayFast.packedGroup 6 0x3ac067883701b900be001893d006e0a1414582db051a00bc1a885130002026431b80610ade28c42bc83f109ca042e223814d1775037645984c90d5e094c1ec402d85160a1401680dd001200dc0c280eb0692033c0ed817e81d7026417b835103e2078a06ec03705b5033e04c85190c6e018459f856e805b0a2c142828d0002002401b8003030a00bc1a8804901ba00b4131859b11e900b60178351019e0a44105833504720c841ca82e1005a222a06ec51305d6006428081e703d227fc19d83350ba6176c09d85e51945033e135802f06a20f143588513013218dc2b780610af20f7c1f884f509be015c1a085dd05a603742d2408d851a276436e850d006e16040be808c81972cdc46f4093806e0d341a5828b03fa35da046c27502d20b3c65c4021901a2842004c00906d60082034c89718fe209a010c021011900e62848037135a202a010c00901a600e403481f703ca008410e88708043142447e81f703ca080461180a1116601ec010809900a62022034c009014222cc069858f01e6024c034883c812700e428488fc807300e4046c00900bb00d44774039801200e402e80a1127a163c07988b310a62934034896080bb00e400189528073024c0048b09014224f4558814d019e163c0798037030a22cc065805d0c0203ac046803914ea03fc15584bd0be61a5412740eb906601a444f40cf81e610ec5ea408d801214645d44039956200e202ecb09014224f4558814d0b1e03cc1af8037135a0174098893f011a07c4056818081972934004409380122ac45d4858f00060614526896f0a32024c067803981020bb431980388193070444f409381e610ec3e6828d0b6a05a437d8bda80d30094110404d804a14d2004c04d001100b66df83088013002446b4013805a2062004c8fb0012004c1268165000600b44718069127a07dc0f2820111fa2024065836280d300dc001801311c6154c4db824d005a29d4049819900d2180463a88b301922a6c10089a30d261ab4128826b01ce2184257889e81cf06ac1d18188808f011c47e40698aa626dc126802d13aa01a2049c24d005a0d7428f8c5b00d218044598a9b01d62e9a034ca75012610cc32d8047907a202415b8870801323bc47d8013006e011c2c189d9051a067c00480d30b06240403488fc815b0c440ed40478026000c05688e3006e23f40238900815b004c069810b11fa000443880ad1012297c27d8ab101ce0202085c0d30226042a08ac05306a1044e1ce8bfb11fe20f42ff81f70529042e00988fc81db014c4d740eb83be0f8a069c00311c5033e4b9897101fa208a065c42905f10086010869c815b16240d580688127265443081bd113d02065588235126a0d42037c335188901a61ce85190c5a01a41488a010ba611242ee8bf1158901a60c686970d1e1124361838c80131434004404794b2070c36d84f902a901164bf827910b900e61ab8614803f00dc4e6810904e6111c5e58d3b0bad00765548074802705742848ab1005e11f2004c297052611340aa84250e56171a001c009001e000c6898b0c8007002400788bf001203ac0018045015a0a5c001800900de00b40c280690102024c287803906b6004c07782f5153608044d186930d5a094413580cf04ea2ccc166851b021e2b5c281843d07ca10042b68d0b0c1204ea009c009030a01a40408003012602b414b806f005a143c49e80391166180400f8809052e0024037802d030a01a44eb81ab0d2a1a3c34983090d861ab4393801d04a2218c135851b008e004c58f40ad81022402049c50f127a0642031c2850f61007e44f882b00c62182001c1850012143c0498003127a032a001c01f030a002404980810a1e00e45588003126a0b6c05640038a1e24f44c08297104e225c42e897d0356007400140938012143c0ae8ab1005e024c1a882ed0a2218cc10d856f00c215e41f884e509a2315200fc01f01a6002400785f4803f143c49e81850012143c00f809301971a8c06540d38012003c069892b01da00240698039001e231414b82f1045e1cac283850b053503b6004801f043a03b40f240d380ce034a082c3d11125034e004835b01a6142c2228b6d0cea100c59583bf0c61034e00f80d30d460022069c24d003e0024069821d18ce079461a82ed03fe00e41a7824301b605d40098369090a2d6c3808a0b06ed03b62c48c7d13c60dd46bf40d3803e00240c2850f0126032e01c850f15620874633893705da07c423e8935050a033c0238379002605d2049cab102ba00bc643845281030d6c004850f1789007e004800f117e143c49e81850012003c45f850f003e01a4118808100de2ac44b2896312be274c49a815d103207844b040698b06024c03440818012003c45f850f0462032c0408872819700e4004800f117e143c00f8ab10462034c065893505b50206004800f010222fa065c0cb01da26444c780fd105103b61c780fe81a7007c004800f039e22fa052cab105b501a6222806902d1024e2878092803f002400788bf0a1e24f400f4093888a2db44ec828d16950236142808c803f024c00f8009001e22fc037850f06b606140698bc50159024e004800f117e061404980a5015b143c49a806f156208d404c835105da18cc15680ac819726341c78996814b024c004800f117e143c49a8069001200e45588235014a0d42049c009001e) (ReplayFast.packedGroup 6 0xdc001839101e602341428181059a043c21282b30389024e1e286b11562017c0ae8c870126046c63882388127057402f808d800a00dc1e286b11562321c079808d004209ac1e5408d9562044a039c81913c2214a02fc005030a00dc079803506be281a02bc1f70e8629a404981e5199e0a1c02b4005800a034a011c78f00b2345a00dc179050a008a002c8fb0002001400d8355006e09fc0228bff00be13e4133826500cb0b740d782c30041017e01b827f008a2ffc55880a90041006e000800514ca00dc4db8009030a006c0fb805700be1424039405f927a006a02bc1f70e6e1504023c3bb03c9006e0048da500360f143308005000200dc2848a65136e011a00dc001000a299401b89b7003629d400f800b878a01b4005401b800a000401b8a65136e002402b815d1b4a0c7c32d8046800b000401b800504fe006c022c11b03ee34fc27c850902f62f0c0f28265058207ec448401b800a09fc5ff8001006e006c27c826705ce0b740d7856b048e0d4200dc0370002001413f8bff1562060c0c080a9035e07c41a882e70042099c02f8a36800b001400080090006061400d80a500ca13ec2848a5f008a07dc039c09319a1011600084fb14be1424286804480cb24f455880a5006e006c00280010012000c0548c87011a020401e81e90662031c05f83df00e627641468065035d01ce0398da5063e26a40cd8384811b000405280a9156200dc004800300420a340468072804300840d7408d95620294004801b000202a464381e905ee0cc401b8005000602b45ef80c507be3694046813e815b13b4277810a815300dc14283110301029600d8037014a07dc2a080a909f607940598672815307dc01b814115ee2ac44258d9a814b006c0028009000602942868509127601160398da506421b3c0468044814b002400d80371562001408982850302067c6d2809f070d01161708244803700040048037030a006c27d8509014a01140fb8a6919a20a2c049878f00be05ea052c01d008a07dc2a0873703ca2f0c11e81150775011600d850d0012000c039801b0a12001400480a51b4a0112052cda5011b0f14178890080e723e415382091075018640b895912ba039c25a404b8a9a262a022c31f135206b200ec1f51b79006e49e801b003a007e0048da4803b0114012883c803702345588001006e061400d801d023606040c181af04820c4400f80ac808b01b4646401f8a2227fc052401d80360014004826b051a007409e8263078a166c3588989166a256a00ec285051a09ac5588009127a29d404c801d111603dc29a80a9103e0dcc4b1401d976e094c356832b01ba229200dcab10002002401b8185003e06040c1819f0036011409e801d0fa636742808a06808b006c00f811b001204f4022401b806e007c0c0811b15620014000800900060b6c0ae82cd021e109402582e1003602a41598a5a8037006c18f404b852603fc451401f806e2ac414282da800b000401b8005003e26b401e84ff09f614040408935043207940f489ff065a0cc42e985db018e11cc208401f800a0004004800300c2012c039806f0a12143427d84f909ee00dc00c801f025901be01b834b023209ec029401f80de071c12d8351003e07d46234073851605e4668404b8a1a13ec01b801901c6071c075813b0396046437d804b09de11dc0398b5f01d104ee284850d09f213dc09d806f867a01ba09dc5090a1a13e427b825b06a2050c00f40eb838e00dc28683dd03ca07a4027810702ee046437d804b09de11dc074807281c70a1414580cb8132013a030c005006e2ac4040893500c21adc067818280db18044594061800a0204004828d0196086c49e826b03d20b4c030813d114a0374012806c80c30c9c1e286f70d62094c03040cb800a023649a805680c3032c46d402d868204ec09a8639053900160008009006e000c0c2802d011a01840a68509000a04b410c80eb041a038c643412d806e14241ee81e503d207dc17b832d153206ba002c02d043a00040168061030a000c004814d006e142427b808d03ca07a40fb80050ae235fc5e984ed09de0314223812d0221053601b808d0002046c0c08183156205340d78311190e27fc0f489ed0a6e04820a6cab1006e060c0c0811b02260574166804b09de35fc10e85190ae200161ef8da5008a001427a880a80c300b4142828b190e01840bc81e480c30a14016828b190e09ac0c28009011a07a40f289ff05a6369449e83c50d62094c28c806107be011409fc4f51005044e643804f85ae0792016c02d09f6000402740eb86960bdc3a181af17960b0c67d40e383ea35da027c037030a281a017c273009500b60168001006e061408d818103062ac4120802f009e06bc18880ad01c6144c31b80a580c228c4090404f830a002401b8183011a06040cf8ab10236000400182db027a057416682c10a32043c0258273084a13bc5188d7f009e08040c586950d9e0acc53a836480af00dc052402f830a00dc0168183030209040cf811b000200bc18880ad01c6144c03a838704020a4431b856f0af2034429d805707e100be0c28009006e00b40c1808d0302067c001802f02ba0b34025807509de28c41008d7f044d00be01b8181033e038c00ec2eb003900b6142828b005a05e44d7402d85160a141358009006e00b449e82db14ea00bc452813d0132)))) (q (q (ReplayFast.packedGroup 6 0xb04063806b117e01a4250804b03ca080403680e701c6370a073c7a10efe059c3c640e3801a063a036c35f169a0d7c1ad831300d9012e00b804a81bb00346c040c7818e036e16182c10541031e196802914a20d441868d5c8167005405940c1815a2332059c335066e02fa057c50105d102b627d84ff0ebe064a054c7db00dd029e0068326814b29e443b4093801a0c82046c939007d022e006842a810f0d7c6344085801a166203cc00d0c5101ce006823280df06e4381406d801a113a012c59302520092006cda500de0034036406f832601b64668da500d30614002839680cb18dc028406185ba081a02fc26b01e9016e00183ae80a7000c1cc4051832630c410b81e9179214742b48c2a8097058c084400d801a0106640804118c500361a581b706da14745e88c31042e3094006819703ee0afc16181ae80830b943e7401f8b26007a01ec03d0006014a01ec041007a2392020c041007a017a020c061008200f4029800f11d901060258041049a00f4028404b8a3600f447040418a36014c01e804100960184032805b12a101962fb808512a609544594061807a014c0028922809717dc020803d00a613f417480051246254c0d2829703da0e1a020c03d0a2225ba01ec0410a22241428c851b007a014c020804b00d2003c030898518c20e9a030c39d034a048c63084250e2214c403689910b7e1a12025c005004e2302020c053000a15540208053000a146449880530096010428c85111212318436d819b1589012e0208053000a146c28c85110aaa24a44c3800f18c2012c1e2404180a600140328053000a018401e88bf0a36010409e84a88083000400285550a36144427e897d12ae069417481b311660a44420804103d601ec6a1889680c3014c01e844d00c20e7452c8abf0da6109434186c300d201b648681a504d614c42ee8b7880d30044029406180a600140308065801e22fa030c511133215342268053000a144427e848b117e003c03084a905d22582030c1171331014e28e88cc807b00f4029851d119d014e01e805300c2147446440618a32144428e806111a232fc4a440618a3a252a029c03d0a361474465403d8a3600f4470803d12e200f428888e5000a014c492800f12f215342888005124a003c4bc851912ee13f41e282b90d62245467782e912a9014e01e8005117600f4029805f8a3223aa029c1a5001e00f462b88ed007a2394028c4fd11a60ba4458804d8a9a0ae201ec03d131e00f428d88f5000a1464288804d117e003c485404d920e0e74086899a807b00f447d84290022009c0d2804d073a30e45ca86cb03d60c72026c1a5004e146c28c804d00a2315c4c040518a3614644c084290e32146c27e805105d22352028c4290002146c27f8827116600ac4d682b1112d013600788f8807b144447e4011800a22fa005c03d0006002c026896b00020042026c5190b1a1aec008ccc7034e0a940f381e91472086c59e400b800616341748005116600f41cc800b00a22172005c005073214642c682e91166003c35d804d0b2e002c27d80610a0a0c7c1e2842b091200244d2868d00bd002e026812b0b1a0ba428c801103660a0c5b582a305ba008406d800a809b0c8422789db024e01e44318db310cd00f6001858d05d200144598053007a25ac4bd835f01f200242158489009900f6001858d0a321aec002805305d222cc2158535007a331c05382a506be319c5a6403d8b1a0ba4459807910be1fd4036835f06ce350c10e8c67007a26b40df830d0575014e013839900a625b2030c12715120694020405f8e4a032202bc07f0ae1014e1af80a6809b01a442e404189ba2dd42664039828200c45c58130804b1a5434581a3148a1a62011c0b101b22e8409b401f81f2009c0d2836f0d1a1944522816e803b0c3c6ae401b89f224f2004c3c50bf222ca002c00500122d0c13f8125065a03cc00d8bff038e01bc591401b800a00245a1827f024a03cc01b8bff008a0192004c0d3003e001401a895700360014079835f001200740118509003e002402083210d9e214c6008960804724f400f8005006a255c00f802300120102011c01f006e0014079801b126a0d7c4d68ab105b601b40268852803f006c00280f306be002400f801d83ee2c6c029801d0046334200ec01d0195007e00d800501e60d7c01b89ad006a002400f813d0642001401a883b004a12bc437401f8072006c00f850d078a015c45985f91079015e19187050012007402b81eb01d900e600d801f0012001402f8ab101e60a6401c405f86461c1419086cf078a1ac401b80810012015c0f5818302fe09c4135819f00ea08045bd805f010e06a202fc835180222d202bc83d0182158a01cc43b0b81006e0048039008200e400188d3000a00dc02f803901e600d400480730a12006c03080f300ad01ce0c2800506be00dc0458039006a03cc00c800900e6256c4ae893f127a07ac0a5885080e700e419086cf127a01ca02bc4f90456200a01cc0091b4a0614002835f00be022c0798009011a142402b80030722238c01b83210036142400280f3006a00e447980e7100d00e619086cf063e26a427c800501e60d7c5b8822b0071022e0458338811b024c002835f006a000c04688e1100a23a447380fd18ca23aa046c93d06421b3c049805f000a00d404688f3100e02bc41d408d800a) (q (ReplayFast.packedGroup 6 0x10c04c8b5f003605040f981df06a20b2c144844709de139c423824b07aa04dc04b80b1017229a427f850104de15d201fc01d0046073400d8141006203bc6998089015900760118b5f039a006c0a080ef002a00a458d81d900b20bac01f80b3088e0a2400e403f89ca12ac48d4023803603bc011801500522c6c00c81190606076401f80588047006c0a0803101de008c18180891236126c1258d33177500e66bf8b31112500b600d86c7042212ac0ee40238d4603bc01681f30036050401880230496019c5dd402381de0234011802d03e607540fc84e1028200c4363813705d6077c0a98351059204745c78039013e025c06c80b91afe024204fc19d1662024201cccab0062025404b8039143e13c42028548812b32ac06c80b1078629a427f84fb0a8d019e255849b09d2135426884d3044a0842016c141006203bc39b802d00cd02360a0803101de07dc39b802d0032019e1ea803989d612cc5dd4023828200c40778193008632040fb80191569006e04686c7006205040778a57003610d421780390046025c033815309e2101405d80bd05ea02462b98bb10ae1023601c806717ca319a033c031028203bc52b801b086a10bc01c8023012e025410881371426077c0624039803610bc21a8031028203bc24c803900ce023404b80ab01c213c424a832f0d8e04dc64484df0449023600d8039086a10e40338091013e0f54274808d192d027e21d842f001a05040778211026e0c3424a8a6103e6041c08186bc811b02340ef8210811b342c27483d480cf006c21a843900931cdc01683d4807300c401c80350092295a01fc1f305a900e6018835f01de023401f801b085e10d421c8141011213c40fb802d8a82101c39b401b8062295c006801b007200b40a081cd0f9a04c454080ef0b0a0a043858b8f05921f0c267803508c605cc00c81f303b2033c1a8401b828207dc4fb801b0e6e019c4438d20801b003404f40b5828200c42a0801901622ad40908349192102ce27584e7015b126c48d40ab828200c404b82430e6d01660a0803101de1b1c10884d5093613ac25584ad039a025c02c8bba813f050407782f305de083c10884d5093612ac25681cd171e1cdc164827d03e60d4418b8a9e801b164c0a080cd06be29ac006822c80732e3c0e682c906be29ac01c83b1143a0c2c0f7409b8c560b1411f8544803303bc2a08059003100b61d880ef02822e3c1a2830b005902660a080ef15160aa416182bf16bd003616f872f05de09dc67f81ee80170034005408f801a1362004c00d0011020e006827880eb00341114071801a0f9a036c00d14a50116006855e806700cc078827f008901ae00682fa80d309b4013800d0169012e1368084807700341e24029802a31fa00cc029002a0062016c139182604d200ac4fb127a005200ec35101be07cc2a04015802a030200bc00d0b9500560068029003a00b4036803b069e0d7c00a850106ba13fc00b85d7081626cc69d83f10e6a047c232819f03a601d41008d46802f00a400e8015002e0afc16182c100e2056c00e8029002a0b0c160807107360a44025835f06ba13fc034844908ba1a7c1008c2880d3005400e82c300520b0403580e1005a00ec03682bf00d222fc00b850109fe174437d8b5f02120584459808f0106039a025c029003a00b4034801500960afc16182c100e2026400b815a813300a401d804b05860054160806b01c201c415f806d117e140427f809b0ba20054014806b01c20d7c00b835d0df62d7c08481610131026e1ae88bf06be005c69d813316be042404cc263011e039a025c04b00db00541ad835d059e0b442f485e70781012e1af8015002e14041ae84ff0bae102c69d845d08ea11bc605403b86be14041ae84ff0076036c2eb840b08ba1914650403b859e0b44150402d92020d7c056804b055a23ec006835f06ba118401688d5117a0a5c007845b06b223e419582d305b209ac37385af116500b622687a5052e235a00ec04b06be007405682ad06ba118404f87a506ba2404016844d11dd00b61af88fa803b22fc01d801d009602b400a80170052003c01680d5017e0544154809900da149a016c03b009602b400b802d05520504545402d801e00ec00e835f0a020d7427f802918e600b404d8d00813302640a3819481330d7c28084ff0131026e1af80170a0213fc0a28135026e0c3404d84ad0133126c1fb84cf0bb500b61af850106ba13fc639800f0076007400b82eb005900ee00e8099117e01a401d409986be0054280835d09fe035424080bf01660564619403b8096007401d88b2810703b4075403b801a03b428084ff00760d741af84a10b760d6c06381e9186a0bdc19985d30bb611cc22e84d70132020c2e5826281331e6c3b987d701561f1200ec04b0052007403480e903b2026200ec029190e07e400e81e681d303a40fc809881d322cc07681e719a20c3c185809b012a0f3407440ed80f621c2074c8bf06be128407488b281d700341af835b1b02020a074c35f002e0d6c0848111040610940738083004e0bfa036c1450f323572025c0c1009601b4074835d11dd03a614880c70402038a063c1e9186a07941968cfe80db012c280801704d22fe4132801500520b9c1a880df03e602540f2810104b1012e13b834f018202bc459835f002a005c280835d0052099413382910586) (ReplayFast.packedGroup 5 0xbc01888cd006e06ec01681f5042e032c0288c25068e18ec5c884e91afd00be018803f0a1e00ba01fc8cd136200c2017c8cd0a4200c401f81bb006e320427c802d03ea0a7c54c802f008500b601888cd02f606dc4894021919a00c400e803700420d2c0db8733009e13dc0484021803a00c401b88cd005a13dc558806f004100b601888cd1afa2334018801d006e0124010830f0059019610f8074803b018c466803119020a14145835104261474032836116c2020400e8502810300c413f828d050a2334020859480c723340188c810112018c0188037119a022433484f7011a0204020834b036e013c048c2c301c9020604688cd01120204296408d80622334044866909f213dc64080a11a06014410b8351036a07a453781970c16173c57d4089919a084c0f28031119a0d1c4ff8050803b00dc00e81e502f20082040c031119a164c13f80a906310066459807b11150006000801880e7000403940218002008203bc001019101d6000866e80e3000403a40678002061a02cc001154d014e0008070809f00040d7404980022842014c0010051011e00089ac80870004087403f8002112a01cc00114c9007600e804e805b318c0c94023800a014a000c02311c600042ad402380062f44466401d83ea03ea00dc87100ee20f200cc015170d003600d814101de0074011801908820034108813705ea0bac24d84e9005a0074001803183262332006c02301de00744e7801b02820c0c02c82eb181e13a4006802d93ee143c05180811b750036011801b01de00744e7830300b2303c26f84db09d20b8c4478019088a00340c98099005a00c414780b516bd00c600c801d0e6e0dc40118445003603bc4e7805905c60034018835b02820d3c55a8107059617542ca803d1682313a016c023003a006c07789cf060601640f98224803303bc00e89cf001a07345c782c900321f0c05a809d06f607e41d84019839a2e3c164802304220b8c1758351015607cc2a08019008d008e00e801b028200c40778029004600e409b802d049611045dd4039803603bc00e89cf00460164171809d00620504082800d02a602c417e89f7076100b6016801d0036008c07780310282041409b849b09a2134c06280d701a100b600d80ef003a273c011805903be0a1a011c0ef003a273c54d82f50176084200ec01b028200c401181cd16be00741818a9b18460bd464386c704220a2424880b7088e025c27783d4803b008c5af81cd001a050401880ef003a00fc01682e305d6010c27584b30956110c04b8737015604dc4dd81df06a202e4165809500720242021c0490046073401f802d05d60b8c006803101de))) (q (ReplayFast.packedGroup 4 0x23c0124033805600cc0148005104e203c0078831009a00b2019c809005623bc011800500662484424832518ce24cc177812f116500ce007803b006622cc01888d6806701340d44031815e17aa015c82f00b2019c4b980290a02259443282e90011009622686d913b62cb41c2814f082a11a41f984c1094a0e9200fc89f014a228a00ec51100fe15ba001c00b003a001c001806911fd00762c2808700ba002c003858511fa009c03940038006235a008c08f0001002e00880008007000400288bf0006001e069800080070004003802700ba007c01d801d004a0034459835f08f621c403b8001001e001c1af859300b220c40018619014e1c4c01a8b411a86002c10e81bf03d62e442bb8044804b164c1af87f50056011c438847b05d222ca00ec59300ba009c0008071073601b40cf803b0d1a024c030801f000a01f400e826b04ee05c40f584190bde22cc157809b1521007604985930e5e0152003c01d0001000e0618007000201741af88b3000625c40138025105a00ac023802f90e201ec03c402d801a22ca010c08b000100762c98052800300c401b88cd1902007400081f7001a00cc0328ab502920084142804119a1008601881f7119a05ec5e181b4803b23340188037004200742868ab70f5500764668031004226c4031801d0042) (q (ReplayFast.packedGroup 3 0x3c00f401780360372009c0030016004c3fe806b0fe9004e006800b0076000c01387fd001f11b40164003801a002c4048d4303d6029c3418b67033e009c025801111fa000c01480011a86319c186821d001e00f40028057003a0fbc19985650c76150c47f400d8002001445f8001004e00ec6308003001a350c633830d0026000401180051032257c4b0802910a607fc0e8808312c500364368017003200346df40178002004c00b88ee804300040028021117d008e001802312be000c414800300ce25b4014885f00620022011c005005600cc01a896b1046248c0148023004900d60028067104e203c02d80258126) (ReplayFast.packedGroup 2 0xe00040028021000615540008005117e20240058809001e00a400680091079003e006802f116500360008c8b153e07ac100808500be038a001c0210005002e01c88ee8007003400580270002000c009803b0022005c00a82f100d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22110 : (runProg 6 (evenMask 217) (s22110,get4 s22110 0) p22110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h37 h50 h51 h54 h57 h69 h74 h75 h85 h101 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u16 := (R (R (R (R Z6261 u11 11) u37 37) u75 75) u101 101)
  have u80 := (R (R (R (R Z6262 u11 11) u37 37) u75 75) u101 101)
  have u64 := (R (R (R (R Z6263 u11 11) u37 37) u75 75) u101 101)
  have u128 := (R (R (R (R Z6264 u11 11) u37 37) u75 75) u101 101)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s22110 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6765 u11 11) u75 75),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1148,(R u112 Z2065 112),(R Z3131 u57 57)⟩,⟨⟨Z261,Z7088,Z261,Z261⟩,Z1342,(R u112 Z2287 112),Z3467⟩,⟨⟨(R u74 Z497 74),(R (R (R (R Z7375 u11 11) u37 37) u75 75) u101 101),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u32 Z1530 32),(R u113 Z2518 113),Z3769⟩,⟨⟨(R Z933 u81 81),(R (R Z7774 u37 37) u101 101),(R Z933 u81 81),(R Z933 u81 81)⟩,(R (R Z1788 u3 3) u51 51),(R u113 Z2921 113),Z4299⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6839,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u119 Z1192 119),Z2134,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z308,(R (R Z7149 u37 37) u101 101),Z308,Z308⟩,Z1397,(R Z2346 u101 101),Z3538⟩,⟨⟨(R (R Z616 u75 75) u80 80),(R (R Z7514 u37 37) u101 101),(R (R Z616 u75 75) u80 80),(R (R Z616 u75 75) u80 80)⟩,(R u32 Z1574 32),(R u113 Z2616 113),Z3850⟩,⟨⟨Z990,Z7842,Z990,Z990⟩,Z1828,(R (R Z2967 u50 50) u57 57),Z4452⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6930 u11 11) u75 75),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1238 96),(R u74 Z2180 74),Z3319⟩,⟨⟨(R Z348 u69 69),(R (R Z7313 u11 11) u75 75),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1444 96),(R u48 Z2403 48),Z3615⟩,⟨⟨(R u74 Z702 74),(R (R Z7589 u37 37) u101 101),(R u74 Z702 74),(R u74 Z702 74)⟩,Z1624,Z2675,Z3954⟩,⟨Z1023,Z1865,Z3018,Z4613⟩⟩,⟨⟨⟨Z176,(R (R Z7010 u37 37) u101 101),Z176,Z176⟩,(R Z1301 u81 81),(R Z2239 u75 75),Z3359⟩,⟨⟨Z392,(R (R Z7353 u11 11) u75 75),Z392,Z392⟩,Z1499,(R u112 Z2437 112),Z3697⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7706 u37 37) u101 101),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1712,(R u54 (R Z2757 u50 50) 54),Z4043⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z1995,Z3067,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z6771 u11 11) u37 37) u75 75) u101 101),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1174 u21 21) u55 55),(R u112 Z2073 112),Z3143⟩,⟨⟨Z270,Z7119,Z270,Z270⟩,(R u74 Z1349 74),(R Z2317 u37 37),Z3493⟩,⟨⟨(R u74 Z506 74),(R (R Z7386 u11 11) u75 75),(R u74 Z506 74),(R u74 Z506 74)⟩,(R u32 Z1534 32),(R u113 Z2552 113),Z3793⟩,⟨⟨(R Z958 u51 51),Z7794,(R Z958 u51 51),(R Z958 u51 51)⟩,Z1798,(R u113 Z2930 113),Z4337⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6856 u37 37) u101 101),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1209 32),Z2144,(R (R Z3235 u55 55) u64 64)⟩,⟨⟨Z316,Z7155,Z316,Z316⟩,(R Z1407 u75 75),(R u48 Z2361 48),Z3553⟩,⟨⟨(R Z641 u9 9),Z7537,(R Z641 u9 9),(R Z641 u9 9)⟩,(R u32 Z1580 32),Z2646,Z3856⟩,⟨Z998,Z1846,Z2985,Z4505⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z6951 u37 37) u101 101),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u96 Z1245 96),Z2189,Z3323⟩,⟨⟨Z353,(R (R Z7322 u11 11) u75 75),Z353,Z353⟩,(R u96 Z1451 96),(R u48 Z2408 48),Z3632⟩,⟨⟨(R u74 Z714 74),(R (R Z7606 u37 37) u101 101),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u96 Z1645 96),Z2679,Z3987⟩,⟨Z1028,Z1869,(R (R Z3025 u51 51) u57 57),Z4663⟩⟩,⟨⟨⟨Z187,Z7019,Z187,Z187⟩,(R Z1306 u81 81),(R u48 Z2253 48),Z3382⟩,⟨⟨(R Z403 u80 80),(R (R Z7359 u11 11) u75 75),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1504,(R u112 Z2474 112),Z3704⟩,⟨⟨Z897,Z7732,Z897,Z897⟩,Z1749,(R u119 Z2823 119),Z4169⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u119 Z2020 119),Z3088,Z5358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6807,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u119 Z1181 119),(R (R Z2107 u9 9) u57 57),(R Z3155 u117 117)⟩,⟨⟨Z289,Z7125,Z289,Z289⟩,Z1360,Z2331,Z3500⟩,⟨⟨(R u74 Z510 74),(R (R Z7436 u37 37) u101 101),(R u74 Z510 74),(R u74 Z510 74)⟩,(R u96 Z1549 96),(R u119 (R u113 Z2602 113) 119),Z3800⟩,⟨⟨Z967,(R (R Z7801 u37 37) u101 101),Z967,Z967⟩,Z1812,(R u113 Z2937 113),Z4359⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z6862 u37 37) u101 101),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u32 Z1216 32),Z2167,(R u119 Z3251 119)⟩,⟨⟨Z331,(R (R Z7297 u11 11) u75 75),Z331,Z331⟩,(R Z1412 u75 75),(R u112 Z2378 112),Z3561⟩,⟨⟨Z656,(R (R Z7544 u37 37) u101 101),Z656,Z656⟩,(R u96 Z1601 96),(R (R Z2652 u50 50) u51 51),Z3868⟩,⟨Z1011,Z1852,Z2994,Z4577⟩⟩,⟨⟨⟨Z160,Z6983,Z160,Z160⟩,(R (R Z1278 u9 9) u57 57),Z2218,Z3328⟩,⟨⟨(R Z378 u16 16),(R (R Z7330 u11 11) u75 75),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u96 Z1458 96),(R u112 Z2429 112),Z3641⟩,⟨⟨Z764,Z7688,Z764,Z764⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u54 Z2742 54),Z4017⟩,⟨Z1034,Z1963,Z3046,Z4697⟩⟩,⟨⟨⟨Z191,(R (R (R (R Z7060 u11 11) u37 37) u75 75) u101 101),Z191,Z191⟩,(R Z1331 u10 10),(R u112 Z2273 112),Z3397⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z7363 u11 11) u75 75),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u85 Z1510 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3737⟩,⟨⟨(R Z908 u50 50),(R (R Z7745 u37 37) u101 101),(R Z908 u50 50),(R Z908 u50 50)⟩,Z1755,(R u119 (R Z2836 u117 117) 119),Z4233⟩,⟨(R u85 Z1122 85),(R Z2025 u101 101),(R Z3101 u128 128),(R (R Z6715 u11 11) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z6831 u37 37) u101 101),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1188 85),Z2122,(R u54 Z3163 54)⟩,⟨⟨(R Z296 u69 69),Z7138,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1381 u11 11),Z2340,Z3510⟩,⟨⟨(R u74 Z605 74),(R (R Z7493 u37 37) u101 101),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u96 Z1559 96),(R u119 (R u113 Z2612 113) 119),Z3830⟩,⟨⟨(R Z985 u81 81),(R (R Z7807 u37 37) u101 101),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1817,Z2958,Z4401⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z6922 u11 11) u75 75),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u96 Z1229 96),(R u74 Z2171 74),Z3256⟩,⟨⟨Z335,(R (R Z7309 u11 11) u75 75),Z335,Z335⟩,(R u32 Z1424 32),(R u112 Z2388 112),Z3575⟩,⟨⟨(R Z669 u69 69),(R (R Z7580 u37 37) u101 101),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1605 96),Z2671,Z3880⟩,⟨Z1018,Z1857,Z2998,Z4589⟩⟩,⟨⟨⟨Z172,(R (R Z6993 u37 37) u101 101),Z172,Z172⟩,Z1287,Z2229,Z3351⟩,⟨⟨Z383,(R (R Z7347 u11 11) u75 75),Z383,Z383⟩,Z1485,(R u112 Z2433 112),Z3649⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z7699,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,(R u49 (R u1 Z1679 1) 49),(R u54 Z2749 54),Z4031⟩,⟨Z1039,(R (R Z1973 u101 101) u118 118),Z3050,Z4711⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7066 u11 11) u75 75),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1337,(R u112 Z2280 112),Z3446⟩,⟨⟨(R u65 Z452 65),(R (R Z7369 u11 11) u75 75),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1519,(R u113 Z2508 113),Z3761⟩,⟨⟨Z927,Z7758,Z927,Z927⟩,Z1761,(R u119 Z2872 119),Z4255⟩,⟨(R u85 Z1129 85),(R u48 Z2050 48),Z3109,Z6734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6768 u11 11) u75 75),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1169 u21 21),(R u112 Z2067 112),Z3134⟩,⟨⟨Z263,Z7096,Z263,Z263⟩,(R u74 Z1343 74),Z2295,Z3488⟩,⟨⟨(R u74 Z501 74),(R (R (R (R Z7376 u11 11) u37 37) u75 75) u101 101),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u32 Z1531 32),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3771⟩,⟨⟨(R Z934 u81 81),(R (R Z7775 u37 37) u101 101),(R Z934 u81 81),(R Z934 u81 81)⟩,(R (R Z1789 u3 3) u51 51),(R u113 Z2924 113),Z4303⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6840 u37 37) u101 101),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u119 Z1193 119),Z2135,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z309,(R (R Z7150 u37 37) u101 101),Z309,Z309⟩,Z1399,(R Z2347 u101 101),Z3539⟩,⟨⟨Z618,(R (R Z7523 u37 37) u101 101),Z618,Z618⟩,(R u32 Z1575 32),(R u113 Z2617 113),Z3852⟩,⟨Z992,Z1834,(R (R Z2968 u50 50) u57 57),Z4463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6932,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1241 96),(R u74 Z2181 74),Z3320⟩,⟨⟨(R Z349 u69 69),(R (R Z7317 u11 11) u75 75),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1445 96),(R u48 Z2405 48),Z3617⟩,⟨⟨(R u74 Z703 74),Z7594,(R u74 Z703 74),(R u74 Z703 74)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),Z2676,Z3973⟩,⟨Z1024,Z1866,(R (R Z3020 u51 51) u57 57),Z4629⟩⟩,⟨⟨⟨Z180,(R (R Z7013 u37 37) u101 101),Z180,Z180⟩,(R Z1302 u81 81),(R Z2240 u75 75),Z3372⟩,⟨⟨Z395,(R (R (R (R Z7354 u11 11) u37 37) u75 75) u101 101),Z395,Z395⟩,(R u85 Z1500 85),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3699⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7709 u37 37) u101 101),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1735 u50 50),(R u54 (R Z2759 u50 50) 54),Z4101⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z2002 u55 55),Z3080,Z4889⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),(R (R Z6773 u11 11) u75 75),(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,(R u85 Z1175 85),(R u112 Z2074 112),Z3147⟩,⟨⟨Z272,(R (R Z7120 u37 37) u101 101),Z272,Z272⟩,(R u74 Z1350 74),(R Z2319 u37 37),Z3495⟩,⟨⟨(R u74 Z507 74),(R (R Z7396 u11 11) u75 75),(R u74 Z507 74),(R u74 Z507 74)⟩,(R u96 Z1546 96),(R u113 Z2556 113),Z3794⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z7796,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z1799,(R u113 Z2933 113),Z4349⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z6857 u37 37) u101 101),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u32 Z1210 32),Z2157,(R (R Z3236 u55 55) u64 64)⟩,⟨⟨Z320,Z7160,Z320,Z320⟩,(R Z1409 u75 75),(R u112 Z2375 112),Z3555⟩,⟨⟨(R Z643 u9 9),(R (R Z7539 u37 37) u101 101),(R Z643 u9 9),(R Z643 u9 9)⟩,(R u32 Z1581 32),Z2647,Z3857⟩,⟨Z999,Z1847,Z2986,Z4533⟩⟩,⟨⟨⟨Z141,Z6960,Z141,Z141⟩,(R u96 Z1247 96),Z2200,Z3325⟩,⟨⟨Z354,(R (R Z7323 u11 11) u75 75),Z354,Z354⟩,(R u96 Z1452 96),(R u48 Z2409 48),Z3633⟩,⟨⟨(R u74 Z715 74),(R (R Z7609 u37 37) u101 101),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u96 Z1648 96),Z2680,Z3993⟩,⟨Z1029,Z1870,Z3035,Z4667⟩⟩,⟨⟨⟨Z188,(R (R Z7055 u11 11) u75 75),Z188,Z188⟩,Z1307,(R u48 Z2255 48),Z3385⟩,⟨⟨(R Z404 u80 80),(R (R Z7360 u11 11) u75 75),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1506 85),(R u112 Z2477 112),Z3706⟩,⟨⟨(R Z905 u50 50),(R (R Z7733 u37 37) u101 101),(R Z905 u50 50),(R Z905 u50 50)⟩,Z1750,(R u119 Z2833 119),Z4181⟩,⟨Z1095,Z2021,Z3092,Z5403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6815,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1185 85),(R (R Z2108 u9 9) u57 57),(R Z3156 u117 117)⟩,⟨⟨Z293,Z7126,Z293,Z293⟩,Z1362,Z2333,Z3503⟩,⟨⟨(R u74 Z511 74),(R (R Z7445 u37 37) u101 101),(R u74 Z511 74),(R u74 Z511 74)⟩,(R u96 Z1556 96),(R u113 Z2603 113),Z3810⟩,⟨⟨Z968,(R (R Z7802 u37 37) u101 101),Z968,Z968⟩,Z1813,(R u113 Z2939 113),Z4361⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6893 u37 37) u101 101),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1218 32),Z2168,(R u119 Z3252 119)⟩,⟨⟨Z332,(R (R (R (R Z7299 u11 11) u37 37) u75 75) u101 101),Z332,Z332⟩,Z1413,(R u112 Z2385 112),Z3564⟩,⟨⟨Z660,(R (R Z7545 u37 37) u101 101),Z660,Z660⟩,(R u96 Z1602 96),Z2664,Z3869⟩,⟨Z1012,Z1853,Z2995,Z4579⟩⟩,⟨⟨⟨Z161,(R (R Z6984 u37 37) u101 101),Z161,Z161⟩,(R (R Z1279 u9 9) u57 57),Z2223,Z3333⟩,⟨⟨(R Z379 u16 16),(R (R Z7343 u11 11) u75 75),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1466,(R u112 Z2430 112),Z3642⟩,⟨⟨Z765,(R (R Z7689 u37 37) u101 101),Z765,Z765⟩,Z1659,(R u54 Z2743 54),Z4023⟩,⟨Z1035,Z1968,Z3047,Z4701⟩⟩,⟨⟨⟨Z192,(R (R Z7061 u11 11) u75 75),Z192,Z192⟩,(R Z1333 u10 10),(R u112 Z2274 112),Z3433⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z7364 u11 11) u75 75),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1511,(R u49 Z2500 49),Z3741⟩,⟨⟨Z920,(R (R Z7746 u37 37) u101 101),Z920,Z920⟩,Z1756,(R u119 (R Z2837 u117 117) 119),Z4236⟩,⟨(R u85 Z1124 85),(R u48 Z2035 48),(R Z3103 u128 128),Z6720⟩⟩⟩,⟨⟨⟨⟨Z35,Z6833,Z35,Z35⟩,(R u119 (R u85 Z1189 85) 119),Z2130,Z3190⟩,⟨⟨(R Z298 u69 69),Z7139,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1388,(R Z2342 u101 101),Z3514⟩,⟨⟨(R u74 Z606 74),Z7498,(R u74 Z606 74),(R u74 Z606 74)⟩,(R u96 Z1560 96),(R u119 (R u113 Z2613 113) 119),Z3842⟩,⟨⟨(R Z986 u81 81),(R (R Z7815 u37 37) u101 101),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1818,Z2959,Z4404⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6923 u11 11) u75 75),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1232 96),(R u74 Z2172 74),(R Z3260 u128 128)⟩,⟨⟨Z343,(R (R Z7310 u11 11) u75 75),Z343,Z343⟩,(R u32 Z1425 32),(R u112 Z2389 112),Z3591⟩,⟨⟨(R Z670 u69 69),Z7582,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1606 96),Z2672,Z3881⟩,⟨Z1019,Z1858,Z2999,Z4601⟩⟩,⟨⟨⟨Z173,Z6994,Z173,Z173⟩,Z1290,Z2232,Z3352⟩,⟨⟨Z385,(R (R Z7350 u11 11) u75 75),Z385,Z385⟩,(R Z1487 u21 21),(R u112 Z2434 112),Z3651⟩,⟨⟨(R Z774 u80 80),Z7702,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),(R u54 Z2750 54),Z4035⟩,⟨Z1040,(R (R Z1974 u101 101) u118 118),Z3051,Z4713⟩⟩,⟨⟨⟨(R u1 Z205 1),Z7068,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1338,(R u112 Z2281 112),Z3452⟩,⟨⟨(R u74 Z488 74),(R (R (R (R Z7370 u11 11) u37 37) u75 75) u101 101),(R u74 Z488 74),(R u74 Z488 74)⟩,(R u32 Z1520 32),(R u113 Z2509 113),Z3763⟩,⟨⟨(R Z930 u81 81),(R (R Z7769 u37 37) u101 101),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1762,(R u119 Z2873 119),Z4275⟩,⟨Z1133,(R u112 Z2058 112),Z3121,Z6737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6769 u11 11) u75 75),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1170 u21 21) u55 55),(R u112 Z2070 112),Z3135⟩,⟨⟨Z267,(R (R Z7099 u37 37) u101 101),Z267,Z267⟩,(R u74 Z1347 74),Z2308,Z3489⟩,⟨⟨(R u74 Z503 74),(R (R Z7377 u11 11) u75 75),(R u74 Z503 74),(R u74 Z503 74)⟩,(R u32 Z1532 32),(R u113 Z2550 113),Z3773⟩,⟨⟨Z936,Z7781,Z936,Z936⟩,(R (R Z1791 u3 3) u51 51),(R u113 Z2927 113),Z4307⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6841,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1201,Z2136,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z310,(R (R Z7151 u37 37) u101 101),Z310,Z310⟩,Z1401,(R u48 Z2349 48),Z3540⟩,⟨⟨Z621,Z7525,Z621,Z621⟩,(R u32 Z1576 32),Z2628,Z3854⟩,⟨Z993,Z1844,(R (R Z2970 u50 50) u57 57),Z4492⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6935,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1242 96),(R u74 Z2182 74),Z3321⟩,⟨⟨(R Z350 u69 69),(R (R Z7318 u11 11) u75 75),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1446 96),(R u48 Z2406 48),Z3619⟩,⟨⟨Z705,(R (R Z7597 u37 37) u101 101),Z705,Z705⟩,(R u96 Z1643 96),Z2677,Z3981⟩,⟨Z1025,Z1867,(R (R Z3021 u51 51) u57 57),Z4632⟩⟩,⟨⟨⟨Z184,(R (R Z7014 u37 37) u101 101),Z184,Z184⟩,(R Z1304 u81 81),(R Z2241 u75 75),Z3373⟩,⟨⟨(R Z400 u80 80),(R (R Z7355 u11 11) u75 75),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1501 85),(R u112 Z2472 112),Z3701⟩,⟨⟨Z883,(R (R Z7710 u37 37) u101 101),Z883,Z883⟩,(R Z1736 u50 50),(R u119 Z2821 119),Z4113⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u119 Z2009 119),Z3086,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6777 u11 11) u75 75),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1177 85),(R u112 Z2076 112),(R Z3152 u117 117)⟩,⟨⟨Z285,Z7121,Z285,Z285⟩,(R u74 Z1353 74),Z2327,Z3496⟩,⟨⟨(R u74 Z508 74),(R (R Z7403 u37 37) u101 101),(R u74 Z508 74),(R u74 Z508 74)⟩,(R u96 Z1547 96),(R u113 Z2557 113),Z3797⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z7797 u37 37) u101 101),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,Z1800,(R u113 Z2934 113),Z4352⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6860 u37 37) u101 101),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1212 32),Z2164,(R u119 Z3248 119)⟩,⟨⟨(R Z322 u3 3),Z7161,(R Z322 u3 3),(R Z322 u3 3)⟩,(R Z1410 u75 75),(R u112 Z2376 112),Z3559⟩,⟨⟨Z647,(R (R Z7540 u37 37) u101 101),Z647,Z647⟩,(R u96 Z1599 96),Z2648,Z3861⟩,⟨Z1005,Z1848,Z2988,Z4569⟩⟩,⟨⟨⟨Z158,(R (R Z6963 u37 37) u101 101),Z158,Z158⟩,Z1254,Z2203,Z3326⟩,⟨⟨Z356,(R (R (R (R Z7324 u11 11) u37 37) u75 75) u101 101),Z356,Z356⟩,(R u96 Z1456 96),(R u48 Z2411 48),Z3637⟩,⟨⟨(R Z721 u80 80),(R (R Z7610 u37 37) u101 101),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u96 Z1649 96),(R u54 (R u49 Z2686 49) 54),Z4009⟩,⟨Z1030,Z1924,Z3038,Z4673⟩⟩,⟨⟨⟨Z189,(R (R Z7057 u11 11) u75 75),Z189,Z189⟩,Z1316,(R u48 Z2260 48),Z3394⟩,⟨⟨(R Z405 u80 80),(R (R Z7361 u11 11) u75 75),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1507 85),(R u112 Z2478 112),Z3710⟩,⟨⟨(R Z906 u50 50),(R (R Z7741 u37 37) u101 101),(R Z906 u50 50),(R Z906 u50 50)⟩,Z1751,(R u119 (R Z2834 u117 117) 119),Z4191⟩,⟨(R u54 Z1114 54),(R u119 Z2022 119),Z3093,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6829,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1186 85),(R (R Z2109 u9 9) u57 57),(R Z3157 u117 117)⟩,⟨⟨(R Z294 u69 69),(R (R Z7129 u37 37) u101 101),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1371,Z2334,Z3505⟩,⟨⟨Z565,Z7447,Z565,Z565⟩,(R u96 Z1557 96),(R u113 Z2604 113),Z3813⟩,⟨⟨(R Z983 u81 81),(R (R Z7805 u37 37) u101 101),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1814,Z2942,Z4363⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6917 u11 11) u75 75),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1219 32),(R u74 Z2169 74),Z3253⟩,⟨⟨Z333,(R (R Z7301 u11 11) u75 75),Z333,Z333⟩,(R u32 Z1414 32),(R u112 Z2386 112),Z3566⟩,⟨⟨(R Z665 u69 69),Z7578,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1603 96),Z2666,Z3870⟩,⟨Z1016,Z1854,Z2996,Z4581⟩⟩,⟨⟨⟨(R Z164 u3 3),Z6985,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z1280 u9 9) u57 57),Z2226,Z3335⟩,⟨⟨Z380,(R (R Z7344 u11 11) u75 75),Z380,Z380⟩,Z1472,(R u112 Z2431 112),Z3644⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z7691,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,(R u49 (R u1 Z1669 1) 49),(R u54 Z2744 54),Z4027⟩,⟨Z1036,(R (R Z1971 u101 101) u118 118),Z3048,Z4705⟩⟩,⟨⟨⟨Z193,(R (R Z7062 u11 11) u75 75),Z193,Z193⟩,Z1335,(R u112 Z2275 112),Z3434⟩,⟨⟨(R u65 Z449 65),(R (R Z7367 u11 11) u75 75),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1512 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3756⟩,⟨⟨Z921,(R (R Z7747 u37 37) u101 101),Z921,Z921⟩,Z1759,(R u119 (R Z2839 u117 117) 119),Z4243⟩,⟨(R u85 Z1126 85),(R u48 Z2039 48),(R Z3104 u128 128),(R (R Z6723 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6836,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u119 (R u85 Z1190 85) 119),Z2131,Z3191⟩,⟨⟨Z300,(R (R Z7145 u37 37) u101 101),Z300,Z300⟩,Z1390,(R Z2343 u101 101),Z3528⟩,⟨⟨(R u74 Z607 74),Z7499,(R u74 Z607 74),(R u74 Z607 74)⟩,(R u96 Z1561 96),(R u119 (R u113 Z2614 113) 119),Z3847⟩,⟨⟨(R Z988 u81 81),(R (R Z7816 u37 37) u101 101),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1821,Z2962,Z4415⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z6924 u11 11) u37 37) u75 75) u101 101),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1235 96),(R u74 Z2177 74),Z3317⟩,⟨⟨Z344,(R (R Z7311 u11 11) u75 75),Z344,Z344⟩,(R u32 Z1431 32),(R u112 Z2390 112),Z3613⟩,⟨⟨Z671,Z7585,Z671,Z671⟩,(R u96 Z1607 96),Z2673,Z3884⟩,⟨Z1021,Z1859,Z3006,Z4605⟩⟩,⟨⟨⟨Z174,(R (R Z7001 u37 37) u101 101),Z174,Z174⟩,Z1293,(R Z2237 u75 75),Z3353⟩,⟨⟨Z386,(R (R Z7351 u11 11) u75 75),Z386,Z386⟩,(R u85 Z1497 85),(R u112 Z2435 112),Z3656⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z7704,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,(R u113 (R u65 Z1701 65) 113),(R u54 Z2754 54),Z4039⟩,⟨Z1041,(R (R Z1975 u101 101) u118 118),Z3052,Z4723⟩⟩,⟨⟨⟨Z247,Z7069,Z247,Z247⟩,(R u74 Z1339 74),(R u112 Z2285 112),Z3454⟩,⟨⟨(R u74 Z489 74),(R (R (R (R Z7371 u11 11) u37 37) u75 75) u101 101),(R u74 Z489 74),(R u74 Z489 74)⟩,(R u32 Z1522 32),(R u113 Z2512 113),Z3765⟩,⟨⟨(R Z931 u81 81),(R (R Z7770 u37 37) u101 101),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1763,(R u119 Z2876 119),Z4293⟩,⟨Z1138,(R u112 Z2061 112),(R Z3126 u57 57),(R (R Z6740 u37 37) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z6770 u11 11) u75 75),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1171 u21 21) u55 55),(R u112 Z2071 112),Z3141⟩,⟨⟨Z269,Z7106,Z269,Z269⟩,Z1348,Z2314,Z3491⟩,⟨⟨(R u74 Z504 74),(R (R Z7385 u11 11) u75 75),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u32 Z1533 32),(R u113 Z2551 113),Z3774⟩,⟨⟨Z941,Z7785,Z941,Z941⟩,Z1796,(R u113 Z2928 113),Z4333⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6848 u37 37) u101 101),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1206 32),Z2141,Z3211⟩,⟨⟨Z315,Z7152,Z315,Z315⟩,Z1404,(R u48 Z2359 48),Z3542⟩,⟨⟨Z622,(R (R Z7531 u37 37) u101 101),Z622,Z622⟩,(R u32 Z1577 32),Z2645,Z3855⟩,⟨Z996,Z1845,(R (R Z2971 u50 50) u57 57),Z4493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6946,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1244 96),Z2183,Z3322⟩,⟨⟨(R Z352 u69 69),(R (R Z7321 u11 11) u75 75),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1450 96),(R u48 Z2407 48),Z3620⟩,⟨⟨Z706,(R (R Z7605 u37 37) u101 101),Z706,Z706⟩,(R u96 Z1644 96),Z2678,Z3985⟩,⟨Z1027,Z1868,(R (R Z3023 u51 51) u57 57),Z4643⟩⟩,⟨⟨⟨Z186,(R (R Z7015 u37 37) u101 101),Z186,Z186⟩,(R Z1305 u81 81),(R u48 Z2243 48),Z3375⟩,⟨⟨(R Z401 u80 80),(R (R Z7356 u11 11) u75 75),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1503 85),(R u112 Z2473 112),Z3703⟩,⟨⟨Z894,(R (R Z7711 u37 37) u101 101),Z894,Z894⟩,(R Z1737 u50 50),(R u119 Z2822 119),Z4115⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2010,Z3087,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6798 u37 37) u101 101),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u119 (R u85 Z1178 85) 119),Z2084,(R Z3153 u117 117)⟩,⟨⟨Z287,Z7122,Z287,Z287⟩,Z1355,Z2328,Z3498⟩,⟨⟨(R u74 Z509 74),(R (R Z7415 u37 37) u101 101),(R u74 Z509 74),(R u74 Z509 74)⟩,(R u96 Z1548 96),(R u113 Z2558 113),Z3799⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z7800 u37 37) u101 101),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z1808,(R u113 Z2936 113),Z4353⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6861 u37 37) u101 101),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1215 32),(R u74 Z2166 74),Z3250⟩,⟨⟨(R Z323 u3 3),(R (R Z7296 u11 11) u75 75),(R Z323 u3 3),(R Z323 u3 3)⟩,(R Z1411 u75 75),(R u112 Z2377 112),Z3560⟩,⟨⟨Z650,(R (R Z7543 u37 37) u101 101),Z650,Z650⟩,(R u96 Z1600 96),(R (R Z2651 u50 50) u51 51),Z3866⟩,⟨Z1010,Z1850,Z2993,Z4575⟩⟩,⟨⟨⟨Z159,Z6982,Z159,Z159⟩,Z1255,Z2217,Z3327⟩,⟨⟨(R Z377 u16 16),(R (R Z7325 u11 11) u75 75),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 Z1457 96),(R u112 Z2428 112),Z3639⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R (R Z7611 u37 37) u101 101),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,(R u96 Z1652 96),(R u54 Z2737 54),Z4011⟩,⟨Z1031,(R u54 Z1943 54),Z3044,Z4693⟩⟩,⟨⟨⟨Z190,(R (R Z7059 u11 11) u75 75),Z190,Z190⟩,(R Z1328 u10 10),(R u112 Z2269 112),Z3395⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R (R Z7362 u11 11) u37 37) u75 75) u101 101),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u85 Z1509 85),(R u112 Z2481 112),Z3735⟩,⟨⟨(R Z907 u50 50),(R (R Z7742 u37 37) u101 101),(R Z907 u50 50),(R Z907 u50 50)⟩,Z1754,(R u119 (R Z2835 u117 117) 119),Z4197⟩,⟨(R Z1116 u21 21),(R u119 Z2023 119),(R Z3099 u128 128),Z5678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6830,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u119 (R u85 Z1187 85) 119),Z2110,Z3158⟩,⟨⟨(R Z295 u69 69),(R (R Z7137 u37 37) u101 101),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1375,Z2337,Z3506⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z7453 u37 37) u101 101),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R u96 Z1558 96),(R u113 Z2605 113),Z3823⟩,⟨⟨(R Z984 u81 81),(R (R Z7806 u37 37) u101 101),(R Z984 u81 81),(R Z984 u81 81)⟩,Z1815,Z2946,Z4388⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z6921 u11 11) u75 75),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u32 Z1221 32),Z2170,(R u119 Z3255 119)⟩,⟨⟨Z334,(R (R Z7307 u11 11) u75 75),Z334,Z334⟩,(R u32 Z1419 32),(R u112 Z2387 112),Z3569⟩,⟨⟨(R Z666 u69 69),Z7579,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1604 96),Z2670,Z3875⟩,⟨Z1017,Z1856,Z2997,Z4583⟩⟩,⟨⟨⟨(R Z165 u3 3),Z6986,(R Z165 u3 3),(R Z165 u3 3)⟩,Z1281,Z2227,Z3339⟩,⟨⟨Z382,(R (R (R (R Z7345 u11 11) u37 37) u75 75) u101 101),Z382,Z382⟩,Z1478,(R u112 Z2432 112),Z3647⟩,⟨⟨(R (R Z772 u75 75) u80 80),(R (R Z7697 u37 37) u101 101),(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,(R u49 (R u1 Z1675 1) 49),(R u54 Z2748 54),Z4029⟩,⟨Z1038,(R Z1972 u101 101),Z3049,Z4708⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7065 u11 11) u75 75),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u74 Z1336 74),(R u112 Z2279 112),Z3445⟩,⟨⟨(R u65 Z450 65),(R (R Z7368 u11 11) u75 75),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1515,(R u113 Z2506 113),Z3759⟩,⟨⟨Z922,Z7757,Z922,Z922⟩,Z1760,Z2840,Z4247⟩,⟨(R u85 Z1127 85),(R u48 Z2048 48),Z3105,Z6724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6838,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1191,Z2133,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z304,(R (R Z7146 u37 37) u101 101),Z304,Z304⟩,Z1395,(R Z2345 u101 101),Z3536⟩,⟨⟨Z611,Z7500,Z611,Z611⟩,(R u32 Z1573 32),(R u113 Z2615 113),Z3848⟩,⟨⟨Z989,(R (R Z7817 u37 37) u101 101),Z989,Z989⟩,Z1822,Z2965,Z4449⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6929 u11 11) u75 75),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1236 96),(R u74 Z2178 74),Z3318⟩,⟨⟨(R Z347 u69 69),(R (R (R (R Z7312 u11 11) u37 37) u75 75) u101 101),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u96 Z1440 96),Z2401,Z3614⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z7587,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,(R u96 Z1608 96),Z2674,Z3886⟩,⟨Z1022,Z1860,Z3009,Z4611⟩⟩,⟨⟨⟨Z175,(R (R Z7009 u37 37) u101 101),Z175,Z175⟩,Z1296,(R Z2238 u75 75),Z3357⟩,⟨⟨Z391,(R (R Z7352 u11 11) u75 75),Z391,Z391⟩,Z1498,(R u112 Z2436 112),Z3686⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7705 u37 37) u101 101),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u113 (R u65 Z1705 65) 113),(R u54 (R Z2756 u50 50) 54),Z4041⟩,⟨(R u85 Z1070 85),Z1977,Z3054,Z4770⟩⟩,⟨⟨⟨Z250,Z7082,Z250,Z250⟩,(R u74 Z1341 74),(R u112 Z2286 112),Z3465⟩,⟨⟨(R u74 Z491 74),(R (R (R (R Z7374 u11 11) u37 37) u75 75) u101 101),(R u74 Z491 74),(R u74 Z491 74)⟩,(R u32 Z1523 32),(R u113 Z2513 113),Z3767⟩,⟨⟨(R Z932 u81 81),(R (R Z7773 u37 37) u101 101),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1765,(R (R Z2892 u118 118) u128 128),Z4296⟩,⟨(R Z1147 u118 118),(R u112 Z2064 112),(R Z3130 u57 57),Z6741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22110 ok22110)
