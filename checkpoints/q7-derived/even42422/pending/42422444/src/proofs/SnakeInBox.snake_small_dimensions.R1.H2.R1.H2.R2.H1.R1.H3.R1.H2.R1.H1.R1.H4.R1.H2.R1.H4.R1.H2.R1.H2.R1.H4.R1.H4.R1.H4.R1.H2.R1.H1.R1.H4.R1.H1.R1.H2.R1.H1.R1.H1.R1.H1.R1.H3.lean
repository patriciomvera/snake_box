import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s12766 : Store4 := (node (node (node (node (node (lf 57349) (lf 128106595131529) (lf 3326251) (lf 639588116256112652)) (node (lf 46732801155093) (lf 65426781003847) (lf 3539327) (lf 891790796242960398)) (node (lf 1315079681447600132) (lf 1777873) (lf 7822320292945868685340) (lf 7919517732)) (node (lf 12416639145) (lf 16980599021) (lf 7822347338732888768584) (lf 1062960570653573194))) (node (node (lf 2617434119) (lf 130305886871749) (lf 3195211) (lf 882782497342373900)) (node (lf 963870386419859607) (lf 16711885001) (lf 8855193839290336739344) (lf 8560199055398266290190)) (node (lf 19998818348) (lf 1639378441600868396) (lf 7895963155152276619294) (lf 1044943972181000242)) (node (lf 12685058221) (lf 3195139) (lf 891789700690919436) (lf 12685058221))) (node (node (lf 1663117) (lf 52232104501263) (lf 3440993) (lf 8781541968785162420236)) (node (lf 120409073901723) (lf 6241820749) (lf 6420178589958019465240) (lf 1071938082557018132)) (node (lf 61026049777679) (lf 62129856946281) (lf 8855256902879259574312) (lf 1071984262045827122)) (node (lf 516129) (lf 3244303) (lf 137447141425185) (lf 516129))) (node (node (lf 43432789811215) (lf 16174948557) (lf 3539313) (lf 7305577264003856629774)) (node (lf 87421577519247) (lf 8523603999) (lf 9298113859841822457880) (lf 891795195094941718)) (node (lf 3959873587) (lf 16913465524) (lf 8855401018067335692328) (lf 8707773038774536716358)) (node (lf 14228750533) (lf 3490079) (lf 74772294025224) (lf 14228750533)))) (node (node (node (lf 4630585349) (lf 181424653697099) (lf 3350935) (lf 639588118403596300)) (node (lf 116558702772373) (lf 122609976533143) (lf 7379382255796850196496) (lf 1071934784022134798)) (node (lf 1324087979945549830) (lf 1908903) (lf 8855364982673246896156) (lf 8781541983078813581350)) (node (lf 1531963) (lf 140204578824415) (lf 8855392028460266979400) (lf 1071984262045827154))) (node (node (lf 22541666230281) (lf 130306155323589) (lf 3457357) (lf 1044912086343630860)) (node (lf 84628054252200188107194376) (lf 52232909840411) (lf 9297978747454954586128) (lf 1071934784022396942)) (node (lf 4094009381) (lf 138554573168812) (lf 7600959365160463040542) (lf 111056177938482)) (node (lf 4228309023) (lf 3293443) (lf 82472029798422) (lf 4228309023))) (node (node (lf 111061010333836) (lf 131405666967755) (lf 3244397) (lf 8781559983183671934988)) (node (lf 85837127663781805736280084) (lf 8389369885) (lf 8855193843688383250456) (lf 8707754996888236507156)) (node (lf 3288670225) (lf 132507192107241) (lf 7896107275837910876200) (lf 130849803452466)) (node (lf 1056817) (lf 3457297) (lf 630578720125583368) (lf 1056817))) (node (node (lf 9961593105864873598982) (lf 6107619411) (lf 3219847) (lf 6124994650483552600078)) (node (lf 270365) (lf 14967070879) (lf 6715371533333206204444) (lf 1071939182068908054)) (node (lf 33538661720085) (lf 69826975031351) (lf 9372026945722454507560) (lf 1062958370959016006)) (node (lf 1468220762355195910) (lf 3227941) (lf 891787498513547272) (lf 1468220762355195910)))) (node (node (node (lf 2483200005) (lf 119860593524939) (lf 3342661) (lf 666609714020384780)) (node (lf 30238650343447) (lf 5973401685) (lf 6198808649475800924176) (lf 8781532962685419290638)) (node (lf 26940786663461) (lf 130857454583974) (lf 8855401011470265925660) (lf 909834881834975282)) (node (lf 8254873627) (lf 1153061708313116862) (lf 8855392031758801862734) (lf 129750291808338))) (node (node (lf 79791760533807327459983364) (lf 8117504253868195217548) (lf 3391829) (lf 882782498282045452)) (node (lf 1269787) (lf 104576584825608357357961290) (lf 8855337954478412857360) (lf 1062927585304739854)) (node (lf 59926403915789) (lf 69826572574799) (lf 6715398561528040243240) (lf 111058593857586)) (node (lf 8523341855) (lf 3482023) (lf 17247649842) (lf 8523341855))) (node (node (lf 9887797121271134789636) (lf 7583965263) (lf 3285391) (lf 76973733462028)) (node (lf 8117288054694580748428) (lf 1826911) (lf 7822320290746845429784) (lf 909808496508747796)) (node (lf 11879686313) (lf 9445818464106941382832) (lf 7896134297435675148328) (lf 909834882371895364)) (node (lf 1515697) (lf 3326229) (lf 7305550239107557474312) (lf 1515697))) (node (node (lf 9346855575561) (lf 48933972254741) (lf 3441021) (lf 693632413443768334)) (node (lf 1319069) (lf 778333) (lf 7895963154052764991516) (lf 84670314594330)) (node (lf 65424633258023) (lf 140204578660539) (lf 8855337970971087274030) (lf 1071965570885075014)) (node (lf 57729259987013) (lf 3227943) (lf 1062924286098554888) (lf 57729259987013)))) (node (node (node (lf 4764803079) (lf 59928551710733) (lf 3342663) (lf 666609718583787532)) (node (lf 118208171548823) (lf 5973385241) (lf 7379409277394614468624) (lf 8707754993589701623822)) (node (lf 57727112224777) (lf 16712016073) (lf 6715371534432717832222) (lf 1071964470836232242)) (node (lf 8389107765) (lf 2105599) (lf 9298239994716249522262) (lf 1071984262582747240))) (node (node (lf 109962438312073) (lf 52232104534087) (lf 3359067) (lf 7453376395475658784780)) (node (lf 1270064576834273307) (lf 138003676356763) (lf 9298122862643030704144) (lf 675621315885056020)) (node (lf 1433647) (lf 1648386740299874350) (lf 9371729708147047514152) (lf 130849266352178)) (node (lf 17114325179) (lf 3244301) (lf 108860308865094) (lf 17114325179))) (node (node (lf 112711552868493) (lf 5436416017) (lf 3408241) (lf 8781713105571002810380)) (node (lf 34636696870927) (lf 8523604055) (lf 7822347312344609701912) (lf 81371779973140)) (node (lf 16174686377) (lf 1007699) (lf 7896161319033439420456) (lf 1071964470836346948)) (node (lf 1459212463857246212) (lf 3244315) (lf 639585921796259848) (lf 1459212463857246212))) (node (node (lf 7674638256168252850316) (lf 121510330671253) (lf 3383707) (lf 7231871352502177021966)) (node (lf 24741763391493) (lf 1827037) (lf 7600878299267658596380) (lf 84670314856474)) (node (lf 3825655849) (lf 14020102025499227553884) (lf 9298122879135705120814) (lf 111058593923146)) (node (lf 57729259986953) (lf 3162411) (lf 8781695088973470040072) (lf 57729259986953))))) (node (node (node (node (lf 17314136068) (lf 8560262142083443769540) (lf 3277107) (lf 7231763265011608305676)) (node (lf 10182836931263069331460) (lf 47834326425623) (lf 5756068777307456864272) (lf 909805195020877838)) (node (lf 1368103) (lf 9445732885817342951584) (lf 7896107269240841109532) (lf 91264968441894)) (node (lf 12416622761) (lf 115457138711704186634616894) (lf 8855365006862502707272) (lf 1071967769908330570))) (node (node (lf 4764917767) (lf 112713566560397) (lf 3244363) (lf 891789696731332620)) (node (lf 117659959279767) (lf 16711884953) (lf 9297915697060171284496) (lf 909805197973864462)) (node (lf 19998916652) (lf 1639371844329504812) (lf 8855193846986918133790) (lf 1062958370958917682)) (node (lf 12685058205) (lf 3227907) (lf 78070828769294) (lf 12685058205))) (node (node (lf 1269903) (lf 61028197523471) (lf 3473761) (lf 891789699952721932)) (node (lf 15944730714125) (lf 8389369941) (lf 7600770210677578252312) (lf 81371779710996)) (node (lf 1450033) (lf 111225898279995991998988336) (lf 9297978760649094119464) (lf 127551268519986)) (node (lf 466993) (lf 3293455) (lf 137447611514962) (lf 466993))) (node (node (lf 43433863553039) (lf 14027432081) (lf 3252619) (lf 7453151216593801478158)) (node (lf 8191210140627843104918) (lf 14967070935) (lf 8855401009271242670104) (lf 909809593604456470)) (node (lf 1378133375436881971) (lf 16913170612) (lf 9298122875837170237480) (lf 8781560015069509140550)) (node (lf 1630279) (lf 3522847) (lf 1071931485487251464) (lf 1630279)))) (node (node (node (lf 1409392645) (lf 181425459003467) (lf 3473729) (lf 8707502790911056789516)) (node (lf 116560313385109) (lf 122060287959238) (lf 7600743184681767469072) (lf 78073244827662)) (node (lf 1324087980348203014) (lf 1958087) (lf 7896161312436369653788) (lf 909818392113397798)) (node (lf 4228341811) (lf 140204578824383) (lf 9298113886230101524552) (lf 127551268520018))) (node (node (lf 40133852274697) (lf 130306155323533) (lf 3359055) (lf 1062926485121548300)) (node (lf 84122774184073) (lf 50033349713947) (lf 7600959357463881646096) (lf 78073245089806)) (node (lf 3020201997) (lf 131957301805228) (lf 7822320294045380313118) (lf 1044946171204288562)) (node (lf 8523341879) (lf 3318163) (lf 5503336481) (lf 8523341879))) (node (node (lf 1155085) (lf 131406606491851) (lf 3309933) (lf 1044912086343893004)) (node (lf 85837127663781805736230924) (lf 14832853205) (lf 9297915701458217795608) (lf 891794097999233044)) (node (lf 7583703081) (lf 132507192107185) (lf 8855337967672552390696) (lf 137447141720114)) (node (lf 96718788214909369626001440) (lf 3490065) (lf 8559919828922833928200) (lf 96718788214909369626001440))) (node (node (lf 10671497359) (lf 1522266157846528083) (lf 3375485) (lf 7305586271203111387150)) (node (lf 270361) (lf 17114587351) (lf 7379454319987958022172) (lf 1062931983351250966)) (node (lf 103366442524820) (lf 16712016089) (lf 9372080988917983051816) (lf 1071965570347974726)) (node (lf 1468220762757849094) (lf 3309861) (lf 909801897023062024) (lf 1468220762757849094)))) (node (node (node (lf 4630814725) (lf 1679437) (lf 3211591) (lf 7305577262904345001996)) (node (lf 47830836387863) (lf 5973401673) (lf 7379400270195359711248) (lf 882783600209592334)) (node (lf 31338833174565) (lf 1908841) (lf 9298239962830412316700) (lf 107757643006002)) (node (lf 138001394393243) (lf 1056895) (lf 9298239990318203011150) (lf 130849803452498))) (node (node (lf 92369178460297) (lf 44535523139655) (lf 3473749) (lf 8560172032700990390284)) (node (lf 50031738724379) (lf 104576584825608357357961242) (lf 9298059812248247402512) (lf 1071934784559497230)) (node (lf 130304007577741) (lf 62129856700463) (lf 7379481348182792060968) (lf 1126010965704917042)) (node (lf 12819325111) (lf 3547567) (lf 10805493810) (lf 12819325111))) (node (node (lf 13758505101) (lf 5436465169) (lf 3309935) (lf 8707908114877520871436)) (node (lf 8117414157133615939724) (lf 6376087639) (lf 7896107267041817853976) (lf 1044916484390404116)) (node (lf 11879686289) (lf 1007735) (lf 8855364989270316662824) (lf 909834884787814468)) (node (lf 9445588753034933305504) (lf 3408153) (lf 639585919380340744) (lf 9445588753034933305504))) (node (node (lf 82209907429036952849072140) (lf 12544200349672429731860) (lf 3473789) (lf 78068681310222)) (node (lf 1319065) (lf 778273) (lf 9297915703657241051164) (lf 882790194863439898)) (node (lf 65424633159703) (lf 139654890217690) (lf 9298059828740921819182) (lf 1044946171204354122)) (node (lf 40136939708425) (lf 3260711) (lf 1071931485487513608) (lf 40136939708425)))) (node (node (node (lf 1543626759) (lf 59928551661581) (lf 3490121) (lf 675616915422625804)) (node (lf 100066162573463) (lf 5973286937) (lf 7379454313390888255504) (lf 8781541969884674048014)) (node (lf 89464347826477860678582280) (lf 16712016041) (lf 7379454321087469649950) (lf 107760058925106)) (node (lf 8389107741) (lf 2105593) (lf 9372081028500401651824) (lf 1071986461606002796))) (node (node (lf 900812294652559497) (lf 61028197556295) (lf 3318163) (lf 891789697536802828)) (node (lf 1270064576834289691) (lf 138003407790235) (lf 9298239956233342550032) (lf 693635711978651668)) (node (lf 3154436111) (lf 17114734831) (lf 7379517376979811090472) (lf 7919517746)) (node (lf 17114325175) (lf 3293453) (lf 129751030005842) (lf 17114325175))) (node (node (lf 112711552966797) (lf 7583965201) (lf 3457393) (lf 1062926485793112076)) (node (lf 52228882915343) (lf 6376054815) (lf 8855364980474223640600) (lf 7305658333195195957270)) (node (lf 16174686353) (lf 1007667) (lf 8855392010868080934952) (lf 107760059039812)) (node (lf 117111747322053) (lf 3277083) (lf 666607517144612872) (lf 117111747322053))) (node (node (lf 7674638256168252833928) (lf 14832803989) (lf 3408255) (lf 8781397854696597929998)) (node (lf 29140078338053) (lf 1827033) (lf 7822239228152575868956) (lf 5503336484)) (node (lf 3825655833) (lf 14020102025499227422780) (lf 9298239972726016966702) (lf 8781695125257353756746)) (node (lf 99135754527527676485877768) (lf 3195179) (lf 1044909888260341768) (lf 99135754527527676485877768))))) (node (node (node (node (lf 872488965) (lf 8560262142083443769480) (lf 3309875) (lf 7305550241306580729868)) (node (lf 10182981059645553156100) (lf 103367511432038939215151126) (lf 5829855753602429288464) (lf 78070828908558)) (node (lf 30239724216359) (lf 1958121) (lf 8855337961075482624028) (lf 91267384360998)) (node (lf 16711622837) (lf 115457138711704186097745982) (lf 9298086864632337252424) (lf 1126010965705277514))) (node (node (lf 4765048839) (lf 130306960629963) (lf 3293515) (lf 909804095509250060)) (node (lf 84628054252200188107210772) (lf 1794139) (lf 7379481334988652527632) (lf 1044913185855520782)) (node (lf 19998916654) (lf 1639378441399271468) (lf 9297915704756752678942) (lf 1071965570347876402)) (node (lf 12684992669) (lf 3252619) (lf 78073983287310) (lf 12684992669))) (node (node (lf 1663119) (lf 100949364644900102929465358) (lf 3514795) (lf 909804096046317580)) (node (lf 33537051025421) (lf 6241820701) (lf 6715371531134182948888) (lf 7453376399873705295892)) (node (lf 7583703087) (lf 111225898279995991730552880) (lf 9371765736944066543656) (lf 1071986461069115442)) (node (lf 1056825) (lf 3375377) (lf 5239505895649074839560) (lf 1056825))) (node (node (lf 43433863667727) (lf 16174948553) (lf 3449251) (lf 666610815679496206)) (node (lf 8191210140627843104910) (lf 14967070927) (lf 9298239960631389061144) (lf 1044917583902031894)) (node (lf 1482805) (lf 8523800631) (lf 9371909852132142661672) (lf 909835984299442246)) (node (lf 47834058006599) (lf 3178789) (lf 74774709944328) (lf 47834058006599)))) (node (node (node (lf 2483134469) (lf 181425459019851) (lf 3547567) (lf 8781289767206029213708)) (node (lf 116560313417877) (lf 999917878962077846) (lf 7895891089861657165840) (lf 882783597793673230)) (node (lf 100067236446375) (lf 1958055) (lf 8855392004271011168284) (lf 91267384623142)) (node (lf 3959840795) (lf 140204578693311) (lf 8855401035659521736776) (lf 1126027458379579474))) (node (node (lf 40134926016521) (lf 130305886822541) (lf 3277139) (lf 1071933684510507020)) (node (lf 119307280507029) (lf 67626072694811) (lf 7822320286348798918672) (lf 8781695092272004923406)) (node (lf 7315234853) (lf 138554371571884) (lf 8855337962174994251806) (lf 1062960569982206002)) (node (lf 4228243487) (lf 3326211) (lf 10805198898) (lf 4228243487))) (node (node (lf 42334217805837) (lf 1712209) (lf 3211631) (lf 1062926485121810444)) (node (lf 86322065875085) (lf 14832853197) (lf 7600842268271616311320) (lf 909808494092828692)) (node (lf 7583703057) (lf 132507057856721) (lf 9298059825442386935848) (lf 891820483862380612)) (node (lf 1564857) (lf 3522833) (lf 630578722541502472) (lf 1564857))) (node (node (lf 927837191354318991) (lf 1744981) (lf 3391869) (lf 7453160223793056235534)) (node (lf 270353) (lf 17114587343) (lf 7600815248872875294748) (lf 747682206042079258)) (node (lf 1499191) (lf 1153058409375531192) (lf 7600959373956556062766) (lf 108859570667590)) (node (lf 1646665) (lf 3162407) (lf 909801899438981128) (lf 1646665)))) (node (node (node (lf 1006706695) (lf 59928551710789) (lf 3227975) (lf 666609716167868428)) (node (lf 47832447000599) (lf 5973401625) (lf 7600761199080276983824) (lf 7453376396575170412558)) (node (lf 22542605918217) (lf 62129453998121) (lf 9372026939125384740892) (lf 1044942872669356082)) (node (lf 138001528610971) (lf 1056893) (lf 8855401042256591503444) (lf 1126030756914511954))) (node (node (lf 109961364504713) (lf 44535523139599) (lf 3359063) (lf 8781532961585907662860)) (node (lf 50031738740763) (lf 138003542139035) (lf 9298086833846011674640) (lf 7305586274501646270484)) (node (lf 130304812884109) (lf 69826438094895) (lf 7822203205952626606120) (lf 127550328815666)) (node (lf 12819325103) (lf 3211529) (lf 17247944754) (lf 12819325103))) (node (node (lf 13758603405) (lf 5436448841) (lf 3342703) (lf 8781695091172493295628)) (node (lf 1302559) (lf 6376087631) (lf 8855337958876459368472) (lf 1062930883168321556)) (node (lf 16174686381) (lf 974931) (lf 9298086847040151207976) (lf 1044942872669470788)) (node (lf 1459208065542299652) (lf 3424537) (lf 8559928836122088685576) (lf 1459208065542299652))) (node (node (lf 82209907429036952849072136) (lf 119311307415701) (lf 3506557) (lf 1062927584633061390)) (node (lf 1319057) (lf 663585) (lf 9371702679952213475356) (lf 1044919782925287450)) (node (lf 93696104730989123407855638) (lf 139654890217658) (lf 9298086850338686091310) (lf 1062960569982271562)) (node (lf 44535120453641) (lf 3309863) (lf 74774710206472) (lf 44535120453641)))) (node (node (node (lf 2617368583) (lf 100344827939109294114947084) (lf 3539273) (lf 693631313932140556)) (node (lf 117658348617879) (lf 16711885015) (lf 7600815242275805528080) (lf 891790799464349710)) (node (lf 1044936280432255142) (lf 1941613) (lf 7600815249972386922526) (lf 909835981346619442)) (node (lf 12685107381) (lf 2105585) (lf 74772293885960) (lf 12685107381))) (node (node (lf 1171597) (lf 43435743043599) (lf 3375457) (lf 8560181039900245147660)) (node (lf 10671595675) (lf 999920078253801626) (lf 7822122132363240767512) (lf 891794094777843732)) (node (lf 7449468967) (lf 17114718415) (lf 7822239234749645635624) (lf 137447141425202)) (node (lf 17114325167) (lf 3326221) (lf 10805493842) (lf 17114325167))) (node (node (lf 1171471) (lf 14027448525) (lf 3482023) (lf 1071933685047869452)) (node (lf 86441664369572614550798358) (lf 8523604047) (lf 7896161310237346398232) (lf 747680007018823702)) (node (lf 3691421747) (lf 679987) (lf 9298113868637915480104) (lf 909835981883523142)) (node (lf 13691846853) (lf 3490077) (lf 693629114908885000) (lf 13691846853))) (node (node (lf 1220629) (lf 14295802005) (lf 3473791) (lf 747675611388231694)) (node (lf 1315075283132653572) (lf 1827025) (lf 8855256896282189807644) (lf 7919255588)) (node (lf 3825639449) (lf 114852675792889672121417788) (lf 9298086854736732602422) (lf 1044946172144058442)) (node (lf 110514274869385) (lf 3244331) (lf 5534662810227242549260) (lf 110514274869385))))) (node (node (node (node (lf 2483101701) (lf 1663051) (lf 3359031) (lf 7453124193896525578252)) (node (lf 98966516727957) (lf 103367511432038939215052822) (lf 6420151563962208682000) (lf 1044913185855258638)) (node (lf 1324083581899038726) (lf 1908935) (lf 9298059818845317169180) (lf 8781532975879558823974)) (node (lf 16711622809) (lf 115457138711701987074490430) (lf 7896161336625625464904) (lf 1062977062656868434))) (node (node (lf 40133315338245) (lf 130305886871693) (lf 3342667) (lf 76971317280780)) (node (lf 84628054252200188107210760) (lf 51133398212635) (lf 9297942718657935556624) (lf 1062927584633438222)) (node (lf 1417261) (lf 138554573168844) (lf 7379481342685233922078) (lf 108859570569266)) (node (lf 4228309039) (lf 3260675) (lf 81369363652628) (lf 4228309039))) (node (node (lf 1663131) (lf 100949364644900102929432590) (lf 3178861) (lf 8560199054298754662412)) (node (lf 51129237069837) (lf 6241755165) (lf 7895963151853741735960) (lf 891794095583313940)) (node (lf 7583703085) (lf 111225898279994892218925104) (lf 7600959370658021179432) (lf 129750291808306)) (node (lf 401441) (lf 3440913) (lf 630578717978099720) (lf 401441))) (node (node (lf 9961593105863934074886) (lf 6107603027) (lf 3187075) (lf 666610818095415310)) (node (lf 270367) (lf 17114587355) (lf 7600770212876601507868) (lf 1062931982679949334)) (node (lf 29140480991253) (lf 7986667575) (lf 9298239969427482083368) (lf 1044943972181098566)) (node (lf 1468216364308684806) (lf 3195173) (lf 882780299258789896) (lf 1468216364308684806)))) (node (node (node (lf 4630618117) (lf 120410416455883) (lf 3178821) (lf 639588120819515404)) (node (lf 1237015) (lf 1777753) (lf 9297843639466133225488) (lf 8560172033800502018062)) (node (lf 1384489) (lf 1630375) (lf 9371900838335818137628) (lf 1071947978699030566)) (node (lf 8254873651) (lf 1153061709118423230) (lf 9298239987019668127816) (lf 1071986461069115474))) (node (node (lf 40134926082057) (lf 130306960629901) (lf 3375445) (lf 76973733199884)) (node (lf 7969822190145161560200) (lf 67626072629275) (lf 7896107262643771342864) (lf 1044913186795225102)) (node (lf 7315234829) (lf 1957999) (lf 9298239963929923944478) (lf 1071967769371164722)) (node (lf 8523341871) (lf 3350935) (lf 8657715250) (lf 8523341871))) (node (node (lf 9887797121270329483268) (lf 5436465225) (lf 3244399) (lf 1071933684510769164)) (node (lf 103914386137229) (lf 14832738461) (lf 7600959361861928157208) (lf 8707773011286746021908)) (node (lf 11879702701) (lf 132507057856689) (lf 7822347321140702724136) (lf 891820486278299716)) (node (lf 1564849) (lf 3178773) (lf 639585917232857096) (lf 1564849))) (node (node (lf 1187857) (lf 46734814781461) (lf 3416479) (lf 8781325797102559870990)) (node (lf 1319071) (lf 17114587295) (lf 7822176177757792567324) (lf 84667898675226)) (node (lf 30239992635415) (lf 2056315) (lf 7822320302841473335342) (lf 8781713137456840015942)) (node (lf 48933166964805) (lf 3211559) (lf 1044909887320637448) (lf 48933166964805)))) (node (node (node (lf 2617319431) (lf 42336231399437) (lf 3293511) (lf 8559955859918876213260)) (node (lf 47832447049751) (lf 5973385289) (lf 6198817656675055681552) (lf 891790797048430606)) (node (lf 57727112241189) (lf 16712081641) (lf 6420223629252828135454) (lf 1062957271447273522)) (node (lf 104466222637210) (lf 1056881) (lf 9298239993616737894484) (lf 137447141720146))) (node (node (lf 109962438246537) (lf 44535523106831) (lf 3424599) (lf 882782500697964556)) (node (lf 1270064574955225115) (lf 138003676356811) (lf 8855391997673941401616) (lf 675621313469136916)) (node (lf 103365905588364) (lf 1648379043718479918) (lf 9297942731852075089960) (lf 129749620506674)) (node (lf 12819325087) (lf 3178765) (lf 108857154650145) (lf 12819325087))) (node (node (lf 13758734477) (lf 7583965257) (lf 3375473) (lf 1044912087283597324)) (node (lf 17044242358287) (lf 6376054863) (lf 9298059816646293913624) (lf 1071938082557280276)) (node (lf 11879653521) (lf 974899) (lf 9371873823335123632168) (lf 1062957271447388228)) (node (lf 1459212463588810756) (lf 3522841) (lf 8781289765007005958152) (lf 1459212463588810756))) (node (node (lf 82209907429036952849055752) (lf 14564368533) (lf 3539325) (lf 1071934784022020110)) (node (lf 29140078370853) (lf 106390194915959185433296928) (lf 7600842270470639566876) (lf 1071941381092163610)) (node (lf 104465954168998) (lf 138555311210682) (lf 9298113871936450363438) (lf 1071967769371230282)) (node (lf 48933166964745) (lf 3522857) (lf 1125974681821265928) (lf 48933166964745)))) (node (node (node (lf 4764852231) (lf 130306155323595) (lf 3162443) (lf 76971317166092)) (node (lf 117659959230615) (lf 14564368585) (lf 7895963147455695224848) (lf 909805195557945358)) (node (lf 163831125229612) (lf 62129722466349) (lf 7822176178857304195102) (lf 108857154650162)) (node (lf 12685107373) (lf 3162371) (lf 74775448403976) (lf 12685107373))) (node (node (lf 1269901) (lf 61028197556239) (lf 3408225) (lf 8707754992490189996044)) (node (lf 120409073885339) (lf 6241869901) (lf 6198817661073102192664) (lf 81369363791892)) (node (lf 7449468943) (lf 1974385) (lf 7896026211044618059816) (lf 1062977062656868402)) (node (lf 17114325151) (lf 3211535) (lf 17247944786) (lf 17114325151))) (node (node (lf 25840603766799) (lf 14027432137) (lf 3506545) (lf 666610813532012558)) (node (lf 86441664369572614550765582) (lf 6375989279) (lf 8855392002071987912728) (lf 747680009434742806)) (node (lf 3959857203) (lf 16913465556) (lf 9371900844932887904296) (lf 8560199086184591867974)) (node (lf 14228717765) (lf 3359007) (lf 909801896485994504) (lf 14228717765))) (node (node (lf 46731190542357) (lf 1761367) (lf 3506559) (lf 882783596854001678)) (node (lf 1315079681179164676) (lf 1810649) (lf 7600959364060951412764) (lf 129749620506660)) (node (lf 3825541145) (lf 14020102025498287898684) (lf 9298239977124063477814) (lf 8781713139655863271498)) (node (lf 114912455598217) (lf 3309867) (lf 639588115316588556) (lf 114912455598217))))))
set_option maxRecDepth 524288 in
private def p12766 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe4203dc15300f520de012839a877f08fc0a083be8f9f1f3c0914835834205aa419c38106ed075600481d49063109c106482f82621fc21f6c3ed01f920b600f823d0fdd1f2612187c89057053412d8344878f0f1c03a482980be06b406f43d187a21042413c41503cd208e4118827047e090c38e48278e5e08f43924825837e0bbc07248238d121a0411d8682871f0b9c1b8838e90430d04191481f842e1e5e3cb81d884cb099407941d583e607521dfc20d077e01a240ec32d0652206e13080f290330854104429d853a0db2057c2a3030e02ba2d8c22d03b9053e2d8814e832716c40c943038b620c0a0e9c5b103a5205e00f81e6902b0f9407e48138a421544030849e819b01bc3f4408d82ca03340464811827e1fb23dbc23d003e16d63db82088b6316c41aa85b488f311e41cf45b586ba16d23e9c7d3041116fe08b81068b6316fc1ab85b08fdb1fb4104480f81ae01a2400c117100120360a0801d020d202e128880988da0e7a3dfc7bf07fd11f600283aa8763116c23e42f78032201a0e1c0ed05ee0e841d883d500ea070c05440d181a2034c0d1808a900f104c0f343fd847608221dec3bd084d0c7e22783fd0f4a08fc09f831f024120163e88122829f06840a781d290071f4409047db8fb60aca228c01f08a1200601081088fdb1fb4213431f84120c7c19b43af875e11520ddc37706ea06ec0784451847a11440f34235846a0e7a3a5c74b03b11ffe3a581d48ffb0f0c1ff47fb8402077a085c1730042042a3f6c3af0241119608a84648fd704fc09047e78276007408547a38f4604823f2c0ab00711e5e3d982088e97103c00144c3825a0402260c13b024107a60fc81e8806702ac0194195802a0eaa0c9c193032a074a23cc46d06f511d6038804e88df04b4234c11908cb001c07e446387fa083222ec0ab0111114610481ed04260772224c3510f4e07a2221c01f0885111610c8208888708f40f54441868610fe22d82f6881b09f40f040cb81d2032a1ccc3990819032607480c8887b1304261443b85321fb21bec39506f9106e1cb87e687070e4c1c1438587260e1203bc0ed00ed01ce0768072868f0e5c1a340a981d602a2052c0eb0149029e07580a686f70e541bd437f872a0dfa1bcc39506f10d0e1cb83428813111420d43e1888a0f821cdc40907350f4620483d0877b10241de43bb88760eea214c45d085110de2328436887311e421c43db88a20f6a1dcc46308910ed623183b8875b11a41da42f788860bda1d0c44105ed0e7e21f82f6873b10f417b4003873e000a1cdc3ad00050d461d0800281bb039c06e407581da01d206fc0e701bd03d612b87ea81e30e6423a40ef872e11ba03dc0f500f501e607a807881a303c406840d381e2034a071c0ef01c503ce1ce8350815f03cc057439187320e421b6c39b06d9039607780e4871f0e641c741a5834a1f921acc00101f90d4e1a983590e960d743cb435986b20d6c39d435386aa0d5c1a9873c87cf1e9c1f343a7874e000a3fcc01303ad0f0e21d83c28fef004c0ec47f58f4e0fea141c2830829113e231844e8fe70abc10643a980060ea41fa47f1801a03f2141c463089e0ce2011c28300461fba070c0e101451fbe0f584138006104c23483a0889b11a422647c381ae006c1e0c06900061f0c1e047ed81d201fc0bf80a88fd70e5c0a58315068d15b619b8209084a114a23ac2e707211076175828a868b0e5c1a2437d83360df2206c2ef037e0e421eec2f70ada037a1e4c2f7079202921e6c3cd081a10721e5c45f088a0f2a065c2c901960f741bf43e383fa0772064c2c903360dfc06483dd88ea11141ee43b387660f8a0e5c1cb068d1fa60fe803687ab11941ea43c787aa11941e3440788f2101a3f3c145068d032e0cd80ca8adb0f7c21e43c987aa119422043b187620f222a2c45707bf11e41ef45318156027a266c20103b9116e1d8845a87ef0ecc1fb446f829a096c1a3446d88de11b21b0c16506c10f5e1d983d685db0e6417683028983018c03084c0853f0a7c0f044c38986017c266452986820cda293c52900c6018429345298a52017c2b641af8a8a06bc29847e581e20b3c02d80d2886311bc218415182a21f8e0d081368fc308f40f347bb84121eec09143bf877e11a421047df87de10823eec06907e2102e23183c0870f0e4c1c341cb8396116c22e840a86430e541cb83208fb70bdc21c8479087910d623c843488cf115c215c4790855111e23384468fb31f041fd44178876105a3ebc7c504190e8e1d180028fab08343e9c7bb0249100609d812487db0f941f643d98016030c00187c307b10ebe1d784008fa30ffc1d5c00307530eac1d447b78f6e079a211c469077d0ff62318422874b0ff407e83a507d1088e11181e08f9f04041f283f88f5b000c3d68100879f119c1e740c3818602e2216c45108591f3609e81208f9700740a0810a8f9307c40f340858186002c04243e588ce0f921dbc467076d100e22884028f8f082c3e2c00308461f0e23183a28f830fbc08347bf884a08323dec2150026082c3d981d48f770ffc212c43b08491ee610a820a8f6f1e9c21047b5841607643d9c41f081f119c20747b181fe1ebe00187ad87ca119c1cf47ab802204c410c87a9818601423d3c46908251e9623183fc8f47042c3d0c3fb07df11a41f7479f847607aa3cec13d0249) (ReplayFast.packedGroup 6 0x6be1c4836d03a203ca0d5c1ad0391069e16b82d90aad061e151818706d903860d781ab034e14e204fc0e1013d131e08a81170bf106c60d88382898b084c45e44bf85560ff2233c0210735026e055809a889f07b442043cb86ba178a1e4c3550b990f1e42a8696877307cc438438783be08c2172c2e504ba0c0a19ac7eb04861fd440b41d58436075214dc1f9108e11a2068c0d10111091e00283a681c706fc071411b81d60b1403f83c881eb03d40168315023507261708065066a0e1a0a2c14500ca06b42a240df84a20ccc0a28467048d029e0d482df01bd00ae015817b0536029a0e2c82b07960ee20e1c1c3038a0724054c3c701510dfe007874a8337066c1bf42ef81d20b24404837c84a70dac181406181ce094c03082df07b9038e17780e2812b098c03d4091812a024426380970989024604880930a7d025629084bf012a14621dcc25b089d0d061a083b88db708ec09e87d48a8b151406f43b38bca0d542f0418b8db61b7c14086dc81bb062c170818d031e03741d9838291b3045400383a8900704ac00688029123224438e419f833e065c43dc1cf026d1f76325835d0c511c5e38b82170e5908ae11581368f6719142d6c35d0c49118e1ae862a889f053403a410b803a042c06b87dc813b02ac04e43a5874a048a20ac19d03a507ee2d681fa845716b411541358b5a04d20a7c5ad029d064e2d6819285db16b417643038b5a0c0a0e9c5ad03a5075e0f884150002075c3d9820c882b07c40f38463082909960aa826480f7016403d432b889e1e94121813f1076048419f832a87db007c1f6447590f611d246bc23d04112356110832691a709f43fd48d184261d2a026c04d0171233e09388bc900b049c40248cd827e22fe3e881248fcf063408f43a9804a0ea440845bd847e22d22d9c5370aaa01942924413882610022d6c5bd0b5a0d542d947e182ce02123e2c22103b91efe11d85b48b7b0d5c1ae85bc88271e843f343ed8826205a1c2c7bf02410d1609d83ec8663007c3f042f5802e22fa179c047032d09de09d881084eb1f141044203815a09dc04441fb84ea09e418141c783c2080a04fc09f01c507060f281fa81cb0bd40e381c105e60cc41a283b1070902f605e80e4919700741d548c983fa2102456c01d1159041e09e810685970e04419837505ce0b2c15e42a186c60d7c150818506d90bde0fc82f6918f085c10548c586aa183a3ccc3550f31230e1aa86b283b304ac432400b8016076221bc0ed086d101e1cb840683970e5c0e540cb872a032a0a2c251028923060cf819686e70e041b948bf8f5e119245ec381065922ee1c0832891730d74393410d82da043c08648b787020c9a3e0c7c106a122d6155820c903b0e044198375103a073c07848b386ba21b2386c30f0e1922c60df83908657049c19548af87521f2a44ec381113a20ca456c3a90fcd22ae1c08362915305c43e54435803a0e6a143c435050d229e38688a687730ee407e48a78e0a1c0a386c35706ba1c32452c13d111121f600d80d710fa0e9a42bc3550e91120642b886e870f0e1c06f83b387661202451c35d0e610fde00783f69143005c2f083570be9227e1178728913b0dcc0dc8390853b061414e489b8e7222661ab8792912f1c9c38f489586ba224e1ab876c91230d743ae488f84de0aac3da4883822e00744414865803a2192446c35d0d55222e1ae822f86ae1de2115c22b045d2226096812083b3085c0ec488786ae1aca442c13f0249220e1d4880c8f230d5c3c8488186ba1c72391c35d0e451c161aa87048e630d54398486587562192378c35d0de121fe1aa868a8de30d54378472786aa1c9a368c3550da1199e1aa86668d970d54365487d87b602ea3cec18d0f3920c6096885c8f730aac3dc415b84321f1a0acc15b02b200da1fec23d10be20c20b1c18d02c5020e07480eb01050f4621383fc83b302141e881d890f70eec1f54879801a04ac3d648778f5a0ffc41ec15f02451b0e10d813100a118de08b883c88ef0d5431b43ed822e0fb42df446186aa1b0a1fbc21b0e950f5e1eb84768237046c1fb84608f87090c0a087c28df300440b380fe8ddf1bbc1ab86f890eb0d6c3ca487386ae1e2a438c0190ffd21be37d886d86ae1c02435c71310d30d5c3ad4867821e01bc01b486587fe1302431c12d0981218600f83aa89870044261480182de200242fc01f073521760c6812290b70d543a1485986aa1d1a38dc3550e35215e1ae86fd86aa1bf2427c019109d21561ae868087730ee419146878d0e0d5c35744c382ce130a429c6850d570d5c355485186aa0d74345484f83e6079a3a7c3550e9d1a4e1aa8692909b0a040f5422f845e0c0a425c117022a1752424c12d0f590ee61dc83e8908f0f9c0f34135826a04cc0e948458556082a421c13d0b7d1f1e15587c6887f084c3fb4437872e10da0e5c0ed0395101e07684068197066c0654073829a01ca0a2c145087d20f6006883c8f93007c3e44475800a11d2064c39501910d0e12d8342908309f40ef483f825e0482408c025020d0df6164837c871f06e41c7444184420f8a039c25b00e60f2c1a1443f86660d121e9c43107a50dfe164837e8397053412d81ca886f096c21f80ee868705341a14407829a096c22043a1847e20420bac40702e90a161d08437050920f609580fc907704fc19b4839860a)) (q (ReplayFast.packedGroup 6 0x15342a184f309960e4c14b817b0aaa0b7408d405b8586066c277402b88e211cc1ea845b068e152c26484a100561502025c04b05e2016c22c846d06f2155416f852480b7016c16f849d01de154a02dc5230836145a025c04b09da151c24e85530a9e15541648297086d012e02d804b0ace14dc0a2852480b7147c29a81450ab5012e04882c305d211ac14b83df0a3614cc414849a805f00a41c0835f0632016c1c088ab06be06140148309060a00ec1898327033a0c741b78061005e0934131808902f2024404985510a4215242ac856305be012a049c09305ae0b6c28e409381260d3c2aa85670a9a14dc2d981e501bd024e29e851f0a6a153c0de855a8123039c0768496811300bc126808900520c14030838111560d7c0c2830900760c4c193819d063a0dbc1ba807f017e038404981a7014e02441ca809506d213a429d834d0a7902561d7855e812715442b285490ab2158c2b080e505ba012e14b82e8805f00a41828061005e02241c08327056a22ac1af8185061200ec183836b033a0c741b7830305a20b9c15c8375034a01fc07080a70462012c02c883500da01f4049855106ae208a049c091019613d41b484e8812315ac1b48542805f0e04455835f030a00a4184830500760c9c0ce87fb10820254017408980520c140308381064e0ad4455835f030a0c2401d819d06e620cc44e81b905fa098409a815304621fec420802f815e0244017406187020c9c1cc80c0807706ec0d98176805f016c0148307060a0c241c08327033a0d7c4558185063a0dbc050806106ea0dcc0c482a5059a02fc03f802f00da06ba017c05d102600bc0d382570b6600ec14a8395049a0bbc19e407f836a053a01dc81304ae16cc01d829500fa210419e80cb00cb012c118406191560e041af8185033a00a41b58327034201840e9838d045501861c08029033a016c19381cf026620e417c82fd070d016e014838106be0dac19388ab033a068410f8225008e0c0c15b837310660e340cb403b84ae204c14a80a5067a083c03f81410a6900be334818b102500a61c08327115606740d0835f030a0c741b7836d030e0a74150830105f60a3c0a681790112016c1138047034a01840148151041e0cbc43d839080530694087803b0052024c075802f00ca027c07180a905ae093c174816b097502a628480a90b2505ae07582d705d2144c2bd82c500fe018c0e140e38a221664054c43b07ae0df204fc4b70a1a165c2ca859104b20e5404f4065805e0192049c10f007605ac12c8093097a137c27084dd09b20e5c04fc2d705dd024e12c80ed0126139427182bb09b5024e0168065862a17ec1aa85ee80530694014816b09a2135c26984d5099e03b41a1406182a6011403c402981d60694030834b00520c34458406181d606941a58029037e038c4128177013d00a60148589095a161c2c0858b0ade14ac1cb82c900c100a6162807f005212c42c6858f0b0615c4296839500c306b4049806080530e5c01484a50956126412881ad00ca12bc07582d701260f72014c14b02fe00a4293825b01510d2e249850509fe140c28385010687096c15dc2d7069d083e19e82bb093615342a4854b0a8e0b2410742bb86960aec12c839503360bbc239845b0686158416b85528697127c24e838f09450cf627684eb092213bc27884f305ae093c07682e8857715742b185550ace0b14107c2d7080d05ae2468483091612241c7848e81130e0415088ab06be061c0c2836d064e0aec1bb820f00b722ac0ce81a107020d7c0c281df0696016c044816a857705341c0835f115606141b682fb03720cf41c8414d91560e041af8185033a0c9c1b6837505420aec1c188ab07020d7c0c2819d064e0db417f82fb06e60a8415d814d0fc50e0e0e788c085770dcc1c08375115606741af81850576064c0ef8133069502fe05f81a4829b089c15e40578342015c09b40f5829a03d2053c0a70ab214f428f8097073d029e1d7838308f611fc23683e10586158c2a185250b66155404b80a6875f15942b585570ad213d4148839504a20bba1cfc55f0a3e14d40d5854e80bf139c24a805f09ed0d3e14882e8869b0a5c17742c385860de2174c39505860ba21a5c2ff060208c2194c15501e50a2e171828a85d30e7c2368378856b0be4166889c837b025c0a24179837a053a07ac179020a03d2129c38102aa064c0e9837706ea0e2c1c682b504a60c041a6836c84a7094c07940c187020dd41b982cd05d2030415e42a3859a0b8c181426186e620cc1c68414833b0e04194835f062e22ac1c0835f030a06741b64257887a122c2428065090d06be336866f0cd21b6c335419d87020d7c45e81af06e622ac1ba819d065209840c2816b05460bec16683af057a089c06841af917a0e04194826106be22ac0d782cd05ce0c0c1b58256835f22f41c0832904c2061441981b9033a074c1a7834b113a0bec0d743af857202fc18182a301110e3e16b824f072a0bba19dc3570e3d095e1c08329071e0cec40e4147828e095c1a3410b8282042a1c4c5ff025e19d214fc221053e1f12195c13b098200743ec42d9803211f2132c243003e1f1411081ed0656209a0e4c38103ba22f41328326806b02ac01a4195827e1fac1d7852882fb001c0ca40a58d6a072435c4081810205f413983d30149074627d850b06d2143a0e4c2810d6d) (q (ReplayFast.packedGroup 6 0x604081816500c2062c0d3801d0c06057434841a78b7e0fd41d5800d08ed062e31981930d1d05960cb830b0026069c0c58165110e1a220b2c11d0256018a06fc01307560e6c3d883eb0822059407e812700da0e0406f41a7860e1a1c00e83ab07fe0fd4183813b034e04ac32a8657115218a20d3c7eb023e06343a041a5822e0422059c3570c850146059805083470d7431141a184de1f820cec12b0f99066e09d8802832f22e40c0419586ba1c84340818b822e062a0c0c18102a9064e00681d883170074065418380261c4a0c0c30706160114020818510e6060c0c08187801a0d5c32841858e6a189c04486848307193c04486a88303220c355417f8c121a9c0068131068105ee08b80ca82f300743a541778e4a1dc4072869a81ff03fc452416b82e21e2a0aec12b0239055e096886482ab0cec3b64089801a04ac04440d1847603420a9c6f10ddd054613e8028829f1bb418686f6828708b40e440d18fae09a43f740cf915a0d9c1b28142815b09f442081e103da084c2da4055908209f404581e104be081417f80ad04060344067805480d701ac234414d884e231a08cc007023200543d8414b825a04720a4c83707a1047608b813d0f9a0fec1fc83ef07ca0d642df40e3822e02ae1d587b107ea038a04dc213119d022e055827d03c2117404581a300a9014e0fe8038806b014c01a4039806a1f9401c81570302047201cc53101360a2401c414583e61fe20a1c79f04760a0a09bc13b107d034e095800d0f9d0156167805501a504d6096812b0c5504ce116840c825f086409787f1001a0fac1d283bb084a0144059820a8237007c42640c184220924060404b8096193409586fe809704bc0254109825a0caa07fc7a1020d03d61dd87a881e708a40ff81dc81e3001c17a40ef8f221cda076c3550d6103ae00a8802813302641ae886881d3059c43c40bd842a0c92043c80b06f500ae015875880f31cb41ae877480d70f9c03c4057803e015a01cc0ab006a00e40ab806b023a07340c180bd010d03960b8818d0825038e0ae810881c300740128604816f039c07480b681bf0d8c196826d087d032e09d87c081931bf443740c184960c0a05fc7fd00cd006e00d880e815f001c00685c6815302a439e82af0e5102a615582ad0e65029e3d683a30f4a20f2052c11700221ebc37c40a186ae1d4a04fc12d0329026638d871280c302640308678813304ec09f8706812f09b4014409584361ffa049c119000e03fa048c2cb0051023e00e88ae81030a64040400980120ee2044c01d0689003e007881e80ff00741df407b85c206c203cc01903d101d609d823d10221f7c104407382621192036c389025604b43054065831a22fa031c60f06ae1802030c13d0d21017e1ae86c080b719741aa864e80b3045c32b4057847a201a025c12d0c3d00be143839c80570d7438c402991560674014815507020d7c0c281a103a600bc0dc837304a60c5c1b682ff005500be1c0837507160c5c017402b85f600aa01dc5d906ae173a017c0f306020db2015c1a1026e010415e4029870222ac1af8029060a0c9c1b5802b01120ddc1ba80f1039e06740d0822a805722ac1c0835f033a00ac03e8064805700a4182802b005e0dcc175889c805f00ac1c0835f00520dac183828a80570e041af88ab030a06741938029009601fc02c8309060a00ec189831d06de016c02b824d05fa087c44e8371017e00ac01781d1058611cc22d82bd0326050c1a3851509fa0da4288402f87020c9c014804b033a01641828057043e0bf444e805b063a01ca015c381064e0d7c014836b009600bc4558185033a0164182806100da2274184803b060e0c6c0158213024e0c74031805f00e7032405882bc80c71c3c38583a10cf9017e036805f0d3a1d943b88141047e13da02fc06d00c61e0c359823d00bd018e01280630d4608ec3df84950a1213e407a84f680c7050412184f680af06741c0832700c600a4025835f06d60c0c15b88ab063201cc42082310266015a039c19d07020d7c4558065830a20d2031c381064e0d7c014836b009622ac0c2819d06060c641b98261071a04cc1c388ab033a0684179405984c6054c03d805900f21fec022823080b722ac1c0835f030a067403f802906120c1401d8319064e0dac025802f063600ac18e807500c60c0c168805a80c70c741c0832706be00a41b5804b005e22ac0ce831b00560c640c28309060a00ec03f8075060e0c4c12682fd043e2274030837100da018c2cc857b0afe14bc2cd809706d206aa031c14b00ca0d1c22f840900e60ccc03181c50cf6045433b40758b0a15f42ba84b501ea164a02dc02907020d7c18c832706d6012c017831b00560c4c02d858f097616642cb857b052e093c016814900c607041e6807480b70e04455835f030a00a4184830500760c64183832706d6012c017831b00560c4c18e806503be016a032c4b3097212a425381e5020a0ccc384405b8296016c22f840908ae10ac128806500e715dc2bc8573052200b40e0406584a20ccc031824500e6081c032408986ee0b9c1ba405b84a20d1a025c305056900be12e82e505da0dca015c38106be00a41b58313064e22ac0ce81a1030a0c741b7802f060e0c141848319007610741ba837300fe02fc15182e3049a098c146808f009602640db81d3028600ac02d855d0ad6) (ReplayFast.packedGroup 6 0x47c3af405f803a0c1402f80610c81017e00e839b084e017a030c76302b61dba02fc5bd011e1d940b8871c802f005c42980170016017c18583071136220c047816b0e69017e00e863b0e3e000c1e7802904da09f43f086c6802f00dc00b88c5003a0e6c21381a30f6616f4185805a802f21440058037003a0e9c1cd83db084e005c03085bd055602c40148091061609f40c480c300bd018646583f5060e0c2c030807391061cac454877c80c31cbc1ab87828073177c017c3570bd9005e00e83a707b6224415580b10052024413e818901861b2a005c00b002e1d34346801d060e1d540718712802f002c349800b006e00741cd84270e9e005c2de830b0055005e0508710801700bc01b800b00e6018400b86090c8a193400e82150736109c104823f0616193a00bc037020601e4303860b055608543dc87bd084e1f1c0f68467002e0c1c2fe80390b8901e600e839b084e16b43dc85bd06161962030c06101121822030c03700fa01e410988c5003a018203ec607003a04dc185864711061922039c07300fa064c429407d842e1f1c00e885080f30aac04b87b480e700bc01b80790d3e01cc3ba801d026e0c2c3b988830eed01ce00e8003076e232c1f5813100e6086c04a882f009e17ac0f6886680f300dc052800b005e00dc03c868306ae1a8a03cc3ab07fe218c03c809702f2084c030c0b1026e00a403e8381061609ec45e832700c20af2005c037010a007405986650c121a7c043800b02ce1a12043c26d010e00a435387ab077a231a043c2a70552085c2d185a506de09b413880290d4e1eac09883b507760edc1f4844b083e040419180bd088a05a404340b3803a00dc462801d014a0aac10b81290ccd029600e80b6810b00bc04280b30c2a189c05283070c9502ce01b839b084e000c1db83ab08960dbc05982170e961ffc14b80b9088a1eac09886c304160c8412782d50b4e02f406380c508f102e601b80b3042e1d2c1368003076e02e409587a8817300a436a40b38e5203a4366408986160c1c32788830c95021601b802f010a02cc0448164816716b405980b786ba1a0a059c003079e0eac1ff80b310c61b3c0d0872c816702c4048818907b21b42044c39b0299021601b82ab0b5a0aac1528003081e0f3c13387f707ee084c042807d060e1a0c33180a50d41021636787e10e2d01f609b830b06e620cc1c088bd064e06e41c8806185fa0ca2017c061005e00741e3402f806e0e6c213807d005e18ec463875c805f0e9c1ed80b70736109c2168003081e02c404286390b4218143dc863f012200a40c4826d10fa02ec05c87f70ff209ac06d82c706aa00ba042c39b084e231c440407d806e0e6c213807d010a18ec34b875d042e0aa4153874b0ffe0a5c13685b70b7200a41398769086208d4222408585562202017c255052600ba030c03700c2007407086950d2e198410b888e80c300dc00183b7079e022405980850c761d743d5821700c21da2042c2ab04de18e404281670e3902ce36282ab0d8d02261cd842700060f3c044813d02ce1eb40598085026209b413780290ed104f636286c70c261ee410b86c9012e0dfa044c089003a038434a86970cc2085c094c26f0f69022638e86230e3e1af410b826f06fd00de044803710da00dc04486fa806f0114020803681bf055c39b4037808e00da065c13108ea01ca01bc089006e18740c9867081932194121812d018304f400e8865014610d406583511106023c09481a908aa044c211883b0396019a044c04701121bc2051c01d02760f02044c35d019200de020803680c7004c38d4037808a00da02cc3050e7100de01b802501460164031800d07560fac31b868680db18dc00687ae80b3028c01b802500b204ec0c9864b0b7e0fc43d28185031a100202cc0a300da00dc044813b11b2037c02c408988ee04ec00680890256232c38a83ff0fcd016609d802503c6040c188805900221f742df83f10f4a0d5444485cd0c32196c11080f30f8a0a7c0e3827903f60adc0604059804a032c1aa8058823f045c41740a3823e018c08f8853006e009408f800d0145047e01b8025023e066c32880e50c4d047e08f816586ba05761aa862e823f00dc06fc13b004a200a036c0df00da00dc0098853030a04ec07283a9022e1e2a06fc06d10a601b401b80250276004c1d583ff111204dc077406d806e0094036811f02ca045c06f411f80da00dc009802507560ffc1fa82770276045c1aa87430cae0634095811e80db00dc0368013004a028e18283ab07fe0d54345879d0d6501b601b8013004a0eac1ff830502ba0d540128351084620dc20c806d0f86090c047814103d605b4034827f01aa028c45286ea82bb00dc0128137802600a41c0826d02f2084c45e8327024e0c5c1b087ac80db197409b879a80c3025c3a540378082011401b8197060e0c2c0c0806d00c2003400383c880db005c00e806d0ba901861d583eb07ea0ffc03081170c6e210c065860c80c3018406581070d5901b600b801d0bae05742e24061822a131c0ce85ca806f01140cb830b030201842208037031601b408e88c283170074044813b0b7e0fc43d2888908c500de183803702cb0d54357403787c6084c22081fd060e00dc00680111192185a01bc13b003a032c1d583a3021e0ffc1da8037111201bc329812b009d01860cb83070616)))) (q (q (ReplayFast.packedGroup 6 0x17e136808c80b300f4313401d8016010c00e4051807a185200ec051003a002c0038011001a016402f803d0b91017e3fd803d04fa185202cc01310d50146037802500c6007401b8153001601441d583f507fe01cc03b805880a30094266803d042620dc1d58003084e0ffc1db805f0292082c028806080bf191402f872880a304ac028812280df054c005801d00c601bc03a8305060e1daa03ac8a107560fd41ff8073820e1e7408a85e080df0c1c266803d042618ec095871f10ba234c1ff80f50d8d018e031801d02a601bc03b871280df00dc0a9801d00c601bc012836f00e601dc03a873680ef00941d5840507fe0194055885d020a03dc0b140758736109c1d5844b07fe0854418812d109220643ff820b0b5e16ac05e8199047208cc0f782a708f101ce01283ab07fe0244014818904da048c04d874a80df00943a8872907560ffc3ce88310eee1dd41a48029070209b4468832680c70c1c0aa801d86ba007202fc12b10b900e6048819f11750076005801d001a004401c805f007a02ba02fc7fb007a09f4308403980c6007601b8153003a20dc213873100360d541828748803b0c1c393400b80be007401c800b02a600fc0c3401d80720074355805f86ba00e200ec0390276007445f8161115900e601080370016054c01c805f001a01bc01f800d00e605740c24073815e04ec00684cd060e084c3118075047a03e43f6406f807e189202fc00d002600fc3104039804200740bd80390e6a00e442d4049917a22ec109833f0ad900e601c802101be055c42c4039807200dc18280210092017c39c873b02820074067405f8192215a027c33f1075012618e8307104603043924039806e00d6398872880670ec403d402b86161d22010c87f0d09006e11d88b48017002c429800b10a1005e11e80ac8017005c00580070042006c07285f48037008400b800b0022004c0008037006600d401c823d027603940c6802b024a1f4c15482a707f60ffc10983ef003613342df86d28073002c00b8021000204ec072818d024a0fec1f785bf0eda0c1c3c5403581621b340c6841302de022c371403381ca1d6a010c0170016001c2f080370016005c010801100021ca4019813b00560aa415380350db100ce00b8021006e002c394813b005600cc09d823d0002105c1e1844300d202d41b38412806b006c019c3f507fe00cc13b401b847a105c1e1842508860cc400d806911ae09fc12a829301aa039c142809d0b5100ce07c81208043005c010830b0e3d008601b800b002e060c00385e10162001c01a800102060084027803300721dac18380770f1206943c740398162001c01a8141047e00e400d840b08460fc41fd880d01f21faa019c0490066014c3b6404f8162022c02786e90ed605cc03b813b0f4604b43c7404f816208fc08580398dc20c1c03b86e502961b9a010c011000202c4363830700ee1b4c08b8020806b1d742f58777060e01dc3b9814b0ee9005e0058017006a0aac015c23d027600aa01ac35d006e1cc2019c4cd040200d2015c385041a03e421083ef04ed005e00b830b1171005e0058007002602c401b806f002e00cc0bb802b079601dc3cc8117021201e200bc06f002602c401b804f00e600e400b8109022e017a01cc007007201de0fe85b1009101ce3b280e50e3901be01b88a300660c1c0bb403386ba00ca027c71101ca1d4a019c2ab000e003400085bd028208fc03f842101ae036421183ef089a019c40687cb066e096c089811100ee0d540ba83c4802f0d543c0400b802e214c0058037002e227c012823d02761f5c05180b5117d005e4288037001612fc451400b802e002c42940218daa03fc36b40178016005c00e813b00ca05ec39a4017860e007409d80650e3d002e00b800b00422154076835506161abc0a586b28043005c010400b8016005c010803310aa013c116830b0391013e34982ab00520c2c13687b506aa084c35786b3117a049c08e4033802e00ca010c30710a9005e00b8021009d017e1ae872a809f00741d583ff10c600741d583f5027616fc032873e8043008400e83ab07fe218c00e839b084e16f409d8065060a1d12010c037003a0eac1ff88630e5a1e74182877e802f00dc00b819500420aac00e839b084e082c04d8864804300741d583ff07ea007409d85bf0e561e74185877a802f0c1c45c400b806e005c010800b0d2e1a7c353860904320c1c352811702fe0c2c354400b8042005c0058037003a017c183806f009e189c071864a809f007403982190196013c2f780e30bc1013e09883ab00060fac1db882f009e043c06640738ee6045c3d7882e80df1e1c441830b0f1d0186182864e80bf007431d876900be1d9c071871e80bf00dc3ae8219019617a4098801d04021c7c3d6816710821b1a010c017001600dc02f8021118a0c1c01980ed02620864422841f076e0f9402780fd00de043c3f4884a806700dc05b40218d2a181434c82190262056c0788021108a1744335841f076e0f943d5804f105e1984037810f0065017e00b8037003a0eac1cd83f5084e017c183806100e616f4185865501c618b2039c07306161922030c01d07560fd41f58061061600740ad839b084e16f403cc35d0e890186039830b0efe047c3bd405f803a005c01b805f00c2188c071863c80c300741d583eb00c2056c39140618ec2) (ReplayFast.packedGroup 6 0x9e39b80310e7100963a0874300fa1cd200ac0030012011c01a4003911a002c004802900060d7411e801f016209d401287d68007002c004802906de0d7411e801f016209d43eb8213054a00b4001801f047a09d43eb82bf07361064416805705a60a4c12a82b3087200ac4278015025a1d5a001c01f047a09d410987d7054a00b41d1836f061a103400186d7063e1b52001c01f047a09d43eb82bf00060f3c43083eb02ce130c041878f0be216ec013402d906622f40c488048053002c004802d06ba007c1cd886107d60d4c2088039005209b40238751028a17aa01cc411008e1d443ba85eb03aa04b426181450c8a1eb402f86cc805b002c1ae8039005a0c3443a402d803e0d442118243027e233402a83ed00ce057c2fb802d0f6100e643083eb061a00e40a883090286010c0b3808680730fac01985f30f1e0c24237878880670ffc09f888901dd009e00f83510f4e1e7c02b82d303ee07d43ed4025857e0d6c41680570bee170c2e082d303ee09543ed40098012009400383b2804b054c004802100160024012802701520ff401a4027861a009c39784bf0e71009e43083ff003e04fc46688890312024401c402580160024019830900820c34013802500d5009e0138738806721841ff80330fd60c342f140398e5a12fc39b4031825a1fac19a803107f200b440a4033825601042e34031803e090c09f80bf0fd5009e03b8026804b007c1a8842310be10641d5845307fe090c09f802500de1fac03d807d05ee222419c80690066051a013c0410c4d0026004800702a60174004800b0032003c036802702660d7400d4027800e00c411e8027031a04b441887bb07fe084c21281e1116a09f400d4031800e00ba013c35d0be10066003800d008200e2004c88d001600240a9801f00c60e6c2138019004e08f402484bf0bee1e5418282f70f19009e029801990c20ffc418801f00c6006411e8275097e01fc1098127117a0c343c74019803e018c1ae830d0eed0026005801900120d7437985dd003e040c1cd8419029e090c42740098016007c1a883ad10c210141ff839b0822106400c8207004e0d740c68831013207cc0a28009109e11241608241046e0a4401e816704e610bc219843908520874038835b00620ac443e8080807b01cc09c8064804f002c00f835d00c60c342f940198016009c00c827d04460784110835d0096005200cc00b004e00641ae86bb02ce046418486f48047007c1a884230736115420c8243027e233403e8023067203740344019803e2184202801906ba019409c803d00e7058c08687b0807b059c18686d68033007c00c4027804e0c340394027804e00f2039c35d0be500e61e48038801f0d74007406d86ba00e202ec35d0ba5016600f844f00f1013e1ae8898809308f43f940438dae176c369824305ed002e0058043112d011611f813f0092049c3f583a107f6084c226804f116d010e0398894806f03cc1c08036807b0d742ee4005861e0012007c013001d00e600680070b91006e00880070bb5003e00385e6800b0c340028481008a0d4c00d800f0e721c7c394823b005209b401c871300261e5c10988bd116e0c24014826d0e7208ec39a832903ae0bf404240398e521ce411d8353007a0c2402186270e6a00e4095804d0bc1003e002800f112500ae2ce859f0739003e0158045000a006c1178353005209b41ab80990f2608ec007806c80570014240801b007a0d4c0a8804302a606341ab86510db2059c069401b800a1204022801b0e721c7c3948737047601640968219088a107c223882106121cd200dc00509020114449805d007a01d4117804302a621741ff842506ae03bc328879304761112002c30d11720d74044801b008a00141a9802904da1c6c1aa87490476003c015400586a600f418480430072054c0488355031218bc00285e481130d74022873080370c341ae8481008a1cc402181530e4e00f41aa8749026a0d5400d841f088e1d1c317821910420c243a14087820204ac32580930b9100de01b832911a901ae3a087490c5a178c140812b00d50216152889c80ff1f4442e4027803e018a012c01f00f1006609f824300c6063444283fb0f4e108c013400585560064002824705b21f1c1ed83ff0049009e0f3802700cd00e601481c90072076c0ac881a80fb090c08d407b848620ea03cc243100d01de09f80ea802b001c00a817d10ed01d6096804b007a1a9a005c00b003a0d4a005c00b00e60c3c382407386ba002e1a980730df6002c187870280e70d5c380800b0e1901be0c8888480c706344664055831e2332029c35b06ae1e12028c673002619fa026c019053500de110832c804b0134091401d803a0d7400e800b10d9007600e800b0df9007637d800b80de002c021815300c6001c008800d002600dc012801d0016040c028835700e6014c3ad803d00aa186a029c03d0c361724029863080e705bc40083f107e61e94201885d01f6058a031c06300df00dc012801d10e5018e08b8037004a002c1ab8063031a0e94095806d807a194201bc0250016016401280370e52007439a81170016003409583a50312010c0488153025e1cda012c35d004900ae01e862e804b01bc039802b004a01b2015c8b9001600f40ae812b00e604741aa802a80e7007442d406f801600f40ae40638086054a030c4610d7d)) (q (ReplayFast.packedGroup 4 0x1c132805a800f0d5c32e86570012196a001c00300422234001c30d000e002c0018099003e0e6c20c800f06120092007c01f073610640f887c908921ce41408748800f003c001800b06ba0d5c04c877900ae07c4003400f861a003c005804f003e0e6c20c87c906ba0d5c003400f8016000c007801f0256029a007c0410c62008c31a400786121e2a001c00700420c340058003001e001c00a8309006e0d4a007c00b000e003c00ac85f0016109c20c84510069003e186800b000e0104430800f00661ce2007c86107fe0d543a481350fd5001e446800b000e007c1cd842708321142003c88d000e0d74020822e800f001c023888a8013090c04f4007861a002c004800706ba003c02c8776801f0884206400980160d7443083eb07fe012c41e8100800f0c340058003000e0c241ae80090f8a00dc0f683ed048621d2004c01f02a6018c3bb4007801621841f583ff06ba012c08081670d7620c436a40038006001c01d80030012003c01f80ae801f00540078002802b002c00a823d000600041ae80ad003500560018007003200ba001c003002a1a1400a800310fd00560058003002a009c186801f00520d4c11e8309005607e40268127098a1eda015c0450e81009e186800b002a000c01340298bc203442f14027803e0ecc01380d110ad) (q (ReplayFast.packedGroup 2 0x34008800700120144300865f03c6010434180ad061a208a004c88d000f000c0098099000e000c00880010016002411e80ad00c100260038003001a002402080348013057431340078006001c0098098800f001c00180110002002c1ae83570db2005c3bc40078006004c04c8003001a002c1848041061a) (ReplayFast.packedGroup 0 0x1a9801d114e001400080030df6000437e80039166000600580030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12766 : (runProg 6 (evenMask 217) (s12766,get4 s12766 0) p12766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h69 h82 h85 h89 h105 h114 h117 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u115 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117) u121 121)
  have good : Claims4 f s12766 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1860,Z3525,(R Z6890 u89 89)⟩,⟨Z475,Z2203,Z3886,(R Z7119 u89 89)⟩,⟨(R (R Z908 u17 17) u50 50),(R u112 Z2481 112),Z5150,(R (R (R Z7550 u82 82) u105 105) u123 123)⟩,⟨(R u96 Z1444 96),(R u122 Z3189 122),Z5761,(R Z7810 u123 123)⟩⟩,⟨⟨(R u1 Z102 1),Z1956,Z3663,(R Z6982 u89 89)⟩,⟨(R Z563 u67 67),(R u112 Z2285 112),Z4795,Z7146⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z2756 u50 50) u53 53),Z5202,(R Z7699 u89 89)⟩,⟨(R u96 Z1556 96),Z3319,Z6067,(R u96 Z1556 96)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1995,Z3760,Z7005⟩,⟨Z660,(R u48 Z2359 48),Z4923,(R Z7244 u89 89)⟩,⟨Z1167,Z2841,Z5359,(R Z7719 u89 89)⟩,⟨(R u32 Z1630 32),Z3385,(R Z6649 u105 105),(R u32 Z1630 32)⟩⟩,⟨⟨Z309,(R u112 Z2070 112),Z3832,Z7044⟩,⟨Z761,(R u48 Z2411 48),Z5040,(R Z7363 u105 105)⟩,⟨(R u57 Z1267 57),(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5404,Z7771⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3465,(R (R Z6832 u89 89) u105 105),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3613,(R Z6894 u105 105)⟩,⟨(R (R Z507 u66 66) u73 73),Z2233,Z4741,(R Z7124 u89 89)⟩,⟨(R (R Z960 u17 17) u51 51),(R u115 (R u113 Z2605 113) 115),Z5168,Z7601⟩,⟨Z1466,Z3251,Z5770,(R Z7819 u105 105)⟩⟩,⟨⟨Z158,Z1962,Z3675,(R Z6986 u89 89)⟩,⟨Z591,Z2310,Z4847,(R Z7154 u105 105)⟩,⟨(R u21 Z1100 21),(R (R Z2782 u114 114) u117 117),Z5269,(R (R Z7705 u89 89) u105 105)⟩,⟨(R u32 Z1578 32),Z3325,(R Z6267 u105 105),(R u32 Z1578 32)⟩⟩,⟨⟨(R (R u69 Z244 69) u85 85),Z2006,Z3813,Z7012⟩,⟨Z694,(R u48 Z2364 48),Z4948,Z7260⟩,⟨(R u32 Z1218 32),Z2867,Z5376,(R (R Z7728 u89 89) u123 123)⟩,⟨(R u32 Z1640 32),Z3395,(R Z6724 u105 105),(R u32 Z1640 32)⟩⟩,⟨⟨(R Z326 u5 5),(R u57 Z2095 57),Z3868,Z7055⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2431 112),Z5076,(R Z7379 u105 105)⟩,⟨Z1324,Z3018,Z5414,(R Z7777 u105 105)⟩,⟨(R (R Z1789 u33 33) u51 51),Z3491,(R Z6849 u105 105),(R (R Z1789 u33 33) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1918 u97 97) u117 117),Z3641,(R Z6906 u89 89)⟩,⟨Z518,(R u48 Z2243 48),Z4752,Z7133⟩,⟨Z990,(R (R u115 Z2626 115) u123 123),Z5179,(R Z7689 u89 89)⟩,⟨(R u21 Z1486 21),(R Z3262 u123 123),Z5819,(R (R Z7825 u105 105) u123 123)⟩⟩,⟨⟨Z163,Z1972,Z3708,(R Z6994 u105 105)⟩,⟨Z618,Z2316,Z4864,(R Z7165 u123 123)⟩,⟨Z1114,Z2795,Z5328,(R (R Z7710 u89 89) u123 123)⟩,⟨(R u32 Z1582 32),Z3335,(R (R Z6508 u89 89) u105 105),(R u32 Z1582 32)⟩⟩,⟨⟨(R Z272 u5 5),(R u48 Z2038 48),Z3823,(R (R Z7020 u105 105) u123 123)⟩,⟨Z719,Z2401,Z5014,(R Z7270 u123 123)⟩,⟨(R u96 Z1238 96),Z2891,Z5391,(R Z7741 u105 105)⟩,⟨(R u96 Z1652 96),Z3420,Z6739,(R u96 Z1652 96)⟩⟩,⟨⟨Z354,Z2151,Z3876,(R Z7075 u105 105)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2456 48),Z5082,(R (R Z7442 u89 89) u123 123)⟩,⟨Z1375,Z3147,Z5547,(R Z7792 u123 123)⟩,⟨Z1821,Z3501,(R Z6864 u105 105),Z1821⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1934,Z3651,(R Z6915 u123 123)⟩,⟨Z545,(R u48 Z2255 48),Z4774,Z7140⟩,⟨Z1005,(R u115 Z2662 115),Z5196,(R Z7693 u89 89)⟩,⟨(R u32 Z1532 32),(R u112 (R u96 Z3300 96) 112),Z5858,(R Z7838 u123 123)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1988,Z3733,Z7001⟩,⟨(R (R Z643 u5 5) u9 9),Z2337,Z4892,(R Z7186 u123 123)⟩,⟨Z1148,(R (R Z2813 u51 51) u53 53),Z5339,(R (R Z7714 u89 89) u105 105)⟩,⟨(R u96 Z1602 96),Z3375,(R Z6575 u105 105),(R u96 Z1602 96)⟩⟩,⟨⟨Z289,(R u48 Z2048 48),Z3827,Z7027⟩,⟨Z738,(R u48 Z2407 48),Z5029,(R (R Z7276 u105 105) u123 123)⟩,⟨(R u96 Z1245 96),(R u57 (R u49 Z2910 49) 57),Z5397,(R Z7750 u105 105)⟩,⟨(R (R Z1737 u33 33) u50 50),Z3445,(R Z6746 u123 123),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨Z403,Z2180,Z3881,Z7097⟩,⟨Z895,(R u112 Z2472 112),Z5130,(R (R Z7472 u105 105) u123 123)⟩,⟨(R u32 Z1418 32),(R Z3179 u58 58),Z5575,(R (R Z7801 u105 105) u123 123)⟩,⟨Z1828,Z3517,Z6870,Z1828⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z1865,Z3559,Z6891⟩,⟨(R Z480 u9 9),Z2204,Z4733,(R Z7120 u89 89)⟩,⟨Z936,(R u112 Z2487 112),Z5151,(R (R Z7581 u89 89) u105 105)⟩,⟨(R u96 Z1450 96),Z3234,Z5764,(R Z7813 u123 123)⟩⟩,⟨⟨(R u1 Z103 1),Z1957,Z3665,(R Z6983 u89 89)⟩,⟨(R (R Z564 u67 67) u73 73),(R u112 Z2287 112),Z4797,(R Z7150 u123 123)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z2757 u50 50) u53 53),Z5204,(R Z7700 u89 89)⟩,⟨(R u96 Z1557 96),Z3321,(R Z6141 u105 105),(R u96 Z1557 96)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1996,Z3761,(R Z7007 u123 123)⟩,⟨Z676,(R u48 Z2360 48),Z4929,(R (R Z7246 u89 89) u123 123)⟩,⟨Z1201,Z2864,Z5361,(R (R Z7721 u89 89) u123 123)⟩,⟨(R u32 Z1636 32),Z3388,(R Z6651 u105 105),(R u32 Z1636 32)⟩⟩,⟨⟨Z310,(R u112 Z2071 112),Z3854,Z7045⟩,⟨Z773,(R u112 Z2428 112),Z5043,(R Z7370 u105 105)⟩,⟨(R (R Z1275 u9 9) u17 17),(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5406,Z7772⟩,⟨Z1765,Z3467,(R Z6835 u89 89),Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3617,Z6896⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z2236 u105 105) u123 123),Z4743,(R (R Z7126 u89 89) u123 123)⟩,⟨(R (R Z962 u17 17) u51 51),(R u115 (R u113 Z2613 113) 115),Z5172,(R Z7610 u123 123)⟩,⟨(R u21 Z1477 21),Z3252,Z5772,(R (R Z7821 u105 105) u123 123)⟩⟩,⟨⟨Z159,Z1966,Z3680,(R Z6987 u89 89)⟩,⟨Z593,Z2313,Z4860,(R (R Z7156 u105 105) u123 123)⟩,⟨(R u21 Z1101 21),(R (R Z2783 u114 114) u117 117),Z5270,(R Z7706 u89 89)⟩,⟨(R u32 Z1579 32),Z3326,(R (R Z6505 u89 89) u105 105),(R u32 Z1579 32)⟩⟩,⟨⟨Z247,Z2017,Z3816,(R Z7016 u105 105)⟩,⟨Z697,(R u112 Z2375 112),Z4950,(R Z7263 u123 123)⟩,⟨(R u32 Z1219 32),Z2870,Z5378,(R (R Z7732 u89 89) u123 123)⟩,⟨(R u32 Z1642 32),Z3397,Z6725,(R u32 Z1642 32)⟩⟩,⟨⟨(R u69 Z328 69),(R (R Z2105 u9 9) u33 33),Z3873,Z7059⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2433 112),Z5078,(R Z7390 u123 123)⟩,⟨(R (R Z1354 u82 82) u89 89),(R u122 Z3092 122),Z5417,(R Z7778 u105 105)⟩,⟨(R (R Z1791 u33 33) u51 51),Z3495,(R Z6856 u105 105),(R (R Z1791 u33 33) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1924,Z3644,Z6908⟩,⟨Z519,(R u48 Z2247 48),Z4758,(R Z7135 u123 123)⟩,⟨Z991,Z2628,Z5188,(R (R Z7690 u89 89) u105 105)⟩,⟨Z1502,(R u48 (R u32 Z3274 32) 48),Z5833,(R (R Z7828 u105 105) u123 123)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1978,Z3712,Z6995⟩,⟨Z628,Z2318,Z4866,(R Z7168 u123 123)⟩,⟨Z1137,Z2797,Z5330,(R Z7711 u89 89)⟩,⟨(R u96 Z1599 96),Z3339,(R (R Z6526 u89 89) u123 123),(R u96 Z1599 96)⟩⟩,⟨⟨(R u69 Z277 69),(R u48 Z2039 48),Z3824,Z7022⟩,⟨Z721,(R u48 Z2402 48),Z5015,(R Z7272 u105 105)⟩,⟨(R u96 Z1241 96),(R u57 (R u49 Z2904 49) 57),Z5393,(R Z7746 u123 123)⟩,⟨(R u96 Z1658 96),Z3433,(R Z6741 u105 105),(R u96 Z1658 96)⟩⟩,⟨⟨Z377,(R Z2159 u58 58),Z3877,(R (R Z7084 u82 82) u89 89)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2460 48),Z5086,(R Z7446 u105 105)⟩,⟨Z1380,(R (R Z3152 u117 117) u121 121),Z5549,(R Z7797 u105 105)⟩,⟨Z1822,Z3503,(R Z6865 u105 105),Z1822⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1943,Z3658,(R Z6925 u105 105)⟩,⟨(R (R Z559 u67 67) u73 73),(R u48 Z2260 48),Z4789,Z7141⟩,⟨Z1014,(R u115 Z2663 115),Z5198,(R (R Z7695 u89 89) u123 123)⟩,⟨(R u32 Z1535 32),(R u112 (R u96 Z3309 96) 112),Z5871,(R Z7844 u123 123)⟩⟩,⟨⟨(R Z192 u67 67),Z1989,Z3756,(R Z7002 u105 105)⟩,⟨(R (R Z644 u5 5) u9 9),Z2341,Z4899,(R Z7195 u105 105)⟩,⟨(R u21 Z1160 21),(R u115 Z2818 115),Z5353,(R (R (R Z7716 u89 89) u105 105) u123 123)⟩,⟨(R u96 Z1605 96),Z3378,(R Z6635 u105 105),(R u96 Z1605 96)⟩⟩,⟨⟨Z293,(R u48 Z2050 48),Z3829,(R Z7029 u123 123)⟩,⟨Z739,(R u48 Z2408 48),Z5032,Z7323⟩,⟨(R u96 Z1247 96),(R u57 (R u49 Z2911 49) 57),Z5399,(R (R Z7752 u105 105) u123 123)⟩,⟨Z1749,Z3446,(R Z6757 u105 105),Z1749⟩⟩,⟨⟨Z405,(R u122 Z2181 122),Z3882,Z7103⟩,⟨Z900,(R u112 Z2473 112),Z5131,(R (R (R Z7515 u82 82) u89 89) u105 105)⟩,⟨(R u32 Z1419 32),(R Z3181 u58 58),Z5582,Z7804⟩,⟨Z1843,Z3519,(R Z6872 u123 123),Z1843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1869,Z3560,Z6892⟩,⟨(R Z484 u9 9),Z2212,Z4734,(R (R Z7121 u89 89) u105 105)⟩,⟨Z941,(R u115 (R u113 Z2602 113) 115),Z5153,(R (R Z7586 u89 89) u123 123)⟩,⟨(R u96 Z1452 96),Z3235,Z5766,(R Z7817 u123 123)⟩⟩,⟨⟨(R u1 Z104 1),Z1958,Z3668,(R Z6984 u89 89)⟩,⟨Z588,Z2295,Z4816,(R Z7152 u105 105)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R Z2759 u50 50) u53 53),Z5206,(R Z7701 u89 89)⟩,⟨(R u96 Z1559 96),Z3322,(R Z6143 u105 105),(R u96 Z1559 96)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z2001,Z3763,(R Z7009 u105 105)⟩,⟨Z679,(R u48 Z2361 48),Z4940,Z7257⟩,⟨(R u32 Z1210 32),Z2865,Z5362,(R Z7723 u89 89)⟩,⟨(R u32 Z1638 32),Z3392,Z6713,(R u32 Z1638 32)⟩⟩,⟨⟨Z320,(R u112 Z2073 112),Z3861,(R Z7046 u105 105)⟩,⟨Z774,(R u112 Z2429 112),Z5052,(R Z7377 u105 105)⟩,⟨Z1307,(R u57 Z3012 57),Z5407,(R Z7774 u123 123)⟩,⟨Z1770,Z3488,(R (R Z6837 u89 89) u123 123),Z1770⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3620,Z6897⟩,⟨(R (R Z510 u66 66) u73 73),(R Z2240 u123 123),Z4745,(R Z7130 u105 105)⟩,⟨(R (R Z983 u67 67) u81 81),(R u115 (R u113 Z2614 113) 115),Z5174,(R (R Z7616 u105 105) u123 123)⟩,⟨(R u21 Z1483 21),Z3253,Z5775,(R Z7822 u105 105)⟩⟩,⟨⟨Z160,Z1969,Z3703,(R Z6988 u89 89)⟩,⟨Z595,Z2314,Z4861,Z7159⟩,⟨(R u21 Z1102 21),(R (R Z2785 u114 114) u117 117),Z5273,(R Z7707 u89 89)⟩,⟨(R u32 Z1580 32),Z3327,(R (R Z6506 u89 89) u105 105),(R u32 Z1580 32)⟩⟩,⟨⟨Z267,Z2030,Z3820,(R Z7017 u105 105)⟩,⟨Z702,(R u112 Z2376 112),Z4971,(R Z7265 u105 105)⟩,⟨(R u32 Z1221 32),Z2878,Z5380,(R Z7734 u105 105)⟩,⟨(R u96 Z1644 96),Z3399,(R Z6729 u123 123),(R u96 Z1644 96)⟩⟩,⟨⟨(R Z351 u67 67),Z2136,Z3874,Z7060⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2435 112),Z5080,(R Z7416 u105 105)⟩,⟨Z1360,(R Z3103 u123 123),Z5543,(R (R Z7780 u105 105) u123 123)⟩,⟨Z1818,Z3498,(R Z6861 u123 123),Z1818⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1930,Z3645,(R Z6910 u105 105)⟩,⟨Z522,(R u48 Z2249 48),Z4760,Z7137⟩,⟨Z992,Z2647,Z5189,(R Z7691 u89 89)⟩,⟨Z1508,(R u48 (R u32 Z3280 32) 48),Z5839,(R Z7829 u105 105)⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1981,Z3716,Z6997⟩,⟨Z634,Z2331,Z4881,Z7179⟩,⟨Z1141,Z2807,Z5333,(R (R Z7712 u89 89) u105 105)⟩,⟨(R u96 Z1600 96),Z3352,(R (R Z6528 u89 89) u123 123),(R u96 Z1600 96)⟩⟩,⟨⟨(R u69 Z282 69),(R u48 Z2041 48),Z3825,Z7023⟩,⟨Z724,(R u48 Z2403 48),Z5017,(R Z7273 u105 105)⟩,⟨(R u96 Z1242 96),(R u57 (R u49 Z2907 49) 57),Z5395,(R Z7748 u105 105)⟩,⟨(R (R Z1735 u33 33) u50 50),Z3434,Z6742,(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨Z378,Z2177,Z3878,(R Z7090 u82 82)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2469 48),Z5087,(R Z7468 u105 105)⟩,⟨Z1383,(R (R Z3153 u117 117) u121 121),Z5564,(R Z7798 u105 105)⟩,⟨Z1825,Z3505,(R (R Z6867 u105 105) u123 123),Z1825⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1948,Z3660,(R Z6939 u105 105)⟩,⟨(R (R Z560 u67 67) u73 73),(R u112 Z2274 112),Z4791,(R Z7143 u123 123)⟩,⟨(R Z1037 u82 82),Z2734,Z5200,(R Z7697 u89 89)⟩,⟨(R u96 Z1546 96),(R u112 (R u96 Z3310 96) 112),(R Z6001 u105 105),(R u96 Z1546 96)⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),Z1990,Z3758,Z7003⟩,⟨(R u69 Z646 69),(R Z2343 u105 105),Z4914,(R Z7239 u89 89)⟩,⟨(R u21 Z1161 21),(R u115 Z2830 115),Z5356,(R (R Z7717 u89 89) u105 105)⟩,⟨(R u96 Z1607 96),Z3380,(R (R Z6646 u105 105) u123 123),(R u96 Z1607 96)⟩⟩,⟨⟨Z300,(R u112 Z2058 112),Z3830,(R Z7032 u123 123)⟩,⟨Z747,(R u48 Z2409 48),Z5036,(R Z7325 u105 105)⟩,⟨(R u57 Z1258 57),(R u57 (R u49 Z2913 49) 57),Z5401,(R Z7769 u105 105)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3456,(R Z6786 u105 105),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z459,(R u122 Z2182 122),Z3884,(R Z7105 u123 123)⟩,⟨(R (R Z906 u17 17) u50 50),(R u112 Z2474 112),Z5134,(R (R (R Z7520 u82 82) u89 89) u123 123)⟩,⟨(R u32 Z1425 32),Z3182,Z5685,(R Z7806 u123 123)⟩,⟨Z1848,Z3521,Z6885,Z1848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1871,Z3572,Z6893⟩,⟨(R (R Z506 u66 66) u73 73),Z2214,Z4737,(R Z7122 u89 89)⟩,⟨(R (R Z959 u17 17) u51 51),(R u115 (R u113 Z2604 113) 115),Z5155,Z7593⟩,⟨(R u96 Z1458 96),Z3236,Z5768,(R Z7818 u105 105)⟩⟩,⟨⟨Z154,Z1960,Z3670,(R (R Z6985 u89 89) u105 105)⟩,⟨Z590,Z2304,Z4824,(R Z7153 u105 105)⟩,⟨Z1095,(R (R Z2781 u114 114) u117 117),Z5225,(R (R Z7703 u89 89) u123 123)⟩,⟨(R u32 Z1577 32),Z3323,(R Z6205 u105 105),(R u32 Z1577 32)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z2002,Z3810,Z7010⟩,⟨Z680,(R u48 Z2363 48),Z4946,(R Z7258 u105 105)⟩,⟨(R u32 Z1216 32),Z2866,Z5374,(R (R Z7725 u89 89) u123 123)⟩,⟨(R u32 Z1639 32),Z3394,(R Z6720 u89 89),(R u32 Z1639 32)⟩⟩,⟨⟨(R Z323 u5 5),(R u57 Z2089 57),Z3866,(R Z7051 u123 123)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2430 112),Z5065,(R Z7378 u105 105)⟩,⟨Z1315,(R u57 Z3015 57),Z5413,(R Z7776 u105 105)⟩,⟨(R (R Z1788 u33 33) u51 51),Z3489,(R Z6841 u105 105),(R (R Z1788 u33 33) u51 51)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1899,Z3632,(R Z6899 u123 123)⟩,⟨Z512,Z2242,Z4749,Z7131⟩,⟨Z989,(R u115 (R u113 Z2617 113) 115),Z5177,(R Z7628 u123 123)⟩,⟨(R u21 Z1484 21),(R Z3260 u123 123),Z5784,(R Z7823 u105 105)⟩⟩,⟨⟨Z161,Z1970,Z3707,(R (R Z6990 u89 89) u123 123)⟩,⟨Z617,Z2315,Z4862,(R Z7161 u123 123)⟩,⟨(R u21 Z1105 21),Z2787,Z5308,(R Z7708 u89 89)⟩,⟨(R u32 Z1581 32),Z3328,(R (R Z6507 u89 89) u105 105),(R u32 Z1581 32)⟩⟩,⟨⟨(R Z270 u5 5),(R u48 Z2035 48),Z3821,(R Z7018 u105 105)⟩,⟨Z714,(R u112 Z2389 112),Z5013,Z7267⟩,⟨(R u96 Z1229 96),Z2879,Z5390,(R Z7739 u123 123)⟩,⟨(R u96 Z1645 96),Z3412,(R Z6737 u89 89),(R u96 Z1645 96)⟩⟩,⟨⟨Z353,Z2145,Z3875,Z7064⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2437 112),Z5081,(R (R Z7437 u89 89) u105 105)⟩,⟨Z1374,Z3105,Z5544,Z7787⟩,⟨Z1820,Z3500,(R Z6863 u105 105),Z1820⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1931,Z3649,Z6911⟩,⟨Z531,(R u48 Z2253 48),Z4768,(R Z7138 u105 105)⟩,⟨Z993,(R u115 Z2659 115),Z5194,(R Z7692 u89 89)⟩,⟨(R (R Z1513 u85 85) u89 89),(R u48 (R u32 Z3284 32) 48),Z5848,(R (R Z7832 u105 105) u123 123)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1984,Z3719,(R Z6999 u123 123)⟩,⟨(R (R Z640 u5 5) u9 9),Z2335,Z4885,(R Z7181 u105 105)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z2810 u51 51) u53 53),Z5338,(R (R Z7713 u89 89) u105 105)⟩,⟨(R u96 Z1601 96),Z3372,(R Z6573 u105 105),(R u96 Z1601 96)⟩⟩,⟨⟨(R u69 Z283 69),(R u48 Z2047 48),Z3826,(R Z7025 u123 123)⟩,⟨Z735,(R u48 Z2406 48),Z5019,(R Z7274 u105 105)⟩,⟨(R u96 Z1244 96),(R u57 (R u49 Z2908 49) 57),Z5396,(R Z7749 u105 105)⟩,⟨(R (R Z1736 u33 33) u50 50),Z3439,Z6744,(R (R Z1736 u33 33) u50 50)⟩⟩,⟨⟨Z379,(R u122 Z2178 122),Z3879,(R Z7091 u82 82)⟩,⟨Z894,(R u48 Z2471 48),Z5107,(R Z7470 u105 105)⟩,⟨(R (R Z1408 u89 89) u123 123),(R (R Z3156 u117 117) u121 121),Z5570,(R Z7799 u105 105)⟩,⟨Z1827,Z3515,(R Z6868 u105 105),Z1827⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1953,Z3661,(R (R Z6952 u82 82) u105 105)⟩,⟨(R (R Z562 u67 67) u73 73),(R u112 Z2279 112),Z4793,(R Z7145 u105 105)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z2750,Z5201,(R (R Z7698 u89 89) u105 105)⟩,⟨(R u96 Z1547 96),Z3317,(R Z6003 u105 105),(R u96 Z1547 96)⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),Z1993,Z3759,Z7004⟩,⟨Z654,(R u48 Z2350 48),Z4921,(R (R Z7241 u89 89) u105 105)⟩,⟨(R u21 Z1164 21),Z2840,Z5357,(R Z7718 u89 89)⟩,⟨(R u96 Z1608 96),Z3384,(R (R Z6648 u105 105) u123 123),(R u96 Z1608 96)⟩⟩,⟨⟨Z308,(R u112 Z2067 112),Z3831,(R Z7042 u89 89)⟩,⟨Z749,(R u48 Z2410 48),Z5038,(R Z7330 u123 123)⟩,⟨(R u57 Z1261 57),(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5402,Z7770⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z3460,(R Z6831 u89 89),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z472,Z2189,Z3885,(R Z7118 u89 89)⟩,⟨(R (R Z907 u17 17) u50 50),(R u112 Z2477 112),Z5149,(R (R Z7547 u82 82) u105 105)⟩,⟨(R u32 Z1430 32),(R Z3184 u58 58),Z5703,Z7808⟩,⟨Z1857,Z3524,(R Z6887 u82 82),Z1857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12766 ok12766)
