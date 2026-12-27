import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s28353 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 7583703081) (lf 7600842279266732589100) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491851) (lf 1157562557281550418) (lf 131406606491851) (lf 131406606491851)) (lf 7584161873)) (node (node (lf 44531361898509) (lf 1144021519950659638) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825541145) (lf 9298077849736501100602) (lf 3825541145) (lf 3825541145)) (node (lf 1098997070630109332) (lf 134149948997646) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2039929)) (node (node (lf 102815008776331) (lf 9297870665461944008728) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325167) (lf 141300800765985) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 134150754304026) (lf 8389369947) (lf 8389369947)) (lf 140204578889919)) (node (node (lf 3691372583) (lf 9371927859933582409756) (lf 3691372583) (lf 3691372583)) (node (lf 13490512069) (lf 1157536165915082788) (lf 13490512069) (lf 13490512069)) (node (lf 1621357445551554600) (lf 9002902911963730853926) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3326245))) (node (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 16241836212) (lf 9298086849239174463532) (lf 16241836212) (lf 16241836212)) (node (lf 5436465169) (lf 7305550241306580729868) (lf 5436465169) (lf 5436465169)) (lf 2056435)) (node (node (lf 46732801155093) (lf 1135039060579942512) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371881811994) (lf 8855365006862502707272) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14967038151) (lf 9224480000436622770190) (lf 14967038151) (lf 14967038151)) (lf 9445854497302812229816)) (node (node (lf 86322065875085) (lf 7526983236581629083676) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105533) (lf 1157552656979132428) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 9076743924857162055706) (lf 17114587355) (lf 17114587355)) (lf 2105585)) (node (node (lf 128104447402149) (lf 8043600158137004769310) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486246156383649867) (lf 13154656324) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1007723) (lf 111063962566726) (lf 1007723) (lf 1007723)) (lf 3506497))) (node (node (node (lf 95118293049483) (lf 3506557) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443154581) (lf 9371783754641110941742) (lf 16443154581) (lf 16443154581)) (node (lf 16174948497) (lf 130851279847436) (lf 16174948497) (lf 16174948497)) (lf 136905641205973)) (node (node (lf 116560313417877) (lf 7526983229984559317008) (lf 116560313417877) (lf 116560313417877)) (node (lf 4094009373) (lf 9372026965513663807564) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 7748380189865518874644) (lf 16711885015) (lf 16711885015)) (lf 140204578791611)) (node (node (lf 10551960982613844549646) (lf 9371720694350722990108) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 178126521434181) (lf 1157552657113350158) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827033) (lf 115459727441956) (lf 1827033) (lf 1827033)) (lf 3457297)) (node (node (lf 11068316686594672459788) (lf 8043708244528061857822) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436448843) (lf 17248927854) (lf 5436448843) (lf 5436448843)) (node (lf 7583932461) (lf 135254024044626) (lf 7583932461) (lf 7583932461)) (lf 3162443))) (node (node (node (lf 43433863667727) (lf 954870333587488792) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639143) (lf 8855364995867386429492) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158341) (lf 6125057700878335901710) (lf 64327135158341) (lf 64327135158341)) (lf 66528440148023)) (node (node (lf 1777817) (lf 5829873772398985314328) (lf 1777817) (lf 1777817)) (node (lf 4228341791) (lf 8855419057754612645974) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694811) (lf 7453223280784909303834) (lf 67626072694811) (lf 67626072694811)) (lf 114852675792889672658288700)) (node (node (lf 1319057) (lf 9150422815860589019164) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 738675003700289562) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990851) (lf 107763280150566) (lf 1990851) (lf 1990851)) (lf 3277083)) (node (node (lf 105015105872015) (lf 7527172394363048755240) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 1157536168196784198) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 9002920942854914785348) (lf 140203907735787) (lf 140203907735787)) (lf 3408225)))) (node (node (node (node (lf 581671) (lf 3309935) (lf 581671) (lf 581671)) (node (lf 11879702673) (lf 7527109346167288709164) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 1126027460996972648) (lf 122609439662223) (lf 122609439662223)) (lf 1153054011731804368)) (node (node (lf 10035389090458612408332) (lf 927851487487967304) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416639145) (lf 8043744288718243676218) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907539) (lf 7748515294555805351950) (lf 65427317907539) (lf 65427317907539)) (lf 66528306077785)) (node (node (lf 837756402579759242) (lf 7896161310237346398232) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516145) (lf 137449759055994) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 7748515301152875118618) (lf 8389369885) (lf 8389369885)) (lf 9445881521099734106302)) (node (node (lf 11678318759) (lf 6862945487022662680606) (lf 11678318759) (lf 11678318759)) (node (lf 15638012103) (lf 1157559255659610148) (lf 15638012103) (lf 15638012103)) (node (lf 128108474212521) (lf 9076707902657212792870) (lf 128108474212521) (lf 128108474212521)) (lf 3506473))) (node (node (node (lf 909811796654784651) (lf 3473785) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 64324987297813) (lf 8855419034664868462636) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 84671790792716) (lf 7583965257) (lf 7583965257)) (lf 68727597867061)) (node (node (lf 10182981059645553180693) (lf 5829855753602429288464) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12819325083) (lf 9298239987019668127816) (lf 12819325083) (lf 12819325083)) (node (lf 1777753) (lf 8559982885914686996500) (lf 1777753) (lf 1777753)) (lf 69827377979483)) (node (node (lf 6936696433977169445004) (lf 8043492070646436053020) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1450145) (lf 725160913396727822) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 9076843004048964386842) (lf 14967038111) (lf 14967038111)) (lf 3350935)) (node (node (lf 128105521160359) (lf 7822257243650597011486) (lf 128105521160359) (lf 128105521160359)) (node (lf 129206509478091) (lf 17248600134) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255266891) (lf 134153707094086) (lf 8255266891) (lf 8255266891)) (lf 3227973))) (node (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 8855364992568851546158) (lf 103915996881045) (lf 103915996881045)) (node (lf 185823237144659) (lf 8560181039900245147660) (lf 185823237144659) (lf 185823237144659)) (lf 139104664461493)) (node (node (lf 14429905055) (lf 6420241635954756255760) (lf 14429905055) (lf 14429905055)) (node (lf 12685107373) (lf 8855392031758801862734) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 111060607123476) (lf 14564368537) (lf 14564368537)) (lf 9372081034555501134010)) (node (node (lf 122606218076303) (lf 7600842270470639566876) (lf 122606218076303) (lf 122606218076303)) (node (lf 125908377215173) (lf 1107974028549603342) (lf 125908377215173) (lf 125908377215173)) (node (lf 1777873) (lf 135250937036836) (lf 1777873) (lf 1777873)) (lf 3227925)) (node (node (lf 103365905588388) (lf 8855419026968287068190) (lf 103365905588388) (lf 103365905588388)) (node (lf 5167996941) (lf 17248993398) (lf 5167996941) (lf 5167996941)) (node (lf 1639371844128178220) (lf 137454523727976) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3293515))) (node (node (node (lf 113810124972175) (lf 981891931620196380) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499303) (lf 9372026952319524274228) (lf 1499303) (lf 1499303)) (node (lf 102762974726248130400632852) (lf 7305658328797149446158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1684412239320891446)) (node (node (lf 32437673631771) (lf 7895909108658213191704) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 9150666044325327929434) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066907) (lf 9076536759274302636058) (lf 122610245066907) (lf 122610245066907)) (lf 140754468896956)) (node (node (lf 160532187643941) (lf 8043699236229295472668) (lf 160532187643941) (lf 160532187643941)) (node (lf 117661167575234) (lf 10805788698) (lf 117661167575234) (lf 117661167575234)) (node (lf 15638241445) (lf 127554489745446) (lf 15638241445) (lf 15638241445)) (lf 3440925)) (node (node (lf 855780697969049742) (lf 9298077839840896450600) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556239) (lf 1157562556476244038) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 9224480030123436720196) (lf 132507191861423) (lf 132507191861423)) (lf 3514795)))) (node (node (node (node (lf 13490266265) (lf 3539313) (lf 13490266265) (lf 13490266265)) (node (lf 16174686381) (lf 8855337969871575646252) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 1126030759531855982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577896691)) (node (node (lf 14026940559) (lf 1144026468625399884) (lf 14026940559) (lf 14026940559)) (node (lf 12416622745) (lf 9298140900131284402234) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 8781559984283183562766) (lf 135804250415303) (lf 135804250415303)) (lf 113643749955258445950812216)) (node (node (lf 981886983952621706) (lf 9372080980121890029592) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564861) (lf 10805673996) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 7748524308352129875994) (lf 6376087583) (lf 6376087583)) (lf 2105473)) (node (node (lf 57727112241189) (lf 8043555122140730982430) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564270277) (lf 891803996489564198) (lf 14564270277) (lf 14564270277)) (node (lf 136904835670185) (lf 108864805060676) (lf 136904835670185) (lf 136904835670185)) (lf 3391797))) (node (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622757) (lf 9150666019036560490540) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 91268860657676) (lf 14027448521) (lf 14027448521)) (lf 1675407239156768820)) (node (node (lf 99516339658901) (lf 9150269686876188377104) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004373065261210) (lf 9298086866831360507980) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385289) (lf 90169885884436) (lf 5973385289) (lf 5973385289)) (lf 13946306041455445885018)) (node (node (lf 846764701413179532) (lf 9371657643955939688476) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1614019) (lf 9529729038) (lf 1614019) (lf 1614019)) (node (lf 778329) (lf 9224470999834437779482) (lf 778329) (lf 778329)) (lf 3514795)) (node (node (lf 12416524453) (lf 9150422816960100646942) (lf 12416524453) (lf 12416524453)) (node (lf 129206375243915) (lf 14093533217) (lf 129206375243915) (lf 129206375243915)) (node (lf 137454927306954) (lf 127556905664586) (lf 137454927306954) (lf 137454927306954)) (lf 3211591))) (node (node (node (lf 918828891648401546) (lf 3539327) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424645268) (lf 9298239972726016966702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 133605361361107) (lf 7748299121773691174926) (lf 133605361361107) (lf 133605361361107)) (lf 9298276040563618513076)) (node (node (lf 117659959279768) (lf 8043618164838932889616) (lf 117659959279768) (lf 117659959279768)) (node (lf 12685058205) (lf 9298239990318203011150) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 134150351650836) (lf 1794139) (lf 1794139)) (lf 9372076526007534436538)) (node (node (lf 1318945) (lf 6863008536317934354460) (lf 1318945) (lf 1318945)) (node (lf 1026932878649893058) (lf 1157532866306408468) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1712289) (lf 7453376408669798318116) (lf 1712289) (lf 1712289)) (lf 3375385)) (node (node (lf 846773498580074636) (lf 9298239963929923944478) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082885) (lf 1157533969039278148) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 135256305746036) (lf 69826572574799) (lf 69826572574799)) (lf 3227987))) (node (node (node (lf 113811198697611) (lf 981891931754414110) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577454263) (lf 8855419040162426601526) (lf 16577454263) (lf 16577454263)) (node (lf 134704470319301) (lf 9002758783581515202574) (lf 134704470319301) (lf 134704470319301)) (lf 140204444672183)) (node (node (lf 1270046982769180699) (lf 9371648634557661675544) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325111) (lf 9298276037806919712880) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 7748380193164053757978) (lf 138003407855771) (lf 138003407855771)) (lf 69827243728959)) (node (node (lf 125906229469349) (lf 8043708243428550230044) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259987013) (lf 1157536165243994138) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099005867796758692) (lf 137450094542886) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3473695)) (node (node (lf 8781505959783715618958) (lf 9298086847040151207976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967755) (lf 1157552661139882058) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773255855) (lf 9224471024023693590598) (lf 140203773255855) (lf 140203773255855)) (lf 3228003)))) (node (node (node (node (lf 13423149208) (lf 3342709) (lf 13423149208) (lf 13423149208)) (node (lf 12550856885) (lf 9150503889449974857772) (lf 12550856885) (lf 12550856885)) (node (lf 8781650092016033906830) (lf 1126035157578367094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846348531)) (node (node (lf 7674638256168252850316) (lf 1144027568137027662) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 8855355999663247949896) (lf 16711622809) (lf 16711622809)) (node (lf 14967038163) (lf 9224317870850037137422) (lf 14967038163) (lf 14967038163)) (lf 136905775456473)) (node (node (lf 51129237069845) (lf 6641539521041959993372) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105535) (lf 1157533965281181708) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 9224263834251578359834) (lf 6375989279) (lf 6375989279)) (lf 1056881)) (node (node (lf 10920940896786848227364) (lf 6862999530218191224862) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 8560262142083443769540) (lf 1157559255793827878) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020815994978472) (lf 130855037943876) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375425))) (node (node (node (lf 1207006484530167821) (lf 3375485) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12685058197) (lf 9372062976718496792620) (lf 12685058197) (lf 12685058197)) (node (lf 16174948557) (lf 108861046964236) (lf 16174948557) (lf 16174948557)) (lf 139104664576181)) (node (node (lf 98966516727957) (lf 7600761199080276983824) (lf 98966516727957) (lf 98966516727957)) (node (lf 4094124061) (lf 8855419052257054507084) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 91269397528596) (lf 5973286937) (lf 5973286937)) (lf 140204713140459)) (node (node (lf 10551816850933027127310) (lf 7527046286976412385308) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1613893) (lf 1157532865903755278) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 7453232293481722200100) (lf 729169) (lf 729169)) (lf 3293453)) (node (node (lf 8560118009301034123428) (lf 7600977379558972555294) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634004080183119200394) (lf 15570575464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389484589) (lf 137452510462026) (lf 8389484589) (lf 8389484589)) (lf 3424585))) (node (node (node (lf 25840603766799) (lf 927848735286345744) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437512784544570728486) (lf 8043618184630142189620) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1089990970954113218) (lf 84671925010446) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9298276040562678857908)) (node (node (lf 1261056277933719577) (lf 8855364976076177129488) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16980091037) (lf 9372081009808703979598) (lf 16980091037) (lf 16980091037)) (node (lf 52232909840411) (lf 9224443974938138624020) (lf 52232909840411) (lf 52232909840411)) (lf 8389615709)) (node (node (lf 270353) (lf 7822257242551085383708) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 1157552657516003348) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 7748542328248197529636) (lf 1990885) (lf 1990885)) (lf 3490073)) (node (node (lf 91277957943850287122137102) (lf 8855220874082240544808) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936861435992506508) (lf 1157555959272161348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503584177088541573198) (lf 7748524331441874059332) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3391829))) (node (node (node (lf 927837190414786698) (lf 954870335063883822) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639543) (lf 9372080996614564446262) (lf 8120639543) (lf 8120639543)) (node (lf 119311307415701) (lf 111060204470286) (lf 119311307415701) (lf 119311307415701)) (lf 1144050661371822294)) (node (node (lf 102815008792731) (lf 6862900447727854010392) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 88520216551438) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967331803290) (lf 111061009776666) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 115457138711704186634616894)) (node (node (lf 125356406538405) (lf 8855401011470265925660) (lf 125356406538405) (lf 125356406538405)) (node (lf 12101532535098593321030) (lf 1157559254988521498) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129453998121) (lf 9002893904764476096550) (lf 62129453998121) (lf 62129453998121)) (lf 3195173)) (node (node (lf 3288719377) (lf 9372026945722454507560) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967695) (lf 1157562556744679498) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788145326) (lf 9224444009022999085138) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3178857))))) (node (node (node (node (node (lf 1589386) (lf 3211631) (lf 1589386) (lf 1589386)) (node (lf 7583703057) (lf 8855220876281263800364) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 1157555961688080488) (lf 122609439694991) (lf 122609439694991)) (lf 111225898279995991730552880)) (node (node (lf 10035389081661512728588) (lf 900827140340645946) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8120639529) (lf 8043708259921224646714) (lf 8120639529) (lf 8120639529)) (node (lf 1098995421161226388) (lf 135249460641806) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528440393833)) (node (node (lf 120407194820747) (lf 7822230218754297856024) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325151) (lf 141302814277665) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 135250265948186) (lf 6241869853) (lf 6241869853)) (lf 140204578824415)) (node (node (lf 1324087980348211239) (lf 9298239962830412316700) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035271) (lf 1157540563961659428) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361843598065704) (lf 7748542329347709157414) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309863))) (node (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 16241868980) (lf 9371873825534146887724) (lf 16241868980) (lf 16241868980)) (node (lf 5436448841) (lf 7748272099076415275020) (lf 5436448841) (lf 5436448841)) (lf 1990867)) (node (node (lf 46732801187861) (lf 1144046259834699888) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107355) (lf 9150512912042392404040) (lf 12685107355) (lf 12685107355)) (node (lf 16577716439) (lf 84672327663636) (lf 16577716439) (lf 16577716439)) (lf 9445854497302006923448)) (node (node (lf 103914386186389) (lf 7600770212876601507868) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515697) (lf 1157559254048997388) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 9224317877447106904090) (lf 14967070879) (lf 14967070879)) (lf 3187075)) (node (node (lf 11879653543) (lf 7379535385880762466334) (lf 11879653543) (lf 11879653543)) (node (lf 1486246157188956235) (lf 17248583748) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 876619) (lf 115462009143366) (lf 876619) (lf 876619)) (lf 3522881))) (node (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973625493) (lf 7600977388355065577518) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 134149814779916) (lf 1728595) (lf 1728595)) (lf 136905641205941)) (node (node (lf 12282224793) (lf 7822131135164449013776) (lf 12282224793) (lf 12282224793)) (node (lf 8389107757) (lf 9298276018015710412876) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 9002758786880050085908) (lf 14564384921) (lf 14564384921)) (lf 140204578660539)) (node (node (lf 10671579279) (lf 6715398554930970476572) (lf 10671579279) (lf 10671579279)) (node (lf 178126521466949) (lf 1157555955648282638) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 127554355527716) (lf 1827025) (lf 1827025)) (lf 3490065)) (node (node (lf 97318390243469) (lf 8855364983772758523934) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996997) (lf 16375513121) (lf 5167996997) (lf 5167996997)) (node (lf 8389238829) (lf 137453047332946) (lf 8389238829) (lf 8389238829)) (lf 3195211))) (node (node (node (lf 87420906365067) (lf 963877532842246168) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819292327) (lf 8855419039062914973748) (lf 12819292327) (lf 12819292327)) (node (lf 46734814781461) (lf 90169483231246) (lf 46734814781461) (lf 46734814781461)) (lf 69826975031351)) (node (node (lf 12416393365) (lf 6862891440528599253016) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 9298239994716249522262) (lf 8523341883) (lf 8523341883)) (node (lf 67626072629275) (lf 7748371185964799000602) (lf 67626072629275) (lf 67626072629275)) (lf 140754468946164)) (node (node (lf 1351717) (lf 9297996768450533867548) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 738675009941438490) (lf 118211393167559) (lf 118211393167559)) (node (lf 133056612303042) (lf 108862791794726) (lf 133056612303042) (lf 133056612303042)) (lf 3293467)) (node (node (lf 131404458746023) (lf 7600959370658021179432) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806795) (lf 1157552660871446598) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507192090799) (lf 9076707919149887209540) (lf 132507192090799) (lf 132507192090799)) (lf 3440993)))) (node (node (node (node (lf 11342651537) (lf 3457393) (lf 11342651537) (lf 11342651537)) (node (lf 16174686383) (lf 8043618180232095678508) (lf 16174686383) (lf 16174686383)) (node (lf 131405532684431) (lf 1157562558757945448) (lf 131405532684431) (lf 131405532684431)) (lf 1153054011731804336)) (node (node (lf 9731956877) (lf 1080973874818842696) (lf 9731956877) (lf 9731956877)) (node (lf 12416639129) (lf 8855401027962940342330) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 9224254820455253835790) (lf 65426781003847) (lf 65426781003847)) (lf 66528306077753)) (node (node (lf 981871590655615114) (lf 9150548914451132366872) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1056831) (lf 1157503178955145228) (lf 1056831) (lf 1056831)) (node (lf 6376087639) (lf 8560172040397571784730) (lf 6376087639) (lf 6376087639)) (lf 9445881521099733975230)) (node (node (lf 12215189671) (lf 8043537107742221467678) (lf 12215189671) (lf 12215189671)) (node (lf 128107132035269) (lf 11140382753) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 9224281855247157641254) (lf 136905372803273) (lf 136905372803273)) (lf 3522857))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136868) (lf 9150566939844758159404) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436416017) (lf 7748326142271943819276) (lf 5436416017) (lf 5436416017)) (lf 66528305913909)) (node (node (lf 1243039680132481045) (lf 7822104113566684741648) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16845889723) (lf 9372026963314640552008) (lf 16845889723) (lf 16845889723)) (node (lf 5973401685) (lf 9076491719979493965844) (lf 5973401685) (lf 5973401685)) (lf 69827377979451)) (node (node (lf 720662262378037388) (lf 8855148809891132719132) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2105521) (lf 1157509776159227918) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 9224416956638909235226) (lf 17114587343) (lf 17114587343)) (lf 3416479)) (node (node (lf 15637749927) (lf 7896044219945569435678) (lf 15637749927) (lf 15637749927)) (node (lf 113813212455051) (lf 13556596769) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846282987) (lf 135253218738246) (lf 16846282987) (lf 16846282987)) (lf 3260741))) (node (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702859460773) (lf 9150512897748741242926) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505580115) (lf 9076689873965052117004) (lf 185823505580115) (lf 185823505580115)) (lf 139104664330421)) (node (node (lf 12215107736) (lf 7600833256674315042832) (lf 12215107736) (lf 12215107736)) (node (lf 12685107357) (lf 8855401038958056620110) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 115458653700116) (lf 16711885001) (lf 16711885001)) (lf 9372081034555501002938)) (node (node (lf 12819095695) (lf 8043564128240474112028) (lf 12819095695) (lf 12819095695)) (node (lf 125908377247941) (lf 1125988427059118094) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105561) (lf 137449960325156) (lf 2105561) (lf 2105561)) (lf 3277077)) (node (node (lf 96768634421388) (lf 9150566932148176764958) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436448837) (lf 16778215457) (lf 5436448837) (lf 5436448837)) (node (lf 1639378441197944876) (lf 134156391448686) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3342667))) (node (node (node (lf 113811198713999) (lf 878304192522305566) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577388711) (lf 9372080995515052818484) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726248130400518164) (lf 7453232281387094294542) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1684415537855774774)) (node (node (lf 50029859676187) (lf 8043483061248158040088) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 9298239996915272777818) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356811) (lf 9224110711864247484442) (lf 138003676356811) (lf 138003676356811)) (lf 2089087)) (node (node (lf 160532187676709) (lf 8855355975473992138780) (lf 160532187676709) (lf 160532187676709)) (node (lf 117661570228418) (lf 17248239642) (lf 117661570228418) (lf 117661570228418)) (node (lf 16443547845) (lf 130853024677926) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 1071961176731410598) (lf 9371864816135868874792) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197523471) (lf 945866983227408458) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485263) (lf 7748542346939895201862) (lf 140203773485263) (lf 140203773485263)) (lf 3539297)))) (node (node (node (node (lf 11275534480) (lf 3178869) (lf 11275534480) (lf 11275534480)) (node (lf 11879653521) (lf 7600977387255553949740) (lf 11879653521) (lf 11879653521)) (node (lf 8781587041621250719886) (lf 1157562559160598638) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16846332147)) (node (node (lf 11879456909) (lf 954876383787122766) (lf 11879456909) (lf 11879456909)) (node (lf 16711622837) (lf 9371927876426256826426) (lf 16711622837) (lf 16711622837)) (node (lf 14564384967) (lf 9076707889463073259534) (lf 14564384967) (lf 14564384967)) (lf 113643749955258445145505848)) (node (node (lf 1286173) (lf 6198817663272125448220) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 17248124940) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 8560181047596826542106) (lf 8523604055) (lf 8523604055)) (lf 1056895)) (node (node (lf 57727649128485) (lf 9371720695450234617886) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012101) (lf 1157540564095877158) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621449416) (lf 111063828348996) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359031))) (node (node (node (lf 42334217805837) (lf 3244411) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622741) (lf 9298239971626505338924) (lf 12416622741) (lf 12416622741)) (node (lf 16174948559) (lf 7231871351402665394188) (lf 16174948559) (lf 16174948559)) (lf 1675405039931916340)) (node (node (lf 117108525703317) (lf 5829873768000938803216) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548349) (lf 8855392030659290234956) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 7231862348601457147924) (lf 8120901717) (lf 8120901717)) (lf 13946306041455445884986)) (node (node (lf 34636696870927) (lf 6862945485923151052828) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630403) (lf 10805690382) (lf 1630403) (lf 1630403)) (node (lf 778321) (lf 9224480007033692536858) (lf 778321) (lf 778321)) (lf 3547567)) (node (node (lf 128105521160357) (lf 9297996769550045495326) (lf 128105521160357) (lf 128105521160357)) (node (lf 129207314800843) (lf 14093918290) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389533803) (lf 130855440597066) (lf 8389533803) (lf 8389533803)) (lf 3293511))) (node (node (node (lf 918828892453707914) (lf 878285499884830736) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1499191) (lf 9372026949020989390894) (lf 1499191) (lf 1499191)) (node (lf 133605361377491) (lf 9002677718788222386190) (lf 133605361377491) (lf 133605361377491)) (lf 9298276040563618382004)) (node (node (lf 14362787998) (lf 7600977371862391160848) (lf 14362787998) (lf 14362787998)) (node (lf 16980091061) (lf 9372026966613175435342) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978123) (lf 135249863294996) (lf 67626206978123) (lf 67626206978123)) (lf 2072701)) (node (node (lf 270367) (lf 8043600157037493141532) (lf 270367) (lf 270367)) (node (lf 1026937276696404162) (lf 1157533965818052628) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1153043564894748832) (lf 7748524313849688014884) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3408153)) (node (node (lf 1433647) (lf 9372026940224896368670) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1157536168062566468) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 137455329034356) (lf 69826572574767) (lf 69826572574767)) (lf 3277139))) (node (node (node (lf 113811198828687) (lf 954870334661230632) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388711) (lf 9150666024534118629430) (lf 16577388711) (lf 16577388711)) (node (lf 117112149942421) (lf 9076545759876487626766) (lf 117112149942421) (lf 117112149942421)) (lf 136905775308983)) (node (node (lf 1270064574955225115) (lf 6198817661073102192664) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325103) (lf 9372063014101892137072) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331868874) (lf 9224119719063502241818) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 69826975227999)) (node (node (lf 125906229502117) (lf 8043735265026314502172) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 1157540563290570778) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 7305793449980110340134) (lf 1908841) (lf 1908841)) (lf 3490079)) (node (node (lf 1071961176664227982) (lf 8855419032465845207080) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858300559) (lf 1157555959674814538) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788374734) (lf 8781596046065551425610) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3260771)))) (node (node (node (node (lf 109962438312080) (lf 3211639) (lf 109962438312080) (lf 109962438312080)) (node (lf 16308986039) (lf 9298077842039919706156) (lf 16308986039) (lf 16308986039)) (node (lf 1712209) (lf 1157562559697469558) (lf 1712209) (lf 1712209)) (lf 16577880275)) (node (node (lf 1220629) (lf 981901280086278228) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9150503904843137646664) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 9224443971639603740686) (lf 135804116164807) (lf 135804116164807)) (lf 136905775456441)) (node (node (lf 33537051025421) (lf 6715326497336932417564) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548473) (lf 1157536164304470028) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 8560235090792355086362) (lf 8523603999) (lf 8523603999)) (lf 2105599)) (node (node (lf 97318121824421) (lf 7822230222052832739358) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 1157560355305472038) (lf 1663051) (lf 1663051)) (node (lf 1117024664621220008) (lf 134153572876356) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3408193))) (node (node (node (lf 86321394720907) (lf 3391869) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443220149) (lf 9372080991117006307372) (lf 16443220149) (lf 16443220149)) (node (lf 14027432081) (lf 111060070252556) (lf 14027432081) (lf 14027432081)) (lf 139104933028069)) (node (node (lf 116558702772373) (lf 8043483056850111528976) (lf 116558702772373) (lf 116558702772373)) (node (lf 8389107771) (lf 9298140910026889052236) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 7231871355800711905300) (lf 8120901657) (lf 8120901657)) (lf 139105067163835)) (node (node (lf 10551960966121102983182) (lf 8043555121041219354652) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 46734412161093) (lf 891801246435426318) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 107763145932836) (lf 1056857) (lf 1056857)) (lf 3326221)) (node (node (lf 1417261) (lf 8043699237328807100446) (lf 1417261) (lf 1417261)) (node (lf 8634058123378647646346) (lf 17248878696) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7181279277) (lf 127557442535506) (lf 7181279277) (lf 7181279277)) (lf 3457353))) (node (node (node (lf 43432789811215) (lf 954870333050617872) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639143) (lf 7527172400960118521908) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 7748326143371455447054) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 10330573028833030774804) (lf 9298239956233342550032) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1564735) (lf 9298239993616737894484) (lf 1564735) (lf 1564735)) (node (lf 67626341195803) (lf 90170288537626) (lf 67626341195803) (lf 67626341195803)) (lf 8389615677)) (node (node (lf 1319071) (lf 7896044218846057807900) (lf 1319071) (lf 1319071)) (node (lf 5302198343) (lf 1071945231933227028) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 9224281854147646013476) (lf 1876163) (lf 1876163)) (lf 3522841)) (node (node (lf 97318524477583) (lf 9150368779262130241576) (lf 97318524477583) (lf 97318524477583)) (node (lf 114362968260748) (lf 1157559257807093828) (lf 114362968260748) (lf 114362968260748)) (node (lf 13503584177088541573166) (lf 8781541999571487998020) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3424597))) (node (node (node (lf 927837191354318991) (lf 981891932828155950) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825639465) (lf 8043681238323460374586) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 115458251046926) (lf 134704470204565) (lf 134704470204565)) (lf 1144050661371822262)) (node (node (lf 102814874558603) (lf 7822131139562495524888) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292319) (lf 88520619204628) (lf 12819292319) (lf 12819292319)) (node (lf 1126020317460381850) (lf 115459056353306) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 115457138711704186097745982)) (node (node (lf 125356406571173) (lf 8855419025868775440412) (lf 125356406571173) (lf 125356406571173)) (node (lf 12101532535098593321028) (lf 1157560354500165658) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500509225) (lf 7453376409769309945894) (lf 66527500509225) (lf 66527500509225)) (lf 3227941)) (node (node (lf 3288703017) (lf 9372062974519473537064) (lf 3288703017) (lf 3288703017)) (node (lf 122609439695047) (lf 1157552661676752978) (lf 122609439695047) (lf 122609439695047)) (lf 1144045712696787118) (lf 3211625))))) (node (node (node (node (node (lf 319503) (lf 3244399) (lf 319503) (lf 319503)) (node (lf 11879702701) (lf 9371729710346070769708) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717199) (lf 1157559260223012968) (lf 131405532717199) (lf 131405532717199)) (lf 132507192074417)) (node (node (lf 82209907429036952849072140) (lf 954870335869190202) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 8043735281518988918842) (lf 8120639513) (lf 8120639513)) (node (lf 1098997070629994644) (lf 137448483930126) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 66528440393817)) (node (node (lf 120409073901723) (lf 8043618169236979400728) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371806279240076607646) (lf 141303619682337) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369941) (lf 137449289236506) (lf 8389369941) (lf 8389369941)) (lf 140204578824383)) (node (node (lf 100617059377319) (lf 9372026939125384740892) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 1157552658589745188) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899593) (lf 8781559997477323096102) (lf 136904835899593) (lf 136904835899593)) (lf 3424553))) (node (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 16241868982) (lf 9150539918246993887276) (lf 16241868982) (lf 16241868982)) (node (lf 7583965261) (lf 81373255860236) (lf 7583965261) (lf 7583965261)) (lf 2007157)) (node (node (lf 1243022086335823893) (lf 1144052856904466556) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16845873339) (lf 8855419050058031251528) (lf 16845873339) (lf 16845873339)) (node (lf 16577650887) (lf 7305604288900155785236) (lf 16577650887) (lf 16577650887)) (lf 9445854496202495295672)) (node (node (lf 103914386186381) (lf 7822131141761518780444) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515681) (lf 1157560353560641548) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 8781695098869074690074) (lf 14967038159) (lf 14967038159)) (lf 3252619)) (node (node (lf 128104984289447) (lf 7527109338470707314718) (lf 128104984289447) (lf 128104984289447)) (node (lf 1486246157188972619) (lf 13288128545) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255299691) (lf 127556637229126) (lf 8255299691) (lf 8255299691)) (lf 3547567))) (node (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 8855355985369596788782) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033618231379) (lf 135249326424076) (lf 50033618231379) (lf 50033618231379)) (lf 136905641074869)) (node (node (lf 14429708441) (lf 7895918111459421437968) (lf 14429708441) (lf 14429708441)) (node (lf 8389107741) (lf 9372062994310682837068) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 107762072190996) (lf 14564368585) (lf 14564368585)) (lf 138004481663163)) (node (node (lf 12819095707) (lf 6862972507520915324956) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 1098966829294845966) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 130852890460196) (lf 2105567) (lf 2105567)) (lf 3522833)) (node (node (lf 103915460010125) (lf 8043735266125826129950) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 17248977012) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441600843852) (lf 130857453863016) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3244363))) (node (node (node (lf 96216999387275) (lf 878288799225069596) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564855) (lf 9150666023434607001652) (lf 1564855) (lf 1564855)) (node (lf 64327135158293) (lf 91268994875406) (lf 64327135158293) (lf 64327135158293)) (lf 1684415537923154006)) (node (node (lf 14564139161) (lf 7526974227183351070744) (lf 14564139161) (lf 14564139161)) (node (lf 4228309039) (lf 9372026971011221946454) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 8560027925209495666714) (lf 122610245066955) (lf 122610245066955)) (lf 1153060609606975676)) (node (node (lf 29140078370853) (lf 9371783744745506291740) (lf 29140078370853) (lf 29140078370853)) (node (lf 963883583378350274) (lf 1157516374034399258) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16443580645) (lf 111061815083046) (lf 16443580645) (lf 16443580645)) (lf 3375389)) (node (node (lf 131403384938639) (lf 9371846801737359360040) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 1157560357452955718) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735759) (lf 9224281871739832057924) (lf 140203907735759) (lf 140203907735759)) (lf 3473761)))) (node (node (node (node (lf 13490135185) (lf 3482023) (lf 13490135185) (lf 13490135185)) (node (lf 11879686313) (lf 9297996777246626889772) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491791) (lf 1157559260625666158) (lf 131406606491791) (lf 131406606491791)) (lf 1153054011731607728)) (node (node (lf 97316511015053) (lf 1144024269602144328) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622839) (lf 8855419042361449857082) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 7748524301755060109326) (lf 119311441748167) (lf 119311441748167)) (lf 113643749955258445950943320)) (node (node (lf 981886983952629915) (lf 9150566928849641881624) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466993) (lf 1157506477490077708) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 9224254827052323602458) (lf 6376087631) (lf 6376087631)) (lf 9445881521099197104318)) (node (node (lf 12215238823) (lf 6862963501421172195358) (lf 12215238823) (lf 12215238823)) (node (lf 14027399365) (lf 11141390374) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803241) (lf 9002956955159259398182) (lf 136905372803241) (lf 136905372803241)) (lf 3391789))) (node (node (node (lf 24740957921293) (lf 3539321) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716799950966136852) (lf 9298140892434703007788) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7583965201) (lf 6125057699778824273932) (lf 7583965201) (lf 7583965201)) (lf 68727329169461)) (node (node (lf 1243039680132513813) (lf 7895891089861657165840) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001528610971) (lf 9372081006510169096264) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901719) (lf 9224065672569438814228) (lf 8120901719) (lf 8120901719)) (lf 68727731871803)) (node (node (lf 846764701413228692) (lf 9150296715071022415900) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 2105505) (lf 747686058359308302) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 9224443978236673507354) (lf 14966972575) (lf 14966972575)) (lf 3449251)) (node (node (lf 11879653541) (lf 8043618172535514284062) (lf 11879653541) (lf 11879653541)) (node (lf 129207314784459) (lf 13557309514) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 137452242026566) (lf 16040943819) (lf 16040943819)) (lf 3293509))) (node (node (node (lf 774704907479523466) (lf 3473791) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134702859460757) (lf 9298086850338686091310) (lf 134702859460757) (lf 134702859460757)) (node (lf 185823505596499) (lf 9224281840953506480140) (lf 185823505596499) (lf 185823505596499)) (lf 134705544077493)) (node (node (lf 14362591384) (lf 7527055287578597376016) (lf 14362591384) (lf 14362591384)) (node (lf 16980091067) (lf 8855419053356566134862) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 127553281785876) (lf 14564270233) (lf 14564270233)) (lf 9372081034554964132026)) (node (node (lf 14966841503) (lf 6862999529118679597084) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 1157562552718147598) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1777825) (lf 9002893903664964468772) (lf 1777825) (lf 1777825)) (lf 3293461)) (node (node (lf 103365905588364) (lf 9298140884738121613342) (lf 103365905588364) (lf 103365905588364)) (node (lf 6241755205) (lf 16778535034) (lf 6241755205) (lf 6241755205)) (node (lf 1957999) (lf 135255903092846) (lf 1957999) (lf 1957999)) (lf 3539279))) (node (node (node (lf 96217938911371) (lf 900827138461597726) (lf 96217938911371) (lf 96217938911371)) (node (lf 2023607) (lf 8043618185729653817398) (lf 2023607) (lf 2023607)) (node (lf 119311307530437) (lf 7748380186566983991310) (lf 119311307530437) (lf 119311307530437)) (lf 136905775538391)) (node (node (lf 50031738724379) (lf 8855139800492854706200) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 9372026973210245202010) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 91269800181786) (lf 138003407855819) (lf 138003407855819)) (lf 69827243729007)) (node (node (lf 99517413531813) (lf 9298077833243826683932) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 1157532866709061658) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 134151559610406) (lf 16443547813) (lf 16443547813)) (lf 3359007)) (node (node (lf 1071953480082833550) (lf 8855364989270316662824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100949364644900102929432590) (lf 1157540566511796298) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485231) (lf 9224281872839343685702) (lf 140203773485231) (lf 140203773485231)) (lf 3162467)))) (node (node (node (node (lf 13423018128) (lf 3277173) (lf 13423018128) (lf 13423018128)) (node (lf 16174686377) (lf 8043699245025388494892) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 1157560360539963508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443662547)) (node (node (lf 14026940557) (lf 981897981551394894) (lf 14026940557) (lf 14026940557)) (node (lf 12416524441) (lf 9298239979323086733370) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 9224281842053018107918) (lf 122609976631495) (lf 122609976631495)) (lf 113643749955257345633878072)) (node (node (lf 15944730714125) (lf 6346391615862070296604) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 882794047046451212) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 9002902905366661087258) (lf 6376054815) (lf 6376054815)) (lf 1056893)) (node (node (lf 10920724719606218145828) (lf 6862972508620426952734) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15638077641) (lf 1157552658723962918) (lf 15638077641) (lf 15638077641)) (node (lf 1117024664621449384) (lf 115461874925636) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3522875))) (node (node (node (lf 1206988891270283277) (lf 3277179) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16443187381) (lf 9372026947921477763116) (lf 16443187381) (lf 16443187381)) (node (lf 14027448465) (lf 7305658327697637818380) (lf 14027448465) (lf 14027448465)) (lf 1675407238955171892)) (node (node (lf 117110136316053) (lf 6420169578360718196752) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 8855401037858544992332) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 7305649324896429572116) (lf 5973385241) (lf 5973385241)) (lf 13946297033705294348346)) (node (node (lf 52228882915343) (lf 8043537106642709839900) (lf 52228882915343) (lf 52228882915343)) (node (lf 1663171) (lf 17248141326) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 91270471270436) (lf 761945) (lf 761945)) (lf 3383707)) (node (node (lf 15637749925) (lf 9371783745845017919518) (lf 15637749925) (lf 15637749925)) (node (lf 120410416439435) (lf 17248698450) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584178221) (lf 134153975529546) (lf 7584178221) (lf 7584178221)) (lf 3375433))) (node (node (node (lf 918828892453732493) (lf 878288798419763216) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1396149973103861798) (lf 9372062977818008420398) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 1089988771796639938) (lf 9076464695083194810382) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 9150688575524852891828)) (node (node (lf 1253401) (lf 9371864802941729341456) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 9298276019115222040654) (lf 12684992669) (lf 12684992669)) (node (lf 67626206978075) (lf 137448886583316) (lf 67626206978075) (lf 67626206978075)) (lf 8389615733)) (node (node (lf 270365) (lf 7527109337371195686940) (lf 270365) (lf 270365)) (node (lf 1026937276964839618) (lf 909815645347594260) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2900074) (lf 9002902910864219226148) (lf 2900074) (lf 2900074)) (lf 3424537)) (node (node (lf 61026049777679) (lf 9372080983420424912926) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 1157540566109143108) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856700463) (lf 137455463252086) (lf 62129856700463) (lf 62129856700463)) (lf 3293523))) (node (node (node (lf 783713206245908618) (lf 954870334929666092) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515577) (lf 9298239977124063477814) (lf 1515577) (lf 1515577)) (node (lf 134704470319253) (lf 107761669537806) (lf 134704470319253) (lf 134704470319253)) (lf 140204310421719)) (node (node (lf 1270064576834273307) (lf 6346391613663047041048) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325087) (lf 9372081028500401651824) (lf 12819325087) (lf 12819325087)) (node (lf 999919527894007962) (lf 107762474844186) (lf 999919527894007962) (lf 999919527894007962)) (lf 69826975227967)) (node (node (lf 98967590600869) (lf 9150539909450900865052) (lf 98967590600869) (lf 98967590600869)) (node (lf 99135754527527676485877828) (lf 1157552657918656538) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 7453367402570055188518) (lf 66528037642313) (lf 66528037642313)) (lf 3522847)) (node (node (lf 3288719405) (lf 9150666016837537234984) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967751) (lf 1157559258209747018) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788374702) (lf 9224317903835385970762) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3309923)))) (node (node (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 12483739828) (lf 9371864818334892130348) (lf 12483739828) (lf 12483739828)) (node (lf 5436465225) (lf 6124958620587021942796) (lf 5436465225) (lf 5436465225)) (lf 2023667)) (node (node (lf 29139004497941) (lf 1080980471888609364) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232283) (lf 9298077857433082495048) (lf 67624059232283) (lf 67624059232283)) (node (lf 14430134471) (lf 9076897040647423164430) (lf 14430134471) (lf 14430134471)) (lf 9445854497302812360920)) (node (node (lf 85837127663781805736280076) (lf 6862900449926877265948) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 945844441829752844) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 8781596019677272358938) (lf 14967070935) (lf 14967070935)) (lf 2105597)) (node (node (lf 101716168335525) (lf 8043591150937750011934) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829979623499) (lf 1125991177113255974) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 135253084520516) (lf 1925227) (lf 1925227)) (lf 3440961))) (node (node (node (lf 95117487743115) (lf 3416479) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148056213) (lf 8043618181331607306286) (lf 12148056213) (lf 12148056213)) (node (lf 16174948553) (lf 115458116829196) (lf 16174948553) (lf 16174948553)) (lf 139104933028053)) (node (node (lf 954862087519273109) (lf 6346391609265000529936) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094074909) (lf 9150666036628746534988) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 7305658332095684329492) (lf 14564384981) (lf 14564384981)) (lf 139105067032763)) (node (node (lf 10551960982613844549658) (lf 8855211860285916020764) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1459212463857270853) (lf 909815644944941070) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 729121) (lf 108862657576996) (lf 729121) (lf 729121)) (lf 3408145)) (node (node (lf 4094009381) (lf 8855355976573503766558) (lf 4094009381) (lf 4094009381)) (node (lf 8634058124478159274122) (lf 15972810785) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389533773) (lf 130855977467986) (lf 8389533773) (lf 8389533773)) (lf 3490121))) (node (node (node (lf 43433863553039) (lf 981891930814890000) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515703) (lf 8855355988668131672116) (lf 1515703) (lf 1515703)) (node (lf 64327403610195) (lf 8781343811501069385742) (lf 64327403610195) (lf 64327403610195)) (lf 69827109511255)) (node (node (lf 1253525) (lf 9372026932528314974224) (lf 1253525) (lf 1253525)) (node (lf 4228341815) (lf 9372026969911710318676) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694859) (lf 7231862351899992031258) (lf 67626072694859) (lf 67626072694859)) (lf 8389566557)) (node (node (lf 1319069) (lf 8043618171436002656284) (lf 1319069) (lf 1319069)) (node (lf 5839069255) (lf 1157559254585868308) (lf 5839069255) (lf 5839069255)) (node (lf 1990891) (lf 9224317882944665042980) (lf 1990891) (lf 1990891)) (lf 3162395)) (node (node (lf 131403519221927) (lf 8855247895680004816936) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713499443340) (lf 1157560357318737988) (lf 112713499443340) (lf 112713499443340)) (node (lf 13503521126143666798638) (lf 9224263857341322543172) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3318163))) (node (node (node (lf 1187857) (lf 927848737836482614) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 8043699252721969889338) (lf 3825639449) (lf 3825639449)) (node (lf 1098997070630109380) (lf 127552879132686) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1117028513516011702)) (node (node (lf 120407060603019) (lf 8043492068447412797464) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325175) (lf 2105377) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 127553684439066) (lf 6241869909) (lf 6241869909)) (lf 115457138711701987074490430)) (node (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 11006148641) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098120) (lf 7748524314949199642662) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3260709)) (node (node (lf 3288702993) (lf 9372080988917983051816) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717255) (lf 1157559258746617938) (lf 131405532717255) (lf 131405532717255)) (lf 1974385) (lf 3309929))))) (node (node (node (node (node (lf 581647) (lf 3285391) (lf 581647) (lf 581647)) (node (lf 11879702697) (lf 9371765739143089799212) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491847) (lf 1157560359734657128) (lf 131406606491847) (lf 131406606491847)) (lf 132506789224625)) (node (node (lf 10035389090458612408334) (lf 981891933633462330) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639157) (lf 8855392020763685584954) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 7305793436785970806798) (lf 1761367) (lf 1761367)) (lf 66528440393785)) (node (node (lf 120409073868939) (lf 9371864807339775852568) (lf 120409073868939) (lf 120409073868939)) (node (lf 516153) (lf 141303753916449) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 7305793443383040573466) (lf 6241820701) (lf 6241820701)) (lf 140204310388927)) (node (node (lf 100067236446375) (lf 9372080982320913285148) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107668906183) (lf 1157555957124677668) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899561) (lf 9002920926362240368678) (lf 136904835899561) (lf 136904835899561)) (lf 3457321))) (node (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 9298113870836938735660) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 6125012663782550487052) (lf 5436448785) (lf 5436448785)) (lf 68727597867093)) (node (node (lf 1243039678521868309) (lf 5756068777307456864272) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 138001394393243) (lf 9298140907827865796680) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076798002144061571270) (lf 7748326146669990330388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056315)) (node (node (lf 103914386137229) (lf 7895918118056491204636) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105529) (lf 1125988426924900364) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 9003056027753991962650) (lf 17114587351) (lf 17114587351)) (lf 3285391)) (node (node (lf 12416524455) (lf 7600896314765679738910) (lf 12416524455) (lf 12416524455)) (node (lf 120410416455883) (lf 13288874054) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960523) (lf 130855172161606) (lf 7449960523) (lf 7449960523)) (lf 3178821))) (node (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702591025301) (lf 8043708253324154880046) (lf 134702591025301) (lf 134702591025301)) (node (lf 1522266157846528083) (lf 137448349712396) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 139104664461525)) (node (node (lf 14429905049) (lf 8043492064049366286352) (lf 14429905049) (lf 14429905049)) (node (lf 12685107381) (lf 9372081008709192351820) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 108861583835156) (lf 16711885013) (lf 16711885013)) (lf 9372081034555501134042)) (node (node (lf 14966579355) (lf 7527055294175667142684) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 1157559254183215118) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 134151425392676) (lf 1826977) (lf 1826977)) (lf 3178773)) (node (node (lf 846773498580074636) (lf 8043744273325080887326) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6241755211) (lf 16509747233) (lf 6241755211) (lf 6241755211)) (node (lf 1639378441600843820) (lf 134155988795496) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3260747))) (node (node (node (lf 113809185431691) (lf 878304192388087836) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577454263) (lf 9298239976024551850036) (lf 16577454263) (lf 16577454263)) (node (lf 64327135043605) (lf 7231871352502177021966) (lf 64327135043605) (lf 64327135043605)) (lf 1684415537923153974)) (node (node (lf 1269787) (lf 7822122132363240767512) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 9372081014206750490710) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 9002749782979330211866) (lf 138003676356819) (lf 138003676356819)) (lf 140754468946108)) (node (node (lf 160531650773029) (lf 8043681221830785957916) (lf 160531650773029) (lf 160531650773029)) (node (lf 113263121064130) (lf 10335035418) (lf 113263121064130) (lf 113263121064130)) (node (lf 15638241477) (lf 115459861659686) (lf 15638241477) (lf 15638241477)) (lf 3391773)) (node (node (lf 131404458745999) (lf 8855355982071061905448) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 1126008769299300422) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735727) (lf 9224444001326417690692) (lf 140203907735727) (lf 140203907735727)) (lf 3490145)))) (node (node (node (node (lf 13490266257) (lf 3506545) (lf 13490266257) (lf 13490266257)) (node (lf 11879686289) (lf 7527172396562072010796) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 1157560360137310318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153054011328954544)) (node (node (lf 11879456911) (lf 927853686511222860) (lf 11879456911) (lf 11879456911)) (node (lf 12416622761) (lf 9150566947541339553850) (lf 12416622761) (lf 12416622761)) (node (lf 14564384979) (lf 9002902898769591320590) (lf 14564384979) (lf 14564384979)) (lf 113643749955258445950943288)) (node (node (lf 981886983818403978) (lf 9372026936926361485336) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96718788214909369626001440) (lf 9395511308) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 7453376403172240179226) (lf 8523604059) (lf 8523604059)) (lf 9445881518900173848766)) (node (node (lf 1384489) (lf 7527046288075924013086) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 17248337958) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 9224317884044176670758) (lf 132506789159081) (lf 132506789159081)) (lf 3359023))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593222676) (lf 9371927868729675431980) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448525) (lf 90169349013516) (lf 14027448525) (lf 14027448525)) (lf 1675407239156768852)) (node (node (lf 10182981059645553180693) (lf 8043465042451602014224) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 16845856923) (lf 8855365009061525962828) (lf 16845856923) (lf 16845856923)) (node (lf 5973401625) (lf 6125057704176870785044) (lf 5973401625) (lf 5973401625)) (lf 69827243499579)) (node (node (lf 846764701413228684) (lf 9297870667660967264284) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445588753034933305504) (lf 1157516373229092878) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 9076897047244492931098) (lf 17114587295) (lf 17114587295)) (lf 3482023)) (node (node (lf 128104984289445) (lf 8855274911780210950174) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410282221707) (lf 17248632906) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250187) (lf 115462277578826) (lf 16846250187) (lf 16846250187)) (lf 3342661))) (node (node (node (lf 918820095555379338) (lf 3506559) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702322458773) (lf 9150666020136072118318) (lf 134702322458773) (lf 134702322458773)) (node (lf 120410953392339) (lf 81373390077966) (lf 120410953392339) (lf 120410953392339)) (lf 9298276040563618513108)) (node (node (lf 14362787992) (lf 8043564121643404345360) (lf 14362787992) (lf 14362787992)) (node (lf 12685058221) (lf 9150666037728258162766) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 130851816718356) (lf 16711884953) (lf 16711884953)) (lf 9298289549712696230074)) (node (node (lf 8191210140627843104910) (lf 8043591149838238384156) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 954875284611965122) (lf 9932382228) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2105553) (lf 9224254832549881741348) (lf 2105553) (lf 2105553)) (lf 3326229)) (node (node (lf 103365704188044) (lf 9371927861033094037534) (lf 103365704188044) (lf 103365704188044)) (node (lf 5167947789) (lf 17249026170) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574827) (lf 137454926381166) (lf 69826572574827) (lf 69826572574827)) (lf 3162451))) (node (node (node (lf 113810124955787) (lf 927848736225869854) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292327) (lf 9371864823832450269238) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530389) (lf 8560036925811680657422) (lf 119311307530389) (lf 119311307530389)) (lf 140204444672215)) (node (node (lf 50031738740763) (lf 9150287705672744402968) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 9298276025712291807322) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 7453232287984164061210) (lf 120410684874907) (lf 120410684874907)) (lf 69827243728991)) (node (node (lf 125905692598437) (lf 9371864809538799108124) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166964805) (lf 1157533966220705818) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 135251071254566) (lf 15369543845) (lf 15369543845)) (lf 3408159)) (node (node (lf 1071961176731410574) (lf 9150512894450206359592) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300615) (lf 1044946175029739594) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407411798191) (lf 9224317901636362715206) (lf 131407411798191) (lf 131407411798191)) (lf 3195235)))) (node (node (node (node (lf 13423149200) (lf 3309941) (lf 13423149200) (lf 13423149200)) (node (lf 16174686353) (lf 8855355984270085161004) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 1157562559563251828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007283)) (node (node (lf 14027202705) (lf 1117005970372755534) (lf 14027202705) (lf 14027202705)) (node (lf 16711622825) (lf 9372026955618059157562) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068499) (lf 9002956941965119864846) (lf 135804653068499) (lf 135804653068499)) (lf 136905775554793)) (node (node (lf 33537051025429) (lf 6420178592157042720796) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564833) (lf 1157532865769537548) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 9076689881661633511450) (lf 8523604047) (lf 8523604047)) (lf 1056889)) (node (node (lf 10920940896786848227366) (lf 8043564129339985739806) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15638143177) (lf 1157555957258895398) (lf 15638143177) (lf 15638143177)) (node (lf 1080992018976014504) (lf 127556503011396) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3350935))) (node (node (node (lf 1207006483456327693) (lf 3309947) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12685058213) (lf 9298276000423524368428) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 107761535320076) (lf 14027432137) (lf 14027432137)) (lf 139104664576213)) (node (node (lf 117110136348821) (lf 6862891436130552741904) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124077) (lf 9298122895628379537484) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 9002749779680795328532) (lf 8120901705) (lf 8120901705)) (lf 13946306040904549089338)) (node (node (lf 52231030431771) (lf 6862963500321660567580) (lf 52231030431771) (lf 52231030431771)) (node (lf 1728707) (lf 882794047180668942) (lf 1728707) (lf 1728707)) (node (lf 761937) (lf 7231871364596804927524) (lf 761937) (lf 761937)) (lf 3244301)) (node (node (lf 15637815465) (lf 8043681222930297585694) (lf 15637815465) (lf 15637815465)) (node (lf 8634058124478226456770) (lf 15570108449) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8389484621) (lf 135253487173706) (lf 8389484621) (lf 8389484621)) (lf 3408201))) (node (node (node (lf 1171471) (lf 900827137522073616) (lf 1171471) (lf 1171471)) (node (lf 1396180759832100919) (lf 9372080992216517935150) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 1089990970819895490) (lf 9224038647673139658766) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 9298262528114529304756)) (node (node (lf 10330573028833030774804) (lf 8043708236831480463376) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091053) (lf 9372062995410194464846) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905947) (lf 9224281845351552991252) (lf 52232909905947) (lf 52232909905947)) (lf 68727732084797)) (node (node (lf 270361) (lf 7600896313666168111132) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 1157540562887917588) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 9224263839749136498724) (lf 1925349) (lf 1925349)) (lf 3473689)) (node (node (lf 11142328850567662002190) (lf 8855211866882985787432) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114362968260804) (lf 1157552660737228868) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438094895) (lf 7453376426261984362564) (lf 69826438094895) (lf 69826438094895)) (lf 3342675))) (node (node (node (lf 927828394321764490) (lf 927848737299611694) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655833) (lf 9372026953419035902006) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771141) (lf 108861181181966) (lf 134704738771141) (lf 134704738771141)) (lf 140204310192311)) (node (node (lf 87421711769739) (lf 6641539518842936737816) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325179) (lf 9372081032898448162936) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967331868826) (lf 108861986488346) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 115457138711704186634747966)) (node (node (lf 125355869667493) (lf 8043744272225569259548) (lf 125355869667493) (lf 125355869667493)) (node (lf 12101460473106039095364) (lf 1157555956453589018) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 66528037642281) (lf 7748515307749944885286) (lf 66528037642281) (lf 66528037642281)) (lf 3178789)) (node (node (lf 3288719401) (lf 9298239969427482083368) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 1157560357721391178) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080995317913600174) (lf 9224471026222716846154) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3342691)))) (node (node (node (node (lf 10403029131) (lf 3277175) (lf 10403029131) (lf 10403029131)) (node (lf 133053390700724) (lf 8855364991469339918380) (lf 133053390700724) (lf 133053390700724)) (node (lf 7583965263) (lf 78074720927756) (lf 7583965263) (lf 7583965263)) (lf 16846315731)) (node (node (lf 46731190542357) (lf 1117009268907638868) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450011) (lf 9371864833728054919240) (lf 67624193450011) (lf 67624193450011)) (node (lf 16577650899) (lf 9224470993237368012814) (lf 16577650899) (lf 16577650899)) (lf 9445854497302812360888)) (node (node (lf 85837127663781805736230924) (lf 7379409283991684235292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 1157540562351046668) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 9002956948562189631514) (lf 14967070927) (lf 14967070927)) (lf 2105593)) (node (node (lf 11342766245) (lf 6863008537417445982238) (lf 11342766245) (lf 11342766245)) (node (lf 12175328519692063703115) (lf 13153894433) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 909419) (lf 137452107808836) (lf 909419) (lf 909419)) (lf 3473729))) (node (node (node (lf 112709673787531) (lf 3473789) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443154597) (lf 9297996778346138517550) (lf 16443154597) (lf 16443154597)) (node (lf 14027399313) (lf 127552744914956) (lf 14027399313) (lf 14027399313)) (lf 139104933028021)) (node (node (lf 116560313385109) (lf 6862900443329807499280) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389107765) (lf 9298239989218691383372) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 7453232284685629177876) (lf 14564384969) (lf 14564384969)) (lf 140204578791643)) (node (node (lf 86441664369572614550798350) (lf 9297933718055750565916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178125984563269) (lf 945844441963970574) (lf 178125984563269) (lf 178125984563269)) (node (lf 106390194915959185433296928) (lf 111061680865316) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440913)) (node (node (lf 3020201997) (lf 9298077834343338311710) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 15973228654) (lf 1679437) (lf 1679437)) (node (lf 8389533741) (lf 134154512400466) (lf 8389533741) (lf 8389533741)) (lf 3539273))) (node (node (node (lf 3154370575) (lf 927848735823216664) (lf 3154370575) (lf 3154370575)) (node (lf 16577405111) (lf 9371864822732938641460) (lf 16577405111) (lf 16577405111)) (node (lf 64327672045651) (lf 9224065669270903930894) (lf 64327672045651) (lf 64327672045651)) (lf 69827109511223)) (node (node (lf 1515673) (lf 9372080975723843518480) (lf 1515673) (lf 1515673)) (node (lf 4228341807) (lf 9372081013107238862932) (lf 4228341807) (lf 4228341807)) (node (lf 50033349713947) (lf 7305649328194964455450) (lf 50033349713947) (lf 50033349713947)) (lf 8389566525)) (node (node (lf 1319065) (lf 8855274910680699322396) (lf 1319065) (lf 1319065)) (node (lf 5839118407) (lf 1157560354097512468) (lf 5839118407) (lf 5839118407)) (node (lf 1925315) (lf 9224443983734231646244) (lf 1925315) (lf 1925315)) (lf 3244315)) (node (node (lf 131403519221903) (lf 8043618178033072422952) (lf 131403519221903) (lf 131403519221903)) (node (lf 114362968211596) (lf 1157562556342026308) (lf 114362968211596) (lf 114362968211596)) (node (lf 13503584176538449985582) (lf 8560199085085080240196) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3375457))) (node (node (node (lf 26939175854093) (lf 981891933365026870) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639541) (lf 8855355991966666555450) (lf 8120639541) (lf 8120639541)) (node (lf 972894631594852500) (lf 130851414065166) (lf 972894631594852500) (lf 972894631594852500)) (lf 1144050111280234678)) (node (node (lf 120409073885339) (lf 9150296712871999160344) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 141300398063649) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 130852219371546) (lf 6241869901) (lf 6241869901)) (lf 140204578889967)) (node (node (lf 30239724216359) (lf 9298140883638609985564) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 17248321572) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361844068098088) (lf 8781541983078813581350) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309861)) (node (node (lf 3288670225) (lf 7527055302971760164908) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 1157560358258262098) (lf 113813078204559) (lf 113813078204559)) (lf 7584211049) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p28353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194c30a847e91ab1c6c38e8ac70e422b0478a871b0022241c00788d50e3e2b1438e8ac70c521c6c7878891065a0c84748809b013a25bc78ec12d1e37007c0014e918e3e1c6c56284bb04fe1c7456382bf02b2058c06d822f1d221d4a78cc4bb01b53c5e38d872115821c747898ac69e2b297c0b68f138b7e2872788c8290d293c3e190832b0e361c84560871d158e16fc0e68a1c9e1b1e9c1a14f0b8fda1552784c4ad0d29380e2aa8e0307413c1e19f8ee102cd3c163b3883d0ea53c0e397880a9e0300f40014eff86560c840018efd02da005c01e81cc9dfb0cac19081c89df71c8438f85950022164a77cc7210e3e30145c48ed3836a166a53bc69506f620a432cc80d0f75194e32c85590ca529be04d8484940f1ccc3c548818e361c8453b871d14f216f453785bf140e22040228ed29def0cac19081cc9deb00840014ef3825e3bc601380029ddf022439f872d0eaa0362022c04500053bb6101842d01113bae2718bec9dd3055c06d483b907a20ea773c4691d26208a771cee3068539862aa8e610fd93b9619e8ee38f5e1ca40b54ee18efe3b7e3ee87ac9dbb164c602475b8e661d6a5afcb5f0d062d6276dc7670e561d4c06d4ed9867e1e9e2aa87a71daf20bc3f64ed581ba032a769c71b0e4229dc38e8a7906560c842df81cd140d3b4631082af04493b3e2ac82249c6715b430b8e329d9b008c0884ecb855e0422764c143021538b61e28e2c9d8f127475d4ec58046000a761c22902d53b0607e812e9d7f0bd4080814e926f24dc15d82b7127d24de49b82c312c53af638b84ad0a1614fa75dc33306d53a862a2871b1d413ae618c8545029d03ee07d80029d6f007c0284eb58a7e1be442287de9d5b05747564eb382ba0b2c178832e9d6315a40bc4eaf840a0732756c51f0aa52c5e26284808c1f1c8421e860e962b2c5458b832e9d571c843074ea98f360c3a753c5ff0bb93a9619883529abb35741874ea38666000a750c411082e16b42fa4e9f8b62158a74ec56100053a6e00f804c9d331ccc3f54e978e5a209274ac53f0ece20f43f04e93907a1f623f3c7310fce14fa6aec799108b211c4224d5b9aba137c6ad4e91907a1e423afc81d0ebd3a3e2b383529d1b0aac1318e8b8c420892744c5910d493a1e480862911fd3a1610682cf02da071a741c6190ac53a06167820d065d39fe2b783d6971f2e345c7832e9cfb090c0ce81789cdf0cc47374e7b847a02e241bc7250fa11d8e3b187dd106d39e637f867e9cef16ac2b1436586660d9237ec7130df939d638a8509061e047c3cd8e73907a1d9a738c7190c060c3c405880d0f3d39be23984569cdb20744194e6b8ada158a3ffc82f0ffd1fbe3f785549cd31c8438e871b15b2174c5684e6783aa2cd23d9c7dd0f6539961f08e308e47002439185ab0e3605f4390832b063217cc2fa81e908162ea2729c54f0a8a13b4208849d01a51f161f387c49c330db41b8835117b929ce309864e93b71c8438f85790af629ca4ecc5ab0fe71c8438d85f28f8b168c7184725903a1f12391c71d0e361c9439186210d8d1c8e4ec89db1c321c8c5e047d388c2393a3c0c1690e531ca43c04723976a1c8c268859f0e4f15543f987270fa6112c700cbc508c22e8a391c55909a215942b6859f16fe380438f871d0aaa1fb43f987230e4e1ddc3e981690896089c22d86529c3315144ec84f5066a1c944ee49db8a8a276427a83350e4a276c4eec6210ac5276e39289d9176a134438e871b0ab21b242b38bbb063205f419581eb0ace0c9c2b781b90ad61564390871f0e362f045e28e010b3e17fc4ed86831ca62f2470c89dc9cc70cd41e983549cc31c8c3bb816a9cbf118472ec44b1cb70d0c72cce210f9d1d1e41787469caf045407a4e55890e11323eac7dd0fa9394e3158e4e9c9b39342aa4e518c5a393e2aa844b1c9b1fcc725c8070fa539261bf85929c8f06440b449d98e4a187c27689d89c8b303c1f28be49c870f942ff8aae9c830f2471c4e3f822a02b271ec7f30aa938ee41787769c73168c4fd4e039c061f1271bc01d00f138d61df89fa9c671c7c38e823f0ca138c670b83a49c5715541f287f50f920e924ecc33709a2158c5e0859f13b2159c7154e2d8746388c19f47c98fba1f224ecc9d91c0213442b78e2c8fe31fc4717c59f0aa938b62cf8e2b975e38a65d183c313f7385c1d149d9866e1c8438f871d0a9e27642b6856f07ae2ebc5dd8bc5174617fc1e18abf157a279c314817114b92766193832b02fa06e419081c9063207ac3908b7f177617fc4eb89d9037e07545898e0f166927d639187a70681276e390871f0e3627ec4fa85d313b5386610c867a9c2f382c3e247258e3a1c6c2ae85af1c2e1b2c5d7854509ea16742af85571c321fc439287c509a22f041d183a5077e0f0c1f083e517462ea41aa844f06d5389e1e18e2587460d0c711c7c11c4320bc3d34e1f8e3e1c6c24d86789c3b007404580789c370d141eb4e178b5e1b145d78e1716d538662ce85549c2f16745e085550fe21c943e28e1716260f241d183a11c1a0f947038ba89c2f00147088b349c2b06fc1e48e13822a00e2708c55f1c1f007400147b190621ec2706c4df1769382e3928e098fe21552703c55f0aba127422c4e058b82170c5754e03903a1fc2700cbbb03222dfa6ffc429040215e43014dfd8a9e152c6fdc3630731) (q (ReplayFast.packedGroup 6 0x28d206bc7210e36003400888dd03fe27e203fc76f0ea61c6c390815504aa1c7c579854f065a0cac06b890f00fe14c42568ae5018a031c4e9888105ce050402b809911ba1c6c390871f15e601fc25b8aab095a2b943a980d7121e09fc3cd871d15ea0b140aa8711018a031c4e9888105ce0c3c0ff801113f101fe38d87210e3e2bcc3a980d7121e09fc38e8af50c52089c411873d02aa095445187110d2a0ddc0518add000601fc09d88dd0e622c8c33080888e630954390871b084e10ac7878aab068a3cea330c2550e421c6c1958321063207fc0fe81f913f228d452980111556071c2158f270106015c0f4413b801600344f2407f865a1c6c390871f15e61d4c06b890f06ee09fc38e8af50c521c4441186910f361dbc162815504aa153c195811501022b9406280c713a622041738139061e015c03f873081031f843b7871d0e361c8457a850902aa095438f8af30e22153c196832b0cc2220406189d30a2a14fc09d805701021cc604c88dc86ef1c6c38f872115e609fc38e8af50c521c4441186910d2a1d4c06b890f044e1cc406e8b5d0e3a1c7c329854b0cb61f843db871b0e422bd4284815511462bcc388854500061dac19c856b08e22d5c41e83451556279400588dd085614fc1bb848906ae129c572483d8e361c84451889106a200bc00688dc8ed709544838f3b0ada3c4a398c25501ba2c3206bc27f02aa12ec04e80d684ab1c7438d872115ea1c7c579802b0e62243c0ab84bb050a09545348b650e361c84451883d00051cb60ab8509013a047a12ac71b0e420c84396832d11461dac5958003003e04b44c280210c4a2d344e9802b04aa09a44404b2b8e5a1c6c39088a31656000c38d8721065a0c8400e801f004204b45a3898496571cb438d872111460cb419080031c1e007c010812d165626125afcb5f16b93c7e38f871b04d6187433d472d8e361c7c3908af30e62243c14284bb02ae00ac38e8af51146026c78f800301b61d4c3aa872b0e5a1d9c39f811f130a010401d8043146a237444881fd084e022279ec7570f0f20343c34f0582ae3c1278fc71d0e361c8457a85090a0a261405b8adc9db71c7c38e847116f31854327479d861e03643ce8b6f904e1d525b2c9850a12027476d811e969b1c6c39088391146000a597c79d061d20e6196801d1e3d1dae390871b1146000c390871b065a0cac18c801d003e1dac0f48eb914a6274c02c88dd007e00f43edca9f11211dae38e871b0e422bd42a283210632007400f8021165e1c8c15884f9169a2a5c3568aec8ed31c8438d854f1d4217e23b2c15701b6022439ac755104e1cfa398c02b0e421c6c38e8af511461c7c579854f065a000c398801d003e008441e809b1d7226144e981550a12047c3b4872d0fb61cd412a8b4711022b0406383d715ca0ce423d84ad08d62b7239ac71d0e361c8457a871f15e6189c3148add016a29a2398c02b0e421c6c4518545065a0cac19383210632000c00e801f004220f475c898513a62cac12a8881018e2b9428a873101d62bb427c872304d22e3a398c71d0e361c8457a82c50a1205543888321063204743b2876b0e6a1cc43b68841027a1b8417086a705622a5a12ac71d0e361c8457a82c50a120554388854505ce095408e87650ed61cd4398876d108204f437085110d4e13e4576425585ce1c6c38f872115e609e438e8af5058a1424388854501d62bb427c86a70e461b8412a88390f27211c3c94b478e3a1c6c3908af5058a14241968eb913a61c7c57987110a8a2de45a380eb02662bb427c86a70e461b845cc883904d21cd4440879304f20952595c71b0e420cb475c89d30e3a2bd4451871f15e6152c2a286250c4e18a456e8a690902188c59580d308b209a410c84f9152e1c8c0748b6496571c6c390832d1d72274c2a78545089e1274576841101d62b4c5958b7107ce2dba41ec71d0e361c8457a8043008220f44484e959d2a047279dc7210e36153c196832b06420f641d78025004e0eac5768099025e3ae456988dd130a274c02d80eb16553ce63f487589e6f2e8c5d4837117753cd601280029e671c8438d81e50be93cc65f18bf107ca300a08fc2c5023d3b7613f869493cb1c8438d89e50aea3b724f2c7210e3627945554f2f9e5a1f7a779c32d06423bcc05d472f8e5e1d02796c8470ed9040e08180029e5703744884f29893a1152782c0db1e0a047a40dc83110353c9e0cf8e909e4b153c196832b06ce005401d806701313c5e38f871b1e2d3c8e30b82411e4309a41104ac1912238cc5604f1f803e3ae278bc4a50cf13c5606e80ce9e272244560cefd153d0d761ae8340953f1c8438e871b153e2b0457a4ee18e3e1c7430b82410ca13b762bd89f89d2315b40bc4ac597ba0f0c5fb49e58aee2792560c5c114752a7e390871b0b7a20f62e18a34845b18a415f822d0d2a1e4441e882294bf0e4c1a849eb9dc205a24b7c7210e3e06ac2ca48d58e661d12448c8911dfa3c5a448c71b0e3a2b1c3908ac11e261c7c38d8ac50e422b0444889eb0aee2eec38f88d502e61c84448859491ab1c7c38d8ac50e422b0444889eb0aee1c745638a5f02f218a42b68569180922460b1871b11221c7c562871d158e1c84560871111aa2a7c25b85750b7e28740b6816f14be0d4431482bf04fe1a54411872b0f2208bc04d8edd120f1c7c38e854b0ca2) (ReplayFast.packedGroup 6 0x1c7448888a5065a152c1908f1b025a261c04f8adf08fe1274001883901991db630886788d1b1c7c09c846b09131c842c941398642109c1968139026204b400f876a8273122438d871d130e055438f8af700fe153c2a5868d050a12ec3b685750aee2ab44fe8399001e04e446f802b040610b4777476d8e3a1c6c38f8af70d1a12ec14287d9130d1a3e1e783df158d1a36244871d0e36261c0aa84270c4a1c7c57b807f0e22153c2a589110d1e0e6400680110272237c4fe802b040610b42bb828301121a343a1849d0fd22b9c4158f088d1f1c6c38e871f15ee1e3403f468d8e3a1c6c2a5847f0f362b7a244c71b0e3a261c0aa84270c4a1c7c57b807f0e220ce4398868f155a10a42ba84b716b22fec3c8837b060e0c3413c8283050a1ed43de87b914f227f448888470fd2209c005876d10561cfc46f80c701861a340448ae713aa0454244813c8d1f1c6c38e89870e3a1c6c38f8af70d1e1ede141828513fa0044488468f87021cc421386250e3a1c6c38f8af700fe1c443478911097620f42bb89fd001e237c101842d11021a444518ac7068a2b7c04f8b570f6e2d4a451c155005e3bba440c07f085a080c38e871b0e3e2bdc25d8155104a20ac41387e90e7e1d6404480db005e027c563834515bd20f638e871b0e3e2bdc347891109761f660aa86250e221a5441587e90eb20362347c3810e62055423586250e3a1c6c38f8af700fe1c44006801111be27f4101842d0aee2fec5f187b7180e1a3c30888250c9e209c1a2873f158e00bc04447b78e3a1c6c2a585450cb6122c2538ae68f2310a42ba84b714ed11ae38e871b0ada11ac77e8a3a88d71c6c38e846b084e229419683211e3a11ac2b68565037615ac2a7873307ae0084026871d0e36261c3c8864d14d6109c38f8af700fe1edc5568575170a2d640b2809d13fa002c48847b78ada159438e871b0e3e2bdc03f800f0f2227f4326857714d605945c247338e3a1c6c03f85c1158d11ae2b5846b0e661f6a3c8c71d0e3e15942b5871b15ee01fc2a7854b0f2215643db871d0e36229479447b78aca15ac213871d0e361c7c57b807f0a9e152c23f8adf0f3615d42bb8aad13fa0e64008800f1222237c101807f085a1c7438d871f15ee0a142598427114a0cb4190813900561d9404f8f1d130d1e6e5ac8bd708c62fea213c71d0e3622942a78ac11dc2155c2ac856b084e3bd41eb479187321e36556857517751dd6308876f8aca158a3b5c71d0e362294001476780b6275209cc1391d451d4e24e80cc8e7b01fc38e871b0b7e00b44c344ad866612b2399c54f07bd1cc62b58eda8e570e0400c44278a9e109c2b146618ad6158a172c2e513022594077893085cb0b944da80eb152512b61c0835088d70cac190856d03a1109e2b583de87630ccc2b143af96422dd408a8b58875707343ed4377868a0f7a09cc32b0642073409c413b8e661dd209cc13b004a04e209dc13b06560c6477b81390fb60ebc1d583b10fe607bc190832d025e01fc38e871b06ee261c2df894086ef0cb475c854f0656026403f871d0e360ddc2df88df14ae2b64016805d16150dde03f871b144628144c98a2f0baa03ac5bb41398a9e04e21a9c381002d0b9607680e9139d0956199838106a508be1c0801480ff0c8412a832d0e361c8403f8985025e228c06bc13b000501fe12a8b130e361c8412a8321065601fc0e88a35037e2dfa03fc0d700fe1cac3ec871d0e361c8457a850904aa1c7c579854f06560c8411783df06720d142b78add0c4e12cc235809f121e00440e68176845f224412a832b0642073454f422b87862c520e0c56f06a504ee2a7832b0642009c0e6813987b61f6a06bc16300fe1cac3c8871d0e361c8457a82c50e3e2bcc06b813b027229a4314827f045504ee12a87210e36228c38f8af30a9e0cb419589e50b362c8408a801716ea3b1404c413982c601fc395878d0e361c8412a88a302da28d409d8a9f1e1e04e4001413b8e3a1c6c3908af5058a09542a7832d0656026446e802d03fa070209cc2550a9e00941ed40d78a9e0cac19682550e361c8438e8af50a12055403f872b0ece047c38f8af3058a1e440b1813914d2035c46e809911463bfc38d872104aa228c2a78a9f1e1e3cd41ed40d78e421c6c03e802d01ae28d209cc62904fe08ba06bc16d002d01fe38d872102aa1c7c579875300fe243c040c4bb050a036203fc82304aa1c6c38f872115e61c4406b8ae5095a01fc46e813b01ba002c00689f90b360a0c5908b590d260454040407f8e361c7c3908af301ae2b9403f8a6906ee0b94141813913f10b9638d872100fe29a406b8ae50f36055438e871b0e422bd4162871106ee0c3c3f0813900fa1c6c39088a3002e000c38d871f0e422bcc256871d15ea14240aa82550e22153c2a282e513a61454175853f14a6109c2108f0f15a63cec03883ab07021042172c7210e36151419680c311020b741728a9714a601b475f4139865a1c6c38f872115e612b43f0873d0e3a2bd4284815511461c440088aab085614fc75e80870a2a2bb402b89d302063ae206bc71b0e421e6c38e8af5058a055438f8af30e22031406389d3110209e4173830f01ba1c6c390807f14d21dbc0aa82550e3e2bcc2a7832d0656035c1bb88dd0016026409d859b00ae2d64590811502710dde12a87210e3607fc0fe89f91d0a))) (q (q (ReplayFast.packedGroup 6 0x374315c139180a2e1438e871b064e0c8444040d780fe1c7438d8aad08521c7c57b84b701020d5c2ba83790f7a1fa4415807d02721c8438883270642164c2b380d704a2209476e8a6a81af1c7c39080810b26159c38e871b114a0da409c854b093a11f406e80bb1e4a000a03ec07d0136058c38e871b0e3e2bdc03f80d7107a18ac007800d13fa24442bb82830d1e055c25d8f3d01b518ae06b80810702107c41e807d01361c7438d871f15ee01fc46f862b0aee27f429cc01112220a1425d876500561c7438d88a50a9e14e41ef8987005e2b1a315c71b0e3a237c0ac80d701020e0420f883d00fa026c0b1871f15ee01fc388862b0b9a180c4058811101a1e943ab878b0d1e27f40088911050a3c62347c283033118ae04080d7071201f41d7819f01ba004a1d7cc0316821c7438d832b063218ac5ca40d781020d5c38e871b0e3e2bdc03f871106560c6455684290aea12dc1bc87bd0fd2203c06b8b41075e237c00b8203033e180c5ca85cd0c5707543cd43af81ae1c7438d8aad114a0cb42a7832b01321a3c1d7862a8d1f020438e871b114a1a3c1b4462b80fe1c7438d871f15ee15d409c854b17ae11f43158ade8d1f1274040462b8e3a1c6c452833b084a2b1a06bc7210e3e3b4a03ec163010204e438e871b0e3e2bdc452807f0e420cb42a7832b00fa237c04c80d7155a15d477c83af1da61a3a1d7c56f084a0d4206bc1390e3a1c6c38f8af700fe0e041c4800f0d1e27f42bb8c0480fb020409c871d0e361c7c57b807f065a152c190862b0262261c03e8381071212143478adf180a2d7459180a30aee00b453589fd02da28ea03ec71d0e360c84196862b0262261c03f807d0e3e2bdc4528aad002e15d40da80d7075d18ae03f842d0406056404083570e3a1c6c38f8af7005602243a287a50f7e18ac5568575096e0de2315c08102721c7438d871f15ee01fc2a583810712121456f862b0d1e30142bb89fd00221e32347c71d0e361c7c57b81390a96121456f862b08ca1e445ea8bd70d0614dc5ee462b96ba2d445af846116ae14de30d8e1e81031c7438d871f15ee01fc04085750aee2ab44fe883d0022003c48888df02ae0a1425d842d1dde1c6c38e807f0e3e2bdc0408575155a15dc4fe800f11be0044488854f0a9615cc1cc832d064200ac29b862b013604c44c3802d013a28ec0b68a6a8c5700ac38e871b0e3e2bdc09c88a50a72261c39e802f14762b1c0b6834514d602fc56f862b16b914e6196832101ae04ba29bc02b00fe1c6c38e871f15ee02042ba8aad0aee27f400788df085a004448884bb050a055c2a7854b0ae60e6441e88a5065a15141958327064206e40f880db0eaa209c39f8087082e14dc00180bb1de604bc20880f70ece2b6229bc02b0e3a1c6c1958321068a14e220bc1390e3a1c6c38f8af71e3e2d7a0f8c1390e3a1c6c19683270642026c0988251130e027453540818e3a1c6c38f8af70fb21edc3ec883d01020e4c20f871b0e3a14dc46f815903e21fa43a180870112105c40887a50f16202c40688290eb21c7c57b87110e6627f400881b5122212ec06d86950136209220bc02b00fe1c7438d87110a9e180c20b868f17a11cce015871d0e36153c19583210332058c1ef853983a22b1c0188a3a83e31c6c38e853711be1f640408393083e20f438f8af700fe1c443c4880f0c0617340f8817d035627f414181968a6f1c7438d88a5065a153c19580990a6e1ccc7808a3a8a6f1c7438d88a5084b00fc001441f82721c7438d871f15ee01fc196854f0a960cac29c8537085a109446f8ac70132003c0068049008e00ac4fe89111476261c14182c11e0a027c3da40818fb220f403f871d0e361c44196854f0a9615141958b4107322f8c20b80810c0610b420f842511be2b64563809907a61042040c7d90272301441e871d0e361c7c57b83270642202c408880d0f4a1e2c0408911002227f4141819902c60374440cb5904a208a453540818eae2c0c38e871b0e3e020457b483d80fe1c7438d8201040627f400788de8fb304e438e871b0e3e2bdc03f8711155a10a425b87d91222037441e8c0516822f8c5ac879106f61ef43f4880f082e180c6ff820313fa002c46f44178e3a1c6c2a785450b9a0fac20b8ad88f2304e438e871b0a960ce42338790907b1c6c38e87d91222037438f8af7155a12dc03f842902721c8438883270642166c0d581b50016094446f8a6b040609fc0f885cd0c06164c4058567101a209478841f18a9e1514195831903e11f6638e871b114a035400a87d90005209609c871d0e361c7c57b854b064e0c84128848514d618ac56f47d98a9e0cac19680990e3a1c6c01f803d153e2b1a3dac09b0f23121456f41f1882e07c43c8479b83e2295a3c8c71d0e362b6403f8a570baa1c7438d8ad90e42295c2fc805d16851a36407846b8fd21d0a213c203085a021209cc1390ae611ac21386250e3a1c6c38f8af70e421c4419683210d1a1ed409889870fb2244414284bb0d2a2094413873f0f36055403f871d0e360cac19088df0026080c21681b50f211f6609c846b1df51ed609c846b0e3a1c6c3da8efb12211ed601581390ae6189438e871b0e3e2bdc03f871102ae0a1425d8695104a209c39f87b51dda237a3dac71f02721a3423587210f37003c2ca44898e3e12223c8c089005a074451d478d8e36) (ReplayFast.packedGroup 6 0x2b7e1d2883710012b763ea877e95b307940c44ad786ce0db419f4ad388160d9a563c36d15830f841b34abb88c620ba556c26903192aae1348ed0954b007c551c3310005198619886130cc12a7e34187ef103619a254bc2c903992a4e06e80ba95031f9c4274a7f86da0d9a53cc6d30bfa171253bc56f06a929ae1f08eba94d30f0c1a14a5f87c20e8252bc621055e088a529c7d50891292e726880094930d841d0894186da0efc1a84831906e0e8a417ce5b0891209e3098e6a903b0ccc78d481587920e82409c4df07491e563ca853e900f089c0b5480189be11320e3c2cf038d02061988080845b1c5411647e982aa39d23eec0271281036e25a80da823f055408f47a5851e3a023cbc71f1d111a5638b86948d271c5c349411d82aa047237cc7130df11bee38986fa8def1c4c37b408382b2020a348c7170d2102260ac8088810b056404240d982ae0362370c7150dc11e563d287948ee71fa43b9474f8f2e1d3a39dc7970e751d363ee874c8e731f7439c47b9904e1ee23fdc80710291d8640387608e97201c3a547f9903a200239bc81d0e6d1fd641887fa8fd720bc40947e5905e1fe22aac7f50aa914fe3f5853e8fc71f9429f47e18fc614fa3efc7e10a7d1e863ef853e861f1e84187479f8f3e0c3a51dc3311c1d04f60a9813c827f054c09f408782b2021a0a0c15302811cce38d87328853058421443af866e0eba213c159084d28d60ae8ec094270cc47474a0d8baa39a2096c15d02590d4619883508133058404c412b82ba04aa094c15d025104be0ae812e87730cd41dc460d8e421832305c7210c1518263908608869f0cc41a7435586620d5222ac33708a9280e38c8dfe869b0cc41a6436986660da21b3c33306cd115e19b845688b30cdc22c43b7866a0eda1dec33507790eee19a83ba8dd31c7437446a58e3e1a92387c71b0e1d1a8e38f86a28d431c7c350469f8e3e1a7a34ec71f0d39053e0ad814e8e1b1c6c386470b8e361c2a384c71b0e111b9e38e86e68dcb1c7437246e38e3a1b8a1d5c331075528061b6857c8f0b209c3c247a3861e14fc74c87a28f331e6418749fd861e1e943d149f9828601da4f9c01d011601421b5c33308160daa4f7c08b00e9279624584dd074a106641b844c882707546b141f38832150c20941ed83da0c540f94847878638e22efc5a50bbd1e3e423878e93c7121c40149d58eee059a4e9c5a71c61264e38f871b1325273e36a8c049387050c76649b586560c9c0b881b88693153c2a583490731264e30e898784da19ea4c2c6830cd11fde39087f7130a15ec2bb8aa0930b1c8438f8acf0af22a8a4b2c6510909250627783bc92231c7438d84ed0d8d207e403881e906b201c41a47f78e421c7c3fb490f9792241e5da848b1751237e36a807c91bb169c71547778aaa3b5c3bb48d991b23bac5b948d989c213745b848d398361a0c60b48cf8e421c7403f8aeb0d562a32402c81d100923362d286ed11011ade37686b6918316f444848a586da063c2cd48a38b52138c1d248818d6e20ce7058832907b138440148398e421c7c5528ae90af627ca412cad71496174c56747bd8e421c7c38e87bc901b0cac19383210632202e0048b8e9013050c06948039c9a11323fbc9ed13de15d44f145df8dda177a3f6c83110051f6e60a8bff0e622f723ecc7f70aa91efe390871f0e3a170c2e087bd95e227dc2bd8aa88f771abc356807c8f6f0f0c5b647b59406174450047ad8d5228323cdca7f0b7e2a023c8c371067d175e50586ab145917562eb85d500fd1e3646688d300c223023c5c19f172d1dae3b388c700c2233a3b3c05b00ba265a3acc71d0e361b2408386c68eab138c2d489fa8e8b2aec55c85bf14291d0e44887210e3a2abc2e88a130b7e2ac23a0c8390e421c7452489c315a2016446c803f007a2abc2e18a1e81b7055404f828101b518de31b86470ac51cf62d385dd07421f2440447338a421c3a315c527094d176e2ed85770ccd180e132822505ea032a29cc4370aa5122638c8602885310fc04c441f8e3a0a4c31f86a0826305740984417841e07320e3c32f0462071a1d7c61d08b10eae2b38a5e86f3150c1ed432d897e1494218855283e314fc79781408203040400141398c2a0cdc23a845681af023c0d6801680fb035c03e801d0ed5035e2a780d702720f6403e80250ed504e619583210755035e06b839301ae159c24440d78ed601f402b871d0e361c7c57b807f065a0c8400e8023025e261c0aa8bbb0aea15dc55689fd001e20f400888df122210b414284bb010e1d04406875701b6027c04e81f115be29ac1a2816d0fb502061ed834e80fb020406b838901ae01f404081390e3a1c6c38f8af700fe152c195832706420de4128862b14d615dc4fe81b90702004420b84851222028456f437981ae1c7438d871f15ee01fc1bc857713fa02041c0871b0e3a003c46f809b107a107c38f853915ed0de604d80d70e3a1c6c795871d0e361c7c57b84bb01020e0420f871d0e361c7c57b828500fa2e14581836d010201fc38880db107a0e043ac8bd70fd21e2440786030b9a0ebc717817d0fea1fb40cb87dd105e1eb43bb833f0b82059a06bc07d01020d5c38e871b0e3e2bdc03f8aad085215d425b83790f7620343ab80d7160618ac04d873312220a1406d47338e361c7403e807f0e3e2bdc556857501ae)) (q (ReplayFast.packedGroup 6 0x1684515807f0d4e1c8438f871d0e22151457884b70ed213cc57587bb0a1e23647858a9501ce1ffc2e285c7084613fc160898301f204ec4e842c182aa0b040198e948277054c177813d027614fa3b4c71d0e3e1c845158af111420db43de85a10ae628e43b485630c2a3c2c3ff85c5077e0d44562868311b72fd41e18bda8ed3157438e8721145622842b1857306da1ef451c86a70a9e0cac19083190b62236c54a82b11fae3d840e683db14661da455f48db8e3a1c8451588a10ac61a9c2d8857306da1ef451c85a10a8a1eec7858aeb0ffe13e42e285c71df60db43de87699ec23d7c38e871f0e422bc403f854f06560c643b4809903d2236c0c2803114ea197c5924a398e3a1c8445085a10d4e0db438f871b0a9e152c2a285370c3619e42b18a39152a1eec7858aeb0ffe3f442e28ea515b60cec5118bd107921f147c78e11167128e638f871b0c3619ec195832706420c641588f1f043206e40bd8f61039928ae57785750b7e1b542de8a390d522f14353871f0a9e151419583211c6607245158a1907ae1cc42794a398e3e1c6c1958321147207247198bc4961b2c341b346658dda1992577cbaf0aea1a9c1b6871f0e3a153c2a28fdd0b822b0c1eb8ea51fbe13cc57784dd17693f7e22d854f0e3a1c7c56183d70b521cc478587eb0c5e2f127eec5a91fba3bae77585ca9fbb0efc1e1835117453f6e3f58f0a9fb305b40e44fd786da3bea5cccb990e46305a3b8c72f0ee13f5611481689fa7392c2254fd18a8a113c2794fcf8f4e0cf27e6c2690315394e799814f04d2394a7e5c6c90d8e0abc27a4fc98d062fd27e3c5a91c053f160048ba89f333e645e04fc38e421c6c195831903d607a420285f29223187c4884fc1893a11627dfc33500053ef6390871b07fa17ca529ca530b9d3eee2308b5c9f73152c227847c9727063c0c8818917253ede23084469f6b0f1455d4fb3878a380a116c27f04593ec641d87de9f5f164c5dd4fad8f4e0d027d5c7c914bd293e7958582904b293c390871f0e3620927d4c4dd08993e9e26e88029f4b174452846678cce3e8e40f8e3c9f432fec2308c049f3f129475d4f9d894a0da27cdc00f06cd2ffe5ff86ed1801399e195832706420c647338b8e9f332f3c3768bc89f2f169c7014f9598161bb460345cf8b9e15525cbcaad172d3e4e79c80d89f231fbc3fa858297d3032403d4be186560c9c190831910162ea23dac7210e361ed2083c107000529563548e30949f1754390871f0e36293c2e88a5494472fc45f0837117a528165f48bdf06e2302a3daca230f6a28127c7c32b064e0c8418c8b2116320dc458a4a238baa1c8438d8a1f0ba6288a3c5c0090f153e361b88ed89f17022c00b4f898be21c3a7c3c28d0d453e161048f1b01310c360ac87e30fc21cbc5b78087061a3ba27c1c099042600627c0c12b025e0b4405f4f7f859604ba7bec621047a088a7bdc2d5039926fe105860c92db26fc074896c9ef307b40f7820703153dde17f814e9eeb17fc77585c896732cdc59c85529ee7187c27884569ee31a0c2bf4f6f87ca0e827b6c52b081d3dae1b683688f971cec3e54f698dc220ec7544f678bfe15f432e85d89ecb116c26884569ec713c476e4f61866e3c6a7afc3371d893d761678205065d3d6e78986c8963f2c7c58e832e9eb31a0c2c14f578c26192c3674f55836a15a40bb46318d0618c2661c461198530ce1e483c318652d1e3108237168d3d4e108860c93df050c4f74f51855e270a7a7c0dd017d3d361f383a09e9710cc1b341a1834206226aecd5d0df53d2639283a29e8f08fc1104f45818a01ea535c4df1c12155439287d514d53d0e2438eba9e83090c0bc4245848a3a4279fc46714d13cf635d86569e7715a40da83890b2d3cbe2248f2b86da121c1b44f2995820e92793c49d1d8e0da421883691dba0e1c7794f258c3e115c22a848d1de53c7636786c905fa1cca78cc6d10d8e0b343744f1385a61ba2788c28d0d410e0e1fa838306cd354e0038d5294bf12b41c083bf14bd3c3e1c0836707c20e841df834e9e130f0c782ce090aaa1c9476f83a309a2115c22d83429dff0e0477dc49d06d13be61e18ad69def02747744dd980123762779c4e70aa538de0468e369ddf1b3c37483110e1d3bb62e38eeb8ffe3c2a770c47108a93b7630f845895af155476f8e0b07c22b5a76dc5ab0edd06a60d4826103153b5e09281089da70f947014ecd88661832760c83708953afe0f28ebd835606220d2c1dd034a062275cc46508911dbe309876e95bf137c56f4e998726284a747c73b0f5d3a2622d82549d0b0df41b346cd86fe0d9a365c6cd0aba1b2a740c3bf075539d61f283609cd70e241b347738ee60c3a734c38906d138be1bf83689c57116c5ae4e23877e387e22d83549c170f0c7014dff89821a825f1c3310ace158a5cace2307412dde1c0836896eb00246894b7381ba00625b6c45b088d2d961c0836696bf1a0c3194b5d94a615525a9c19f03152d460a18074969b116c2244b47854a088a595c19f02ed0ab61e184df13f50a9e15382ac961b0f847014b0b8792380a156c2ad065d2c0e2ac817a9047208c41d86e0833707740cd818895ef067c0c44af58482295a579c43315e5297e52f836695e708547554aed8786118c1a14ae7831e059a535c801074a121c5354ae589be0d9c1b483e1090e) (ReplayFast.packedGroup 6 0x19a65d4832b064207345e083e5078e1d0a1b9c54f0a8a103c212813b175e04743348ba9078e1a241f383728d131c7c38e832b06421a242e085bd14422b540e485770f1627c2344c5a30e421c7c38e871b159e2b4434186d5181e304c70487ef0c321c943d88679090e29221e3c3c70782168c390871f0e3a1c4419583210bfe0f9403f8acf15a21a2c34485c30c521b7c50f8a611c121fbc0e4816d100a1ec44f68ea71cea07dc176851315fa1e8a334c7210cd22ea47218bc08cd32ea4390871f0e3a2f042ff83e5159e2b445508627068a2b22212c425178904ee08e854f07ae152c2b98399084a2ebc5e282790e421c7c38e832b06422a6454e8a9b08a618a42bb8a0f0276296a212cbaf023a15cc390871f0e3a153c2a5832b0642168c212866907ae2e8c1cc83c315322a6c5078577039227840b686170ca119a638f871d0e622ed430b89930c9e243c71544258ae61c7c38e854f0a96151421283990e62185c32783451326129c48786690b7e170455b46698e421c7c38e871b0cf2243c57185c3156910965d785a3023a153c33483310e620d441ed8425031e1da42c087b78fea1fba3b4c669066216fc78d8bb50e3a151427a8b6b09be2a9a212c425002d19a62a783d717460f0c229c7210e3a2a642df8a9c88a3122c5ae413b9fb2278208ec7210e36153c2a28453023a04ec2d585f308223ccc5f0413b88a60cac18c813b0a9e15142078bc1104a07bc2b986691446114451d83da8cd317bc390871f0bfe2b3a2f7c3e5175115fe310871d0e3615147e5411d823a2f3a229c36d023a114c2bf8bf90b462c322bfc3bf06a2111a229c4530b561fcc1f08baf0b463824705872514be2e8a229c57f175e114c1b6836707c215547058fab17b115fe09d836d08a605fc3df8bc888a7168c2cf8bf282ff0cac1938321063217fc5608e090fde20143fa881b06d23a9c2bf848703a6063c334818902fe2e3a09ec3331ced04ee3b48453027604741b6813d0f6e17bc3dfc6191e2d17be2f78723173638cc3418b988bdf0ccc2a7854506ce17bc76284148f6f2fe41b383e11c060efc25684468ed304ec1b68367023a15d4229857306560c9c0dc857b0e420c840e489d7179e1db409d836d0a9e15142f784150f7e279c1eb808b06a517be390871b06560c6420585ab03d217d2229c45306da04ec1998367023a1c8438d854f0a8a17bc00a8769011610542fa85ab179d1da6195854f0132019c00145ef88a60db409d833306ce04742a78545002a01ac20a85ef0ac63c7c3db445386da04ec1998367023a1da40c68f1f0006114c2b187b78c42185c469476d96fe06fc589476986da04ec06383688db70c8400e8023025d114e2a785450bde01c420a413b932604ea1b9ca3b168504ee2ba807f023a0db42b9813b140a306c09e8ea50d06197422d8e3d182e392c3988449180104ee310871d0276134438d86c7175215d403f855f0b560dcc32e86830a9e151420785730e42152c79b8baf17822f141f28731094e2b2a228c36d06a2288a1b9c54f0a8a103c2ba807f0276143c25b811d0e421c743888b0717ee2f946078e4506e6386456883bf0a021cf43f382ed109e1be2160c19f003104ee2ba836d027a04ec78587ff0582171209dc13d06da04ec160c3bf06a20b02223cbf907862f7a160cbaf04f30f0c5d1413d8b462eba09dc9fb023a2fe42ba836d0a9e04ec1eb8ea508b604f45fa87311c7a3f4c5f6413d88b61c7c38d86830c522fdc30c867b0cf2121c09e8bed1c9a111a09ec7210e3a1c6c22782c10d9504ee08e8bf90aea0db42b987210e3e1c7455c8e3d06a2392c5118bd306d2121c09d8bed0c3e14dc227864f1f922fda09dc71f0e3a111c7db845b14e62fd208ec36d0e421c7c38e854f0a8a1a9c515807f0b4204ec35486d5023a04f413c83d7157213cc22889fb16f22fd2228c7210a9e0f5c7858e210a8a2ae4279807f0e3e1c6c22d84511fa219e455a865d06862f7213ccea508a609e471e8e4b08b60ce439886db090e111c4fd8bec8db701fc390871f0e362b8432e876d08961f6a229c6a70a8a13cc398827993f62fd209ec7210e3e153c2a28ae9157a13e41ed8aa507ad047609d86d514560db4390871f077e170c08e8a3106a20cac19081c91c66236a08ec13b145601fc35486a70a8a0c8418c811d01ce13e415888ce823b0db451583bf02760d442d0807f023a145c09e807f14aa2f4a09ec57306da0efc1a8827907860f3c511881d163504761b683bf02760d4413c8453096e108c36c87110fbe04f4739811c88a72bfc1e18b0084f31edc5b8411d8d4e15141b68a2b00fe04ec35486d90db609e427986d50ae61c7c38e811d0786288c5fa86150c9e3f441b4411d8a8a13cc03f87210e3e1c7438d8bd317b60f2430a864f023a3f4433c89790cba2b1213cc3bf0e4225ec1a8811d079e0f245e9413d82761b6425b871108461e8479687e7077e1b54515807f0d521a9c1b687210a8a09e422984f3119e0d4407c8ac513921bc409e4453827628ac03f86a90e42114c07c80ff13920bbc09e4453877e04ec36a8a2b00fe1aa435586a706da1c8438f871d119e0d44562865d1516114c7e8864f150e0cec5ed42799056213c03f86a70a8a196c348830704f209fc37e85cd0ed213cc19b861b1d3d1da639088cf14e20b0610c8a628277)))) (q (q (q (ReplayFast.packedGroup 6 0x2d945e0834b0a9e0f5c46d85d11181236e1a581fb17022f4c5e0859f0e421c7c46d8bf50ae2166c1b68ed90b861f6478587291c4205ac316834091b72f041a58bd30a9e0f5c1f0859f0e421c7c2b28bf111b6170c46fc9e7157a15ec76c48db86962f4c0fd8b810fee2f042cf871f0e3a3c2c7308e21044e194c22d8a7f06811fde1a58bc10fee17be2f78bae8fef07ec190832b03920d2c2a78545081e2f04390871d0fee288456885ff0b82236c55847f783f60c8419581c90696153c2a2840f1782237c2e1874307ae0d1c2b387f71775237e0fd8321065607241a5854f0a8a103c5e08721143e17fc2de874311b70f5c2b38bba91a711841a048cf9f4619920fdc1fb0fe30d2c5d741fb8a9e0d2c73f85690ada15bc5e085590aae1c8438f871d0e3607ec6028bd7078622441f1833d180e1bb460586c70f762afc55e87f10cba3ee455a47bb8e361c742ac85570d8e13442cf85d10b9f385c1cf43e38a9e0d2c73f88910ad2167c3908545081e3cc41d08aaf0f92173a19ec5590e361c7c33c84870a9e0d2c73f88910ade15a45eb856d0e42152c29b847d17f63e845298ab283f707ec161c3c30ade2e8a0fdc5ff00fe153c1a58e7f0ad215b42b7859f0ab21c8438f871b0e22152c3dd8abd13ce0a0c2bd8a9907320cf458288cf156612cc28281fb182a1a4433c882b1bfa2abc28b83e30fcd07ee14186ed0dea3dd416181fb1ed1233e5ed845b1f9d0cf6390871f157a152c34187f10c4e11f478585371c420cf45ee47f18e421c7c55e862715651eee390871f0e3a2afc4f4857715851eb62298a0e8d13168c2aa434b8aae1c8438d834b1f7a17cc331c4050d122ea21a5c34b178113de2bc816686970d2c5da84f70b3e155c3d685ff0f7638243fc85c5077e198c3f8856d119d1fc62ab859f09ee1eec3d685ff1c121fe42e283bf0cc60d2c3f888cf8eda00841dd84d111b11fc638e87210a9615bc23e8e0115b5198e33186a70b9a22823ddc6630f5a1a9c2e688a10bfe01fc354859f11b11eb63318bbb0aca1eb436a8bc48f5b198c03e86ed177615942a5834b0ace11f427b859f0e421c744c98c1517ba118456d8f0b0b82233a393c5591e2d177603e87210e3a3e9452644f78cc613dc45288d309ee2294448855b0a9e159c77a83de89ef0d2c33187270f761a9c2cf85570a8a1fc45fd85ff0b92171c1df86d50f5a2ff427b856d004e2e0c1dc83e11c123c2c4028e3b0bba059c0e98b928fe30d2c33187270f761a9c2cf85570a961514195832706420c642b385650ad211f45ea8bfd17061b542e58f0b077e0f3c71d87ad163e3b0c0b584f716ae089c09080c08f771fe43f847278e4e1eec331859f11b21aa477548d98ab21c6c38f89e30cf11eee33185590e361c7c3938679090e167c2ab83bf0f5a134440147ad8d4e1c74195832106320eec0138021056207342eb87bb0f591c9e33186a70696155c38e832b06420c6439383bf114a1bb45ff88d90776009c01082b116f6073427085d691b31a9c39388a517fe1bb438e854b0a8a0cac19084f711b2305436a88db0ace15a45ee847d08c2072451348db8b3e301c2ff8eec91b3156c2b58bdd079e3c6c59248a580fe16f403e47278b3e1c8438f87270dda01f436a88d30ace15942b48bdb17123c2c71d8e2102ce229419f48d380fe17fc2cf871f0e3a234c2b5856d17ae2e147858e3b1c4205ac1a1822708b6194a469c07f00fa17fc4e747278b3e3c2c7ba87ff180e172c2b286d51829198e38d871d0ab2155c33186c7179d198e46c88d309a20d2c2ac85570e3a1c6c2a284f70d922ed42cf8bc90cc615945dd85ff00fe1fbc71e87f51c96113424388db120d198e2cf87270b3e1c8438f871d178a2eec2ff868300fe2bc43f78e3d1ca21fd47258a651ee215f422682190cc6276a393c5670e4d236e1b4865d140123662ad8ef091a7156438f871b130d233e710834291432f047cc880b00fe20962b285ff1775202e5e78f9911be2f121b9c55b1e690d2e2ad83731e6a0d2a3eec02107a60ee21b9c3730ab61564450845886e7156c2ac8327064220943ee856f0ad60dcc12880b510151f7624e87dc91430ed400148258aae24442ac83210632088c158880d804e3efa405c003076a115a3eec5571222156c2a7832106321f741348ecf056213bc78d802707be0eea3eec55b0aae1c842a78fc31e6a3a821a5c5571222156c2ac854f0a8a0cac19083190fba3b1c0a782b104463b3c1a58269018e0dcc40580030042026400985890029202e4da854b0a9e0e6400c43738ab6156419383210ade15ac12884730006115c05d802114690d2e2ac854b064e0c8422a80cd0c9a02d4242856f04a10d262f785cd07360dcc2a78545081e17fc2b9859f0c4a1c8438f871d06560c845688acf0c4e18a45648e0914c20d2440287f71d4e05c40e981c90ae21ed41a585c3155d1f6e1df87bf8b46380a3d8c54f06560c840e683db16260f243a18bc08f170fa45e044258dbe1e8a09dc373175204ec2128689800e2cd2212c71b0e4217e40f2880c8277109409d854f0a8a28ec208442586e610945d7854f07b61a241f085a30ed2380a344c7210e3617cc2d586890ed30f24589468997521a24345c6d5179d1a261958321039a1c74193831914361db4595880a86e710945d7811d0a9e1514207837307b6) (ReplayFast.packedGroup 6 0x14e02983c716d61d545e7405384560d2c390871d0a8a0cac1908319077e0f0c4528ba30ade15ac0e48bc501fe2f3c36a805309f20ac45b584e315d617042eb405386420cac2b781c90ad6155c390871b02fe17d42f9834b0a9e152c2a28eb7003e01ac029841102420e047b08481069d03fe2ac85570e3a1c6c36386c9078e007c07f805284572c4c1e485570e361c840bf85f307c21564115871d0d8e168c37a43c78e361c742ab85590d8e1c840bf85f306961514195832706420c6439184f51ca62e3a161c7210e3a1d12115c76904562f3a13cc7ff0f8108ae38d85570e4205fc2f983e11f8d064e195832706420c641e4822a82ff0b0c0bf854f033e0d2c2a2832b064e0c8418c8193082a0f1c13c8723171d09e62ad8ec483270b0c0bf854b04f216242a7856f033e0cac18c81eb001e0e640b885591d76064c5f482208327156c0c98003078e15642ab8758878f22842a5854f04f205fc2c482c30ade1c9c1cc419383260d2c2ad80290005064e161817f0a9609e42c4854f0ade0044007839902e205bc2b681930696151419089f300aa3adc20a812d017e3b1c23e42c384f205fc2c4819306560c9c190831903720724161876d13e607bc55642c384f20d2c190832b0392064c1e389f305862f021e3c54b0a9e09e40bf858908460e642b5834b0a8a103c190832b03920c9c0dc819306da156438f871b088e1ed40c2867b088e153c2a2840f06420cac0e487210e3e0f2c1e38bf117ea2fdc2ff868314610f1e1e48b2116460f1c58c44478a9e15142078bf3180619a4606442386962ebc13c871b0e3a15642ab84230d8e13441c08bc10b3e38a2211c5591e2e22821f1c26901950dd60df89d484f30d2c13c8bae8587153c2a2832b063210540f787b484f32f0413c856906420cac0e4854f0696159c1eb837507860f2c1618366879b1f243bf42c3878615a4190832b0392153c1a5856707ae168c161854f0696151420a85690eda00741a443cb8a9e151420785ef0e850dd613c856717450d262ad8002867b38ec0b442c391221c8450b85d11c050a0e4ff85d3142d09e6141856d0ad609e45c382c317b109e619e85ff04f10cf6141856d0ad62e141618bd684f30a0c2b6854f069615ac1eb8efd04f20cf2161c2830e3e1c741618653044e168c0bf818f068f1ddc0b442c397820a0c2b5856d1dfa116c1e1854f06960f5c161833d86560d2c390854f0a8a0c6450b876d13e610540f787430baa2912161c54f06960a0c2b583d7078622442d185d1172a29a2141c17f0696153c141856f1cfe05c41618c03180a2f5c1e183e311220d2419e857e858705fc14181710a9e0d2c73f816f0ade0d1c1618bd907860d241ba85750f590dd638f871d158616fc50c42c3868e05fc14181710a9e0d2c73f85ff05860d26390871f0e3a2afc55e862914b90d1e2a7834b050639fc2b785a30e421c746068bdb0bfe0f0c03f8f75157e114c79b836711b20f84483428396fe2f040bf818f0b463c2c71d8283178a3f543b68571068e0dd41a48b5886eb0d2c2a7854506ce28ec20a43478b4615543e485710ab63c6c5e28bbb16d60d247878ae508e62ed2141c5a31e1638ec573817e83f7137c225417f8e421c7c5e0817f0bfe07ec2cd8bba83f705fc5e085ff0fee0e245dd41938696153c1a383d682ff05fc0c987f706ae0d2c2ac87210e3e1c7438d854f0a8a2bc456889f7082a0a0c02b81fb0cb619e41b1859b15521ef425b8bf10d2620a432c837507962afa1bac42307860dd20fdc54f0696151438e872102fe064c56884150e3e2bc403e87f703f60f342b5856507ae2afc562865d15c61fc46fe83c30f7a2f5a1e6c05706961c8438e832b06420f2c55f8447079a00ac1e481d1170206fc51944478e3a1c7c3908af100fa0d2c2b88ac50b3619741b18ae2879b0e042b387bd07990f2e1a5854f07b60f5c1a3802b0ace1ef4326417f8fee07ec390871f02fe111c1e585708aff1eec7ca44479782209422387f1032623045e0444780fe15943f8854f069605fc1eb81930fee2f042cf87210e3e15fc7ca84470696167c37686a9158a173a2bfc07f0aca153c1a583d70e42151429b84f30afe2f5c60583c30d522ae22bfc34b0a8a14dc27985590e361c7c33c807f0a9e0f5c2cf87210afe1aa4223cbdf088e237a2bfc721159a0d8c41c417f8fee0d2c5e0859f0ace15ac3888bf117ea1b545fc857f17ee1a0c1c0817e8aff155c1a585370afd1c46388807f0ad6064c3fb8bc111b62364483c8c1182d23662cf86ed0d52305429b88d917f9236e5e081930daa2f3c460c71b0e3a15642ab86c709a2274a388c56b0ace064c1a58bc10b3e15642ab871d0e3617fc2de8bf1180a1b5460586c70deb13442e7419383260f845b287f68c9b2d041e6ca3b1641064e1e6854f1782064c1f4855b0a961514195832706420c641e183c91672383c58a43cd97820f843fb859f06ce0db43d3833f17450f2e1c4859a837b3a5c3f0419397820f843fb81fb06961c8438e8b011702230403e85d10a2e27dc1b3836d07022f4c0c9838917e1064e390871d0a9e0d2c1eb8abf07960f3438f8af10506167c2b981930ae206f422d864d0682299c3d481650ff2171a0dec6250e3a1c7c3908af100fa1c4456d86530966089c3f3853f10561a4437a8e61037a27f2460c3e10fee)) (q (ReplayFast.packedGroup 6 0x18d23bcc7f50ef114be297870a93e311845af47f3847e185c32b43b584460a1c11243b38b5e3c621d3c3b3074e0ed43f9473185e205ec3988e908deb10bc30f8edd0dea115a4f6c46d142527ae231844a93d3167c78549e78b5a0ef20e0c331038127863a5877c93b70dfc2b3859693b306fc0b349d7847e3a424eac59f1ee9274e0c7859893a315445f183de939f05840ad83ff00ed26f611486348ea7056c0af875293771b5477549b59dd22dbc5974993858a1b824c8c61704411b06360870c931f0a3c143818a931b08f4758498789c211320e7c023028604c408441cb83960c740e7498386460c6c14381cd02e925e62d38f6e80f30004109820700f125be101842d09111cd614284bb01b21cd4043496d866e0ccc19a852508221524253496986620ccc2a8854d073124f625f84a6922301641758140921f0a1434849078c46243c11282f5029e1264483490f8c460bec064814f120f148c22c48df89c2112a46dc4c5097a0da246cc1c3038a01ba460c461114b112472c834091430bf429386770e1d1ff676f87fc912300941ff83b88c1f183c7a58eaa907316b420283b884df09bc0c6482f8e9e1eba160c19f16562bdc0cd817903c60b0402941a1833e15a40d081791656062c17c828700a510a62b78178858320bc0098429058120be145818a86b30d6422648258d961b4430986e8901717cc2fd820b1d551fde25e807c8fe715bc53b83bb06a2131428f843100f91fc61b38ebb0e8314743a047db8bfe17223e0c3c5067d1ef62948f768f773ec437047b589ba112a3d8c1b102ed1eb60d881788f4b067c167479b83ca0632167c177059e05e23cbc4a5019d1e2e163817a8eef10bc20a476d8cf619fc26086a48ed314ac7c44759852a032a3a2c48b15bd1d0e2768edc8e8312fc197473185121c9e10682c900dd1c8e23383408e431d3c3eb471f86c6104238ec16102be1c721f1c15b02be0f8a38ec19f00251c6e0ae815f1cf51c4631184548c1310f430446f5897a149403e46db8bea17ec57981888d8b13b41dd468b8c42088a334c3c30741198e31082208cb3007404589f3009e0b5409646398ce63c422f1c4c10d4514f629a853b0a7a1aac1718f688bbb127c30d84548b9f0a5c3cb427f84fe18a434845838a4e0bf433b870a8aa712fc26680ce8a9f16242b1454b8bc618322a2ceab0c1a14e637385ab0a6f1dbc3744127824e02e225bc4cf0d49111e31c82d30ac616ac373405380a63d72211c0531e4d0eb60298f248697014c77942a780a60a9a197c0530a710cb6029832c838f014c0e3432b80a63ab2193c0530f4901fe0298eb280fb014c2a9406f865e014e037807d0b5e0cd402989dc80fb01bc03f855d00fa3ef433187f280fb01fc30b8bc5064e1a2c03e432780fe18747cc432180d6273218cc0eb12c50b0e51f8a410d5228f20c9cedf102d01fe03f819284570efc7754193832601bc19a80530ac501fe5e7822b06321b54354807f114a0b0c2ff85bf00a61c8438f871d178a2eec32786510b26116c113836d068a2e8c7728e3316fd0c662e6806f06560c9c190831900fa3e641a58a0d1e3e2e3c73383ff1f890d2e2e6807d1f32014c390871f0e3a0cac18c83ad03d629442ff834b1f5d0eb62e6807d1e3e3e621a5c71b0e3e19e42e6832b064e0c8418c81eb171e0d2c004836317510d2e50685dc8457014c03783350ac6173438d832b06420d2c4058f991c6601fc03e82c3039216fc115434b979e168438f871b06560c9c19083190cf23c7c2438b8f00122ea429b8803176908ae1d68a2e832701bc2d68bc0827727ac1a0411d87fe0ef2037c06f023a2f3a037c34b02760ccc5d780530006108c00e819300a604ec19980030846008c310856306560c8400e81cd0db60d2c1158ec71c0e01bc36284b716d508ae09d83330006108c011832b064200740e6834b175e151427a822a8847111c09d833300060d2c2a7854506560c6420a81ef0a961c8c2118b970586174c2e88a430b7a17722a5c13b103a152a211c32b063207bc3918b9700520c642a2832b03de153c20a84230e822cd2115c22b1c1a2daa1a5c5830696173a326c08b0099173e2e78b348b07153c1eb83db0b0627622e7cbaf0b9e2f022f7c4651c9d175628d82ef1d69173e1f487da8b07153c2a28a3b088e10522bfc461105d15c64b489bb01d229f22a5c54f0a8a105459a8baf0f161ec225bc7210e3a12dc3cd87210e3a25b42df89bd01d225aa25bca09127203a44c74453922a2644076898c888f04ec029813d8c4204f2211cbaf07d22cd21e5c08b00290f1e2de893c8697153c1ed8a3b07ad0b0e452889084571c8438e822b142a28b42de8a28845706ec390871d1c0a0b0a08ec71f0e42014c08e8593071204ea0c9c4ad032504761a5822b1776014c08e8baf0b521c7c38e8bc50e6218543278ba308b60f0c7e7434b827608ac29b8bbb00a604745d785a90daa2f2434187ef1c7a1fd43fd85830c62063c11381790e3e1c74195832103922dfc0b28a3684572ebc2d48bb509ba04ec5d780531c9e116c11583bf07860d545d1422b9c121c9471e8e4b04560e7a1a4c7d5074a08ae1f08e551d7505fe2438e651d7504ee7e2805302762eec0bf8319064e0c841958b8e82ff014c4b740ff804627e2035ca9101d225fa029c34b175e08ac029801f0691) (ReplayFast.packedGroup 6 0x1b9c374862502b624a41708161117621a40a88551065215cc76d85650d2a1834416897b040627f415b82b51276253c7ec859483fb151c18b86b90eea28320ecc15b02ba24a4170816111760c342a886d30576095c4be8285097612cc36585050ae607640fe81f9040624ec4a5897b0bce3d4a0ecc6d30d9612ec142871502ba058445d815b1252151c0a8831713fa1e6441687cd10221e3c349865b0e1e17342c68e7112f617942f389711296146402d83ed00120762282c6d3050a12ec25986cb0e2a05740b088bb0a8e05442a88329062e3aac4bd8203085a27f4187882d08d63ce428286931ce2196c2e6870e8a0b1b4c365815d06521544755897b0aea259c421882d02c222ec21684bb050a1c540ad8929010605442de85b30ae21414370853f0c4e18a409a87d9084e3ba43a78e3e8a0b12ec2a6854702ba154418b86dd0a0a243c4b9865b068a1c3c1eb83df073200841fe89e689671c540ae81611176056c49480830a8e05442a88329062e12cc38582e50a36175c2b98eab12f6080c2ff8d5c8baf056c0ae89290a361c540b088bb02a2175c4bd8203085a27f43d1882d0dba1a522ebc15b02ba24a428d871502c222ec0a88551065218342e686fb1096213c4288e9713fa1a540fc86dd12961f9c2f4842112e112ce38a815d02c222ec041815b02a2154432d84b30ae61a4c410882d108a27f40fe81f9040624ec4a5897b1ea6179c2e686f705c912ce32d80830e2a05740b088bb0a9a056c0a8855106523aac604897b0bfe080c2ba85bd13fa259c2b88851105a1bdc34884b305ca18944b9834508fa136e30e82250cee0eba12bc2bb0e2a1b4c0ad815d12520b840b088bb061a020c2a6832502a2154419482570d960b9426a8eab0d461a94604897b0cb618942ff82030dee2124428883b13fa1b8413e8505129e19144b944d582c2057c185859100250c2e0b0815f00290a763cf858b0035095e369854d0a8e0c9418b82570e1e1c2c35085ab0c261b3a12bc15b02be0a72041c54702b60c5c0af86a701061c2c12b829d8ce219bc068425781060c7c35386e702b6057412b829d01de03b4356892e853b1a9c2a383170e16196c386816102ba145414e84d5061603ac45b842d0842257c2f2895689ab0b0c25d8285063e1a9c37383190e2a136c26a816102a205742a88329037a1f9c2b9882b1d561a4436b87a3095603ac45b820312bd12ae0b0815b117e080c4d7429d863e1a9c37383190586151c18b870d0e16196c255829c8a2b056c0ae89b101d6258218cc15b02ba0c62255c16102ba0c2c07582eb116e251421685e712bd0c2e0b0815b117e10b421089af0bca269a161c15b02ba057c47180eb11f10a76183830b09b613540a884bb0fce20ac16142578d4e151c18b80830e16196c18f86e702c2056c0a885510652057c12b8eab0bae0a744d688d1152224145478a8d0e2a0b1414284bb040612ac46a875b13fa04cc14fc427022a3ba214ec16102b6054414e829f061a03a44e589cd118e14544e445d782c205440ae815f12ba25fc4be88bb11d625ec14e829f0a2b1c5414284bb040627f4255c82d05871b5434842578d4e151c18b80830e16196c386831f0dce056c0ae857305860a7414f84ab04ae25f407489ca84af0c3432d816102a2057438b828509761a4c4108829105a1e4c78189fd0bae06f435480e90a32145445d897112ee095c0fc85f10cee250a354c5cd02c2056c463896f03f227242f389968baf17340b0815b0b1a03a4463896f084227242f289c08b1b17340b0815d117625bc210897b0bca25c2255c31f0d4e1b9c0ad815d06421b644bf432181d214244e6430d82b605740af88fd01d223aa0dec717050a12ec0de8692858717340b0815b02a205740af89ad11a22a444ae8905151e1c54284828509761a4c414882b1e0625bc54685e51506146421087e681070c7c35386e702c2056c0a8815d0aa20ca40af82e50e260c8435489ad11a22a444ae89050a3614243b984ab03fa080c0ff81f90bae2a344ef82c31ea63aac2c6858f0bd22a3c53d8a83097610ac02d87e3061a1cbc08a8082895705744ae831f0d4e1b9c5488509058a056c4d6851b05de057c482816111a21c4c0a88551065212ac4fe8851105a1bf432d8a21151a3aac2b98a23151e162c53d842b09721e8a511c31f0d4e1b9c548815f120a12ec36a8694944305444fe881102be24140b088d10a9a0c94216896f0f4615cc25d86a3151d12ae0ad89ad0a360bbc0af890502c22344389854d064a05441408277050a09f44ef8a6d151e29643cf8a8d085a28843518a090cb619cc54286fd151212ac5404a218ae616442448a7b101e12e43f3479f8aa20ca42c68eaa8ee70c7c35386e702b6057417283210d52257454882c5135a146c177816111a21c4c2a883290b9a183454685d3040610b4161815f120a0584468815b135a0544194831703d607bc02b814114da06144ef82810d5f021c397879e828309dc3b981408643056c0ae86af0d560c82354c15b02ba1aa418cc3191365287e18f83290391286e2458eb89433286465b84631a99286623084651965285e1518222942b05540ac81531166003448f4a0f8ebe03ca259c4b30c4e1a42506c70b1db61c3a025c04b0261282614986450d4911de23b807c940b09cc3cd49f786d210c475d45b98b72))) (q (q (ReplayFast.packedGroup 6 0x1c6406d851102a20c7c19481bd0f461f9c2bb882b12661a4431286e9063224dc15f8fd9129904de0ae80eb10ce056c0af81358a2e095c06840e982c2057407588b7085a1c644338511058605442f685f112ae016c09980e90a2a095c4ad84af03e103a625d80e882670574433831f0a0213f44b18959022f18dc37440e982c2057445b842d04061c640a8853f11aa021a06dc16102ba01ac07588b710ce0b0c0ad830905de04cc17582e705ca25144a8854b0a2e257c28a842d0e6901ae0ad815d01d226b408b8a8d00d60bbc17582e50a9628f2035c15d01d225740ad89ad110e15441948117151a1834755811900d60b1428485cd02be241406d8a8f09760a140a0816111a2020c0a8813505ca146c37d884f10a21f9c4fe842103f22a0c2f48a3c826b1544194860d02c223440ad89ad02a2152c2f28a3d150607e428c84210f45046e411869482330c7c29c411782be03a448280db151e12ec142814102ba25740b088d102b626b40a88203085a04d408c811702361d9209ac15f120a0584468815b135a04cc39a4119826a10b410187a3061e046479c8ee8826b080c09b8135061e11ac79c829e81b70504074888702be24140ae895d02c223440ad89ad010615341928151063e0af406d828104ee09f44ef8a6d14b21e7c28b8a8d05ca10b428d81d70dd21a842e7806b0cb629ec28484b90ba9075e0af890502ba25740ad89ad02a21894322863f150a01ac28384b50f750506074888702b626b4041815d063e154419487190e261c545848a8d05ca01ac35c85371d55036e0748307057a05040af890502ba25740b088d102b626b4041854d064a054418f8329061e3aa4597846b1e72076441d878514f60ae44ef80db150a075c37486a500d615cc2c58199151a058c21685bf0112282c01581d0857303a418382bd0282020c15c4307910e056c4d6815d05de0b9c172851714d90af60ae80e912ba056c4d6831f057a0b1452c858d00d50ae60af890502ba25740b088d102b626b42a68151061e3aa479c883b03b229ec2e781d7150a12d42c741d99e7211ac25c850483af189431e806b0a121b820a0c16111a207fc10189df0f3e2a32074c08302c2056c0a8815d061a050407482b910e2231c0eb85310a7614d425a84af097212ec4e289c7136e272c0ec825705ca0c1c19089fd03fe080c4c5857113910c862a6815b050209f44c5899d0c8a173a183c54d064a056c42888430df2196c35086250c7a175a12bc54d0a8e0c9418b866f0d46283435041d982b621c40ae82dd05c6268428b82e483af056c0a080e902c2231c43882b9061a020c192815102ba0c7c0ec898b03fe0a0418382e50642272438c842d03ae0b744d08517139615dc12b87650112026c04e873f133a3a5c3c286950d1e18940b1825084af0a040ff815b02ba0c7c194802b005a04542298ee903a21d5c0b187870d1d075e14081ff061e075c2358256864305840ad88c702a21544194860d0bca152c4e0807b132e10843b382df15f21aba183c30d050205840ad80e9118e07fc15c81510aa20ca438982e303ae27f4187811510a211ac0448533085a1bec4e485cd0c1907660ad814101d205844638871061a020c0a8815d063e0764259830704ee0a1413e89a1139626743cf89c9085a145c172841f0cb619cc4e385130df2213c3f383210b1b18fc374441f82b6057407488710a2e0b940b088c7085a0ae42a6832502a2107c3518f110642273436585730c4a3064370883f10823c0c3f386f312dd145e2a68547064a0c5c33886a3141a3c42259c14101d2056c438808302ba145c16f82dd05c6265c4d082e5030a12cc2c685ed0b66151c18b870b0c421b3a2d9c6ff17991636194831703d512ce0c28325063e0ca437386e90d7207f4259454b8aa20ca42f3860c8a2f050407481d902c2056c463808302a2057418f8551065216340fc8203132e27242a5860d0ae217342f485e7136e270417288250856145c37386fb06422a022c6c14101d207640b0815b118e0ae418680830a9a05444fe8b2f061e210c5b7846b0a0a26dc2d9899d0b1a272c2e786250c7e0c842ebc6e1139916360a080e902b616cc4ce830d02c2231c0a881d905722cbc5b7830f08d614144db8571139227f4421831f0b1a1ba4325858f138916ce0a8814101d2076415c8b2f16de3bdc186458f813e3ba22c6c141057203a4041815b02ba0c7c1948321139a1b8431485bf133a3f6422945718aa20ca42c78eaa8a0b10ac1f6cee904af045404441d982b61c6438b89c90f3e272a0a0c30d02c2056c0a8815d063e057c49488bb05c207644bf86e9028218fc31e894f017a25cc15a827d014212d457d81d7126a1e7c4bd82031369075e0ff89b482830c7c0ae81d912fe1b9c374861302b624a41708869061a1544194897d050a12ec12b8eab12f60fb435c8141056a253c3248562828305740b088bb085a080c25d82850e2e18940ad89290a8e054418b89fd0f320c3c416878f08d61a5448785770cb624d438785710282016402d894b0ed225c20a0c5cd02b60574494886902a205040eb89530a0a252a2b8c15d02c222ec0ad8929026a021a282c32506520614259c82703710fb60ae83290aa207644bf830d12fa0a1425d82571d5625ec18f86e70dd2184c36885ab056f2efc2ff8bb884af05744be8717063e) (ReplayFast.packedGroup 6 0xa143138ee914de2492074c62501b6056c0ae88650aa20ca43068eab023224bc2b981611166057c4708325063e03a42b8892d12260a1431481ff0d1e246477481630136094206dc15b02be057447084b90976247c074892c813f02740ad806b01de03b40ae88650aa20ca43068eab023224bc15d87150b9a0584459815f11c2020c0a88533084210ac491891f026617a407482e5122e24b417181f9050a357204ec06b010605840ad815102ba0c7c2a883290586036c435891d117e066404f8515050a0274299842d084226bc4d3860d026617a42a285cd05ca265418c82ed03f20b146ae409d80d60b0c04f851509760a140cc815b02ba036c48e850302c222fc04181510aa20ca404e82e50a1e1f9c29f884f026a18342e686fb061203aa09ac06b0586027c28a84bb02a2056c0ae80db123a140c0cc809d05ca143c0e4409d80d60b0c04f851509760a140cc815b02ba036c48e850302c222fc0a885510652027429f81350c1a050209ac19900d60b0c04f85150976056c0ae80db123a140c0a8809d0a7e1d6c46a87e710560a140b088bf10d61544194816f134e0744755854b0ae604644ca8695063207e402e86270a0a02144d48135134507460ad80db033201ac161809f0a2a12ec0ae891d0a06054404e81c98a7e0a140b08141117d05be0cc806b0586027c28a84bb02b6057406d891d0a06054404e853f050a058445f8133028312ac075c75b11aa0fb204ec06b013e14540ad815d01b62474281886b0586020c2a3831f06520c5c28584d909ae14344d589a7026626bc075809d0bd6050408b86e70e16302418c85bf0cea15dc2298563131205bc0e441178dfe045a0a0c15b06c60ff44d1857517dd045e2a68547063e129c30f86cf022e115a04ec4bb02b6057448e886b0a8e0c7c18b870f0e1a196c33a811b0b5e1b3c2b186e90c9218943238999121e26a404e8ee68237151c2a8840f09362faa075c0db02b601ac28689a7026612ac28589ab0586027c28a84bb050a058445f815d123a21ac2a3831f0aa20c5c2b980eb0e1e1c3432d86750d2620ac0ec89a306c63db42d787750dd21b3a075c57301b612ac0ad89af00d60b0c04f851509760a140ae891d0a06058445f886b0106173408c896f0632203c162846b0236189c31485bd0b7e26a44cc89a501d6114a099c55106521794306409f8332056c06d886b00d605740998141013e142c28789ab04ae0b920ccc15b01b621ac041815d063e154419487190e261c5458489af05ca26cc75581fd0dd105060ad80db02ba2474435806b0586153419284b5095e12e44d489ab1346095c17280e9095604d40a086a30d4a2824339863d1332267c18c82bf013a09f417487e8828303a4255815b135e04cc0b088bf06520c5c2b9859113120a04044873f08d61e144078197091205f42e685d303d6265209ac15b02c222fc0ae891d0aa200ac0178377134903a62a8832901d104ce0ad8161117e1544194842d085626bc4d180e98b163aaa04fc06b02b6057406d891d0a06058445f82c302a2154419487e70fbe14fc42087891ce623543ad809f135e3aac3cf858b1312268c0ff82810a09027e035815b02ba036c48e850302c222fc16180830a9a0c9418f85510bfa080c07486250dd21a9418c85730b7a16fc4d28453013e26a4075899904fa1cb4282802b06ee268a075c15b02c222fc075811f80560222075c31f0aa20ca40e883df0ad205b41a28596813f056c0ae891d063e0ca404f862d023e266401581d102c605b44c48281033103a60ad815d123a0c7c4c989b30dd218f431f89a9133209f42c740db80d60b0c0b0815b02a2057418f815f01d6144445b80e905ca1c4c099895f085a036c37386e9104a18942d781350a2a18f431f8959129a02f427e84b501421f7c5aa8e9309be11a209ac15d00d603ac099895f0a22056c07482e50e260c7c06d86e90c4a1b9c41285af05860a1425d8557028204d415b41418d0205840ae88b712be10b40a885510ae6164c34a882b0fce13fc27e89551c36256206dc13502c2057403580eb116e04cc4af842d0406056c07482e50e26036c28882c30106054418c86cb0a0230442ff8c0909aa145414284bb0f461f9c36f882b0d2904d60b0815d00d603ac45b813312be10b4101815b01d20b9438980db0a220b0c041854d064a054418f85cd0df621344278f03091215cc09b86e7063214043f384bb0a2a04d43524137863e16ac41241358c4a212441d884f02a2057428086e10fce0afc25a894d0c8a2562099c15b02ba03a4172871301b6058403580eb10ce144416180830aa20ca40af860d1d5617342b981190df60c64425884f10a2140474b8133053a1452099c16102ba22dc0a8828509761a543f386df084227f44ab81f90bd22512074c0db02c2057403580eb116e219c28880830a9a0c940ad81510aa20ca4074895f0c1a3aac2a585e50bc204644a2895700f604cc18c81f900b210845a587150dfe3b6c5a486a1168a14543428687084903a60ae806b01d6219c0ad815f01d204dc09a8514826f05840ae80eb116e251421687190a220b0c0a884bb026e1e847968910826f057418f850112c6075c37340e981b601ac075854702ba0c5c074870f0e1a196c09b8515028214044b181d78d7204ca0a0c06b058612ec142816102ba03ac45b842d0406)) (q (ReplayFast.packedGroup 6 0x39a20c9c1930c65141e26184bf017600ec00a450585261a92281c98f00dd140608980f481df1b542d080ee89ff137c1ac44fd8b4631e226cc6d50d69135e3fc877a868f06441a344d584da3b42162c3010cf50af615e82c489730e1400a44b785e212aa25ac2cb025912ce2cf83c31da512be1308759031512ae179818c8913024c02a44858dfe1b1a235c1a70315114e02782d500a1111e2428454885706ac0c5442782be057405c420b86c6082c1b1859b086617a4306420b8416166a212ce3b1c421fac0b483410af618ca076c3bf01d9108626f83a2883f09ac11044198b461e9c57643ed870a0d9a1ddc59f18fd0e1e1c3849306d10ee61fe8eba81db134407643a9891e11521cfc7f10779087e276821f0dea0ef2156c5a305590dee7b5834086ef0e247ce43599d820e8a190c5a306330f0c786430986320c241a187af0f561ca43fd85b902d50c262dd85b702d60c2431a43199c7a1f6478687fb0e5218d42e1816a861f116c2ee430d89a238e2183c4dd07860c1a184c7fb0ef90c1e2aa87c91dbe38f4725839f06b20cfa177c3711f590bb62d085a319290bae26e85a91c4d0ba67a487a885cf13742d48e4e85cb06441b8813a85c70ff47cf42dd87fa0d9c75d83b90e820ef2162cc5108ce325a161c5a119090b061dc83bd077e134472e42bf8ff21ea215ec46108c6314a15dc4d1077e0eea15cc5a5119d045e0ab8116856f1c74160429f8ada1cc20a0c42f02810a7630a8ee0850b0a244c142818b563a0a13fc5a30cd109f62b687f284b3188c22c4257871e27b210fc5af0d8907fe30c8e7882330bdc08c404b85aa012a0fec025139d07e6181852e83431c740d041f1853212da0ecc4c10c71075e311822483a315bc1a841c98c46088a0dec435013106664c7822082df001c631416d858e09420a0c54908620d441a7856b090104de0ee818c826b09cc0c641338c3a09b4110411f8c2e195208dc20503d1036606c82590f261d4208cc6c30a421c3208bc4bb050a1e72077cf0b0fd618d2076c021077503a630d849f08b1036e0b0815b1382235c02c8a46817b1bb4335406b82b60574086806b16d1027e2b286970b25027620c83a2811313744fd40838b4226ea035c54d064a05840ad815102ba0c7c0af808300d6027407780ed11c222cc04f892b0e32080c21680db017a173404482e5026e0b8c37386fb125e212442688450a020aec41d8f030f421b8424484bb0c4a15cc352892c811302f42e680db02ba01ac04e80ef02c2056c07688b3013e24ac216871910ca054418f80e9011225bc40787e70a0213f449789250dce1ba435c8636811301ac04e80ef01da03a405e80db02ba05840ad88b3013e24ac21682030e32057c47080830a9a0c940a8831f065215cc044865b0dfe1b9c4978501057616fc3ef87e10fce114c41d8e970dc21894352892d050a15dc13f830f1226246416e816d123609ac0dc40898ae603a40ae816102b622cc21682030e32057c470854d064a1a8c49682850aea247c0ae816102b622cc0af88e102a2154406c875716de1cbc3f0808909fe13f4015892106ee2492075cb3b00122cb205ec0db02ba01ac04e80ef02c2056c07688b3013e24ac21682030e3221940af88e101061534192831f0aa202f4374892f0a020aec07582e50d960b8c60885bd0ba217fc49089231812045c25a84af097212ec4928927123e24b41a286a10b0a19b41eb83a90ac5045e0ad815f02ba23842a681510f421e8c4228277050a1be448d892d0cb63c42075c15d00d60274077815b01da0c7c374892f0a02036c0b088b3013e24ac21682030e32151c0a88551062e1c3c38680e90c321b3c3f185af0e5e16f4490811f07b503a60ae815b10ca057c47084af0976249c12b892c817b036c0ae806b013a03bc0b0815b01da22cc04f892b085a080c38c886502be238404181510c4a02f4497850105761b8442087e7096a12bc25d8925124e24b4322825712320b9413e853c817b189406d815d00d60274077816102b603b4459809f125610b438c815f11c2054405e863f0c9624b44928285097613f43f08e970d2a15cc15b40bd863e1b9c06d815d00d60274077816102b603b4459809f1256080c38c815f11c2020c0a8855106520c5c48c82b504fa02f4172882505c616bc18789fd08d6214437d85d3122e07bc02b842700560f6c0e689210062114a05ec15d02b6246418f86e70c260584459842d10ca057c470854702a20c5c38786b90cb6158c31b863b124a02f449684fd014206f42ff8b5a81b701ac04e80ef02ba056c07688650a8e0c7c18b850b0a1e136426b850d124e0b9449180db0e1e1c3433b8675023616bc2b186cf0dd2192410f40db82ba01ac04e80ed01de056c432831f01b60aec15a892f12321ba4324844681b7027403580ef01da056c0ae850f05ca143449185f1122e0b7c2f585cd02be2384432850b124e095c496828502c222cc04f892b085a080c04181511ce215d448f8363022e160c5f3818d00122e7204fc06b013a03b4077815b02ba1544194860d013e143c28682e50bca248a04fc06b013a03bc07680db013e056c0ae88650aa20ca43068eab023224bc15d85010e2a15cc0b0815f010605443f3853f0fc221043c4875b0f721b84074891f06f60ce4075892d0f3e006a075c62502b6057c0ae88e10a9a) (ReplayFast.packedGroup 6 0x1a3a083c1c9020e0404237815702a205640a982cb01660ac445480950695041e08381c8896b072419b89071c1e041e7bf810181ba02e2079c0f10c460cdc07981c9142e295c083813904b221045e181d90dca0404086c15502a6040c0598919125e18a4496410382ae054c74388f681e703c4311833702ae054c11c824104322f0c07984f10dca2f2c081810d016e02c422a88fb1202076431388fe821b055c0aa815311c2247449780b50d5611542c1893081e7086412c8841016e032408640f1969e03c411385f101e63d8458787490e6e05540ac84b509de2eac1e48036896b03cc0788219066e096478d80c9021a04c6168813081e72d3c07882270be21d243af815702aa054c5b380f309a2096406480c711c20b4409640f182aa054c0e4829b10ce2d9c078875d0e8e12d45a78623110e03244354887969e188c0ab815502a62384063886b88aa116c3b4486783920cdc433810702ae05540a98259018e03244704869812201f2433c623142e3d84098425f84be08cc110486583c609ba428c5610442088c144807e909f04bc05c484d8c2e088a425c0c7106121262b3838b0b2d211604b81b7072a006a421c84319d6338c26e8ce09087356c27184e11ab11bee37d8d8f19e2138c6c146fb8df6138426e8cee8df71bec67948418c46115a1d3c3a709f117a621985e9137d20fe136867e9077127c13680d2906f1b546734833906635dc6bc8465197520ce4198cc3198120ce23384631b1920c63118220905f1874112482d9606088a10bc21701310a7e14f82229057185422b469d89961a72242c5ab090920a621a83668e831d047524825878a0e8a411c2271e9d208671c8d6490230384067480f800e358a358c4dd0b521ac2359c5a10d651d061aa874108ad1fce3fb8ea48fe3358c3f4c00718c91f9e06e80148fc70f4c1a847e19b3207546b0462588c218923ebc1bf02d51f360da898c849f093c74847bb8ada15a46e34507897a141a36fc3350dbd087e2d7821e8c23159430847b98c36107a3d7c12102111e8e09080b88f430ccc70742dd80420b723cfc43d1ea51e7601e80168f3306d40bc4793866a3cd23c8c3ff06cd07f601281fc8f1f169c1f2855516ba1ecc73a833b1c051e1e0048d348f0b169c2f6477b86e21dd624588a485771f5c3d7846105751da60aa87688ee7118c1ae476982ae029a175c46305d51d9e2d085be8c1b10e410ac2150c19193e64d85a71929184630886970c9d1d960028d6286bb3c2c5ae8e2106b91d6e6d685a91b411d6627084df1bd91d5e24583e515bd1d462708dec8e7f16a43ec473d800a31ea39ac5a71b791cc60028c628e5f16a40bf472189be169c72746c388b61b0a35bc5a50d6d02f62d280bc877b118c1ff8891077a0efc26887208e5b001462c47219cb627aa38cc72108911c5e6e185a51b791c566d785a91b851c4e6dc85a51b650d263e483488a171184285417f89ba05fc7d3470d8b521bf626e87d28df7137c6c546f988c2237a26bc4d702cd1bde293870c817b38f440f80bc8deb16bc1de45038e3a140a379c6211ced1b8627183a28dbf16bc4ee45038f4a2bdc0cf8b2b031605e410282f90a051b762058e6a8db3263c02946d785ee1c3a125c24b02f51b1e2cf8dbc8d5f168c6d740d181a204d43578f9f0a5a3dda16ec5ad05b91b160dd8b2a8d87089c32b46b989be168c71346af9f3e034403981348d5b12941b541178e2e045a354c559094a19f234ac49b06d10986130846a8d27121c4c344f7879e06fc27b40d184e612947ce818b00220342348c005189d1a3e049806e8d0f169c3ec462588ce332a204c5a30c490fde20483f700f91a162d18ef884ff0f0c76f87c904fe0cfa33bc5a707d238c21d2c4df074a20dc4f54675837e0f3c08a803906850b5e16b86c88ce3168c664466f87d21cf2336c59f199d082e1058e688cd70dac20581e50f362b647cd8be8873f0e2457241fd83fa0e7a15dc3430576112a334c3bf13a919562cf83cf037e3dd2324cd690aca35b21cfc89107fe0e7a2f2c5a30bc9182e232844a8c13182c3048217042a005a2f2c3c30bc9175e2eb8e148c8f0f2470a863d8f960e8a31dc28d0d4918e61df89f28c6f168c2f646258b3e36ca309c56b1b6917c60aa8157014917b626f85551c621f541af88008bcf350c2b28d468bcb137c41885e188c207ea29cc3cf0a7238fa2ebc7390efd175623083208ba7168c1e18f8c884b119c21240399d1e00e22e8c3cf037e00e22e7c6ff0da117060df8ec28b7f0f3c78645bd842606f226cc5a1106613622c7c4630b1d16e66a1856f1b2d065e5018197140e20422dbc3cf0f2116ce2328e3e8b3706fc618458f88c233422c6c5a10aa9162e2cf8d988b0b067c56c458184e62d4a121c1b1048605d22bbc22702d115d60c88fd489ef15547048f0b1dbe1fe471d84f7067d135e26b85c88ae309cc0c54545845211942a242e989be168c1e182e915d9152e56e8fd48a8b02ac4f08fd48a7f168c3ec453d8fb214ee3948fd48a7320bc1a1453788ce3c3229ac20900dd14ce2cf8da689ef13dc2e4453189be17ba297c6e91e3914661b88e3b1c421f940b387910b82160228bc12d0099145628f84f884ff2b1c13f451381ba3c543de80ca841739ac0d581890316076410545118efe143e76f87d50a173cbc1a04509893a))))) (q (q (q (ReplayFast.packedGroup 6 0x7a42a8802b07b21a2c2a3802d08220d8c18540558e3a03ac02e868b005e01ac2a6816102b605742a88329062e057c065830b002606d4066825306da04ec4b4818f0732121c001871b04321d4c0bd8e7f00aa01ec02b802903d20abc06d802d175a2c9c26e8b1c80f72c440b0815b063e01ec0e98b8d03061e0c76f8bad0f822e8218fcb3d16522cdc7da8b3e81d71a2c2b7817b005e01ac0ad815f0432032a02ec02f00d60c5c18f8fbf004e0ac42d78345076e056c0af80cd07c60174185836301d50d16017806b062e0c7c7df80270562056c0af80cb0042086c06680310a9a151c2a883c7061610142538399068a2102202c1610aa2057c11783de878f16bc4e8405d82c2056c1948317004a01d403b840507c607aa017c16102b60ca418b83e309ea0f1c1f186aa805b05840ad815d005e1e3402e89ff005a251a02ec05900ba26e227ac3e30a8e056c0ae862909ea13cc76580230d572e34347c005166518a618b8325063e0f8c1948b8f0ea61a3a1e3c02500ee18a403a40618ace274a019c3c7127d00c60ad815f0dc900be0b0815b0d5600bc0188033117a0184464403182c2056c0ae88b500c222ca017c15b02ba00c402d802f12291aae387802f0d551c3e0b0815d119600cc45c410b8046042a345ca1f0e3a1a2a372c26d019503ae0758005000e2e42345c68b064a0c7c19483170d1e2e3a355c15b02ba252402c89228d1f00245d3465b8a8e0c7c18b865a8d170c7c194868b039a1e84599468b800a2e3232ec16102b6102c03b465b856213e403540db82c2056c3b580da890b18642424629880a07aa2f1c47900f9160e2b487988a6b187411045058c2e3d1a0cec19d031512d62b38598883f083c0c682ff00dd02a62b781ad0152006a1cec3c51c490a7e135820e842f1a8c2f184c708a9083e0c58207031907e638787330a4e09620b2c4c3099211520a8c4c10a09051e30e841e827712fc6fd413185f20bcc189831104a2185c112412785f6033a086c2a50d15041e0838d0f0ea237aa083c1071bde138c688410789be137468c40fd81ee053a07dc84f025103c617c85348193185432b40b381f63dfa023c441042d00ee0ac815301662ec401d80f108b6011c06e80c701862d3c2318b9f066215ac752835506da003450a88c50006111402188c701fa04aa023c03b01e2116c0238241017d011e0598bb1007603c422d815702aa05445a78463173e15ac7528355071a0e4408382fb0192011c474844511d6148c197404782a201f40a38f81008e049a083c15702aa05640a988e11152011c025800f026205dc47a88f311ee05945be40f181e22c3c0598bb104da2f1c0aa815904d22e2c08380dd169e1da43a4874b0e8e1cdc3e784490896122c5d28333000600dc0028e3d16620e740128baa820f09b45e38269171602cc5d8810d0192041c2458ba50666000c0028b31028600941b58b6717561c845de410782ae05644568863020d04360ab815102b2054c06688fb115212f40048005174a2cc425088688207185c11f829e81e309a45c5826504ba09b45e3803b01662ec40a8810d01e22d3c06e8103002503c63b487470f9e112424580f0821b09b45e382691716099401d80b3176205540ac8153021a037406380c301c2002c46188c510aa22cc2458003008611fc5d2856b09590436086812782ae05640a988a910a6000c78d8e0f00422d9c0a78bab0a46137c45740f1974a1e84078410d811603c2081c093024e09340374097841a3dea01dcbc301662ec404b845b08ca11845a78b9f01ba02fc05d8331050e0b4474c8bb7007609b45e340a9841e05da01dc0dd02ae05640a9865b0d3e1a0c47f88b10192000c485803b146a1114486409784d22e2c5e180b31762055c0aa815102a609b412e8265178e040c04b8227021a02a45a7823d04722df4037821300320db409d80c911f602dc470413b844e055c0aa813b174a122c47480b7121104ee734872b176e2e7c0c8813a8153055c0aa80a90e9a1d1c40b87cf16be112450d8bb7090e07e2086c0b31762055c0aa80dd018e2d3c054874d0e8e205c3e78b5f143604320fcce691749040e059815902a6040c06e80c301c21204461410384da2f1c0598bb102ae05640a98015115222ac26280c908fa22b4117848b1749025e1368bc704ca09745e180b3176205440fc8b7d096a160c05f80b9024e18a4037812f012e084c52b80190dca1314788807d028e040a314c15502a60c7403f81230d162d9c5e588df09c2189e50787d08b072f0c5d88157169e08a42a28903031e2c5c00c44b5978602cc0a980dd018603845a782290902266a0fcc26504ba09b40aa815102a607640378b47096a07e406e80c300162494214848283f3055c0aa81530172238447380c903f2120c47488f1085219740da869f11dd12d603f82d510590766107821302e9049e093868e821b2e947348bb6820f000c03180f081e71f2c01b40f1800a2cc2059c0f101e602cc1198239020e0374097815702aa05440ac815311c2229c17d8907011e01ba083c33702ae05540a98e0f120e041c06e88e0820f0cdc0ab815902a602c42c140b381e23d3c07880f3096a072417884751786041c12c81d9021a0b3405980e381ba213a059c33702ae05640a980e30166160e454803b0005038e0aa815102b2054c05c88b301c6) (q (ReplayFast.packedGroup 6 0x12c3a48737048e2e7c0078b7d0ade0cc40aa815914ee0efc01b8b0f008a2caa025c00f16fa1da422d8247173e026c02581c0801f3f3405380a50bc6116c0a08247173e110c0ab815902a6063c2a28bc30ad63a94008800f072222b42c488a8814b09cc0c5818f0149029e0a08ba509162f1c0538571031e0fd45a78429014a2df2214c0a702822e942458581178d0fd60a08ba509162f1c0538273090e3c52053c14107b22e92025c56f02ae05540ac85f1014e089c22d842902f60d54008800f0096229a052c15702aa0e840b489e101490e861138132837b101c1fa414f96ee11bc1b341418282053c01d80ce829f05041238b9f0662121c250803b07020e2c065872b045e084c00181bd00c62d9c3de814f0c4e06341898bab037200840e8843b1f0506f6117872b0426050c55281bd16c9050606e87190942091c5cf8b65048e2e7c1c08487169e110c0ab815502820e842b58bc308ca154a38cc24716ee2e7a313c15502a6137c31388008bc7055c0aa85538e32029a224c36913ee154c03e437b86da11844fa43418b520f9c211424d806e2c3a123c03b06f62e943d5834108b611845e183d901ba02fc12682470bc50d0601d87ab1e2a121c22487cf1c421eac06e837b174a0d041b6837100322edc0d583d88f97090409947ab969e0dec5d284630f961d2c3d5803b06820dc45db842b07b300245c5437b80760f6478a8b4f08c61f2c3a587ab06f50f6624383d9169e118c38c87ca87b312841ec4385870a01f240ac18f0fef06440c58b8a8fe709044c847cb88c61da23dfc2cf03991dee11e813284df11843bd41e183c209ba3ccc23d1e411dc627188468e37147427c41e383c61b6c17e818c8d830f0c38d46ab80de0ca40d781768bd7187c19b8e7684b736846d18cf71b5217946c8419d84b60672153c23100a50a7e0d586aa823b009408e408d803a050c046806f054e3b5a046c01d03be023403a41478c3a097c0a3826b053e0894320818c8937126c295c45908aa3aec4fb851f11b601f209fc55d1d7619fc29582f70bd61b02042c0850ee204fa265c4cb0d410e2e2b38e691d3239ac25e8525071601f234ac37f0d291e36010821e8f070bc40bd817905120c9a3b5c56f0a051d762d7866087f7050474240d589420fec1b240ab845211243e787471c7602ac7ea80d5031e1caa355c18906620e4c1d580170876000c032803f0d551d4e0ed81868ea31f443928f288e830c4418e81e88e670cd477a47219c5e1b341bf846f8a4a1c821d4c46f07511c9e3418f908e430d44752842f06c51c76294806d1eed10fe06e8019002610fc1cc419383260d0a2eec5a91ba5057e2ac849f02be177238dc3e70f7d18ce7ed863281773e0405d462581ba15643128f208e1f13b422b470b820a241c41d46e58792020a36cc223076a014a2dac5b516b91aee37f85ab0be907be188831d03dd1aae10480988d4b1b3471783870a4a0fbc03e468f86021c2a346c3150e150a5e2b38e4913b60a5c6ff8e2e8d1712841d0408792de1a340434505800227e2016c02d0a090e3e30a847508a90b861c78a12827f0b8409f442d899e0a643504087885a021a32ecd3d037e30e232dcda50bfe369a24bc61b092e1162320c2c705e601ba255c17b02f2087425583268c53169c0df83c90bfe135a205c40b17d20daa312c98f04d208e42f1c3450195173e218807c8b23050c065444f889e195a2c4c529094d161e29480ca8aa30d8c75243f587ea01f22a7c42f00a1049e093814e8a4718946ca846519890b562c78d9a810f080c04340fb88e60eb201ec03d0025010606e80b900820b5407d41059076127c0ae810504b1069e291852904b1068e0d181a700dd0b6616c812c8a9b18642d585ce871710bc1c583508a8f14941a8842f0741145628a845889eb185423883ac89730ccc7aa81b51e02124e1c4801688ef3a741124427897a129a202c52d00d210d40a7831505f6026478a84050a0e01f2211c4dd1c61107e2d085a31b7110161ec84351f7e10421fbc00907c7001463b43d981ba124c03e8385105212e21e3c5af03f90eb61d684548207089411084b7058e01ba016c02d02050eb60168740874f00b436c40f1805a03c21d0c02d0fe50d8e01685e286b300b43fb434b805a0e9a1a2c02d083d0cbe01683f6843f00b410f42dd805a0b72196c02d08ed0ca601688d8864f00b43934053805a014a192c02d08450c7e01683ac862f00b41a542a7805a0a9a185c02d065d086e016832c838f00b40e34183805a0c9a03ec02d00f901be016806e82c311841ac415f84e6062c33e8587052e190426386a4813b16a426e809c82bb09b4417415b86b6380a085c56f02ed03ae1f288a281b713741d1407b8b460e82035c241109d0176012883880ab168c40a40319c763f52017c3e90b4e204a016c3e3171a00b4017801d0d1d00b60168b10805f3a8c0af815b019a00c42a6854700a900b62a6854702c2056c194831702be00b406683e3006200bc03a81eb0cba01562538337000500be017806b00ba00b403d83e302b6057c065821b043200c432d80cd00aa15342a3832502c20ca4000830b0026109c0dc83890726153c2c88589094e1aec4b2884080f7056c0ae810a805b00b402a832502c20ca40af830b00260e4c1f181b8805b2ccc0af815b00ba0334194831707c6) (ReplayFast.packedGroup 6 0x108e21184950b9e0d421fec1d31d790ee60038c1c85c7037425542dd8b5a0ff416e836705c63aec25083b9087a39ac307433f879e0cfa307c60f0d1a202a344c251044117de11282c7044113960df8c3c87730b741fe85ad0bee17cc344868e870b139403e403980720cfa16ec3fd05ba16b41b383b709d60ee425f8384874f0e9c08d43df983e06fc63142dd87fa0b741b3843707020f7a374c00519111a262d6868907711b3e75781cd042217da365c3c30b951aa6120884c89031204752467b8b461c4a061c0c300e9130e3a684c2898f131c388415182a219ea23ec47d16e5115e06e845688fb0d9c75187e700ce16f2169c26d05a510fe230877481fb063c21f406381ba1f9c00c821300c606e4189828f01fa02e222bc0bf11b611f2169c79703e21aa210bc55908ae15941118439042d0a9631082250d9e1b2c2d588a083f30c4418e82a50e921b2c2d581f8821b1ba4169810c8f33122c41e477d8472285a3b4c3e70a8510fe1d4843e8ce711bc2aa40b38ab6156411e8223016602e2329c46106b9040e1348102851b118c26f8e5c842f188c22a88310ca60a34339821684ef156c2ac813304da09da373c6e704411d4e14786408e9b0a2414788308347068c0c446678ab20a2c14882208c87007c3d741998d06199a081c20f0ab20664081414f829e190a13bc6ff03fe0a0413b867a8e93188411286cf04460b4c143806e8e8f0554037823304ba198a201c40300f91cae0048cde898706dc0374401880201f2055cb77090e02aa040c4c307960202391c4dd09b102ae23280aa87f714941fd84148c1712945bb454b8a96182a390c4fd14d51c7e26f860a8e3b168c53542f585ea01d238cc3bf09fd18362cc860d0b251c3e3f08c74895f0f0c534833f08b60db425746518ca2195c2638f868def1a0c52789848cdf075433746e781e6089236bc00518e91b2630285948d17149438f4209840a082428b453584461e0c29a464396ee0e041fd868a84ef190c0a840d984ee0362044c5a90111053e1c0814e8d7b187441f434b8a3e0d2a2f3c7bb0bcd0ade2c282b68a8716a44f240698a5a01a225ac5670e4104ee218813a88730b3421c449b8c36126a185c4c50615085613480ce806f00dc2ac8798814f1e4c19a8003002a00847c1409f86a2029c04f86970a86085425a46a38a4a149c2fd46898a4a149c2f9467d886617ea325c6ff0ed91246292807d0922103a31ec00b0195189e26180ca8c4b130c25f80148c230374096453b80ee103429d460188c611422f8c2ff03d5178e18e81ea8b6b0e341a84579886e005a2a9c0091a79151637486c8862f0c5c76e453b87f201f2291c5270dad014e179805289eb002468344db80123442257c61114f2027a23bc4730c460eb20a3c14709d201f20e0c59f0fb504fe1c881c10992005208cc26d02ba127c08c813e830f1ee41358186827f188c33f4123866609b430e815d027e158a084c2690046050c257810908ee0aa4037875303b6084c03a410982460a8c0844235846a08ec03744cf89e23dcc52b82af1da2192c7ab86cb05fa16ac26d81f88957090423a80be892b16bc27683b688f30f244ea446f9dbe1f54285444f80de0ca40d68174832f15e40cb4185840e0be40c281ea8243048474d44498ad613d2034c333066a01a4208444184e207fa14cc4cf05321a8a16ac52305aa36fa21cc6bd0dcd087e3118269043d10a61148b5f032214ec40c42f780fa15042a183170c3e0bda211c3d100f90fd61b8872287b33df411e87830cc50f060c3883085ef126422c424d88e220aa123c3ef1d09087e110818781e6075a0acc59f1ecd055e33e867b05ee1bda079c2c7096e083c0794155847204320a9c025043d051e22c8141892a01f207bcfdb16bd03ce4c7806e816f185435e844e816b09ac76840af8c3e1c3a053cea5013e10e4196403b8b4618041e085c4806b156433e86430441003e0078035174a3aec01a8ba5001e00ec069852d089102961b48011031501b630f80fa801f00d45d2800f093a2ec201ac035161e003c5d88337000e383c5984035806a2e7c004800717162cc401d879b177a01b43c98baa80db05540ac83c501e625e2025c48f102100d601a8007166100d60368b0f0096003c5d8815502b202942ac856f08ae1e4c5be84d1175606fc1e485a30c7a00d2052c04b06aa0efc0078bb1075a187c7af879317962d9c3aa8baa80db001c51d8b3080cb156422a404b80962df4052800f176211cc01d833702aa05640a98009000e2e2c598819f0f4a3b140c3812d000601b403288b28097003c5d88471178611cc5a7845b02ae05540ac8229015e1d243a5874d0e6e1df47ea80a7176e0eac1c983bf049a029402540a7831e00ec3fb40a5801e2ec42388bc308e62d3c22d803b02ae05542b3856f176e2df411480af0e961df440a8fd480971f8c3448baa801f05045d2800f07b100ce2d48422801f05041238b9f0886003c5a780330076011678a80dd028e18942c3893d1d4900ce01d8033001e2d3c1238b9f08f20cc400181410886037405c80cf019603dc2c4871d026900ce0078b4f048e2e7c23d847908b6029c0a0844302ae05540ac8153016a02dc47488a711c214a42c48363026a10ec22082ff11ca23b41d38f130b6a00ca01bce7d04d208f4255400f814e012c3a387cf169a))) (q (q (ReplayFast.packedGroup 6 0x3af410583891cd615942f4859685b308e410e416999f605a401d815f893e057a0b4ccf902d20b646848d1b0d0a174c68842e58c4209a420142d9843e00ea10bc24108ea085a0b4c16919e90a8614d8807039105a615081690076340c67c87971a0a33dc2aa83c30fde1f243f68f4d05b2316475f8cfe85b30f94169c3fd0bbd0a862848cfa853b089c10e416982d233ea135c269085505a667a816919f1069e0038c5c82d3168c33c415788c213742d487b50f9e0dec3a8403b99da00ec28a415187ca00ca050c56b08f6090479e86a880770284305803a814714842004035806a0b4a050c0a3014200ec67c815119ba343468585a903223c2c71d85770265054601d861d0146055c0508cf902d2069c13585a909ba05740a8829b0dd62202135cd2b1a62118409982d3044e0b9468c41a7888633e467588430f7a339a0b4c0a302ae00ec0508cf919b605a42d484dd1e1638f471d8e4b13d604cc11382411c8e32a20b4c0350f49028e01d80a306ee13d2051c157014200ec67c879701460ddc0b486fd034d028e67c87970145069e1838d1482d3175469841238c3a048a0abc03b02ae13d424d8d0882af33ec01d8cf9061e0c82091c15d04da055a050ccf50142336c67c81690bb62dd42d185d3064210647858ca508b638ec4118e46806b12941368035024505a601d80a119f2176c34785a301473c2c71087ff095d028601d80a101463424671816909b50546099826d02a21af20b4cd1b19f205a468e80050d5a316a0b4c3c3032217fc314866f18561e8462d40a38146145208fc49f034d028e01d86190a4502860508d090bb6136a050c3250a29018671a8354807733b467c86f7007634cc2d48ce90e92028469780611a5206443ec8e3d0e52392c7ea8cab069a3484318877480c333e42d4806108ba3482030c56708ee32ac11483931d32116c3ec86330e521a040308168814333e469985a90ad6185c14e8d2109f6137422e80431a5232ac0c882e70fb2116c3948169044e028c050811f0cae0a6416c88ea80771bdc150803b0e9233e422f85290d621e942d484dd1c7a392c13586ef032202241df874d0bde1c9c652836d09162db41a746ef9952344c50d8d2684d71cfc39486ef02d209ac17346ef8b5238f472581910fee344a031c21300c51ac601d845f19f21d2437b82a10a52124c3588d31015632b2358c5a91c7a392c318c3810fc514a62b5871b0f4a022471182e688bf1d2415086f719f20e2c3d2845d85ce0ad622d8e98854300ec3a486f705420ad467c845d1a46346c68f85a90e7e0644393872906da3f5465384a109b5018e76a8f150a52018a22eccf90b461f64394852b069a2dd40c88009194a3f5468a434d8c4611cc7378711093213e215ac7490ad60ad400485471a210ad637b829d0e910a8667c82a107160ad426d856708ee3a6422d85a91c7a1fec6808ca30daa26f215ac38b069a136a150c38b0f4900ee37b874919f233ac3c1872b0b5233943d58ce71c7a1fec26e8e091cda1fe43418b6316c220dc26c863100761ac431782b50dde1bc422e845f0f2a0a823d5c5a90fc21c6e2b585468a870f942a1429d853a1c6c12647838f06338a37bcd031002336c3a48cf90662168c67e86f70fb2064439489d919ee30a400387aa8def188440585a31a0233f43f781910fea206c393836d06ce1bdc1f082531c0608841df8227069e116c07b480b8ad614542a3cb770702151c1b348018e920e2c28a434d88e23a6218fc34d063d1cae1c5872a860f16a418347fd80660f847a18fa88fb716a43ed47f789163ea23f1c369090e3ea23f0ccdf0fb7122c7d347bd8b521f4a3ddc3c31e991ee61e28f0c8f5f0f1429b47838c461e0a3d5ce0f18b11e960048d188f2f16a468247838a461caa3bcc3c51e091d263a48cf48eeb002468b474d801234523a4cced0bb61452361c6d30d851afe22d84d110810cbe19783688d1f00242ea8d148d1b187c29146798c3e3c222edc68519f109ae22d8822819f032c3de80ce83a7187413586e68313063c0c4818b03a6094c2ed463b829601d231ac227109d183e04186d5077e387c31a44b981c21202169c4a505a6048a1edc54907b5124e1c084a0818300fc3f34043866215ac12086a908f6030416583550086000a023c1b51cd612e479d849300ce011a109c7e704262dca250c7e716e61284109c213051206e2250cea31e2a3b542508062880b234c3fe8f58875f3b5420287e682bf186c19b827302be0ebc33f85630a421afc27c425984d22d4a0ffc23d0879069e12c811904da20ec0ff81a68bc73d643bc81688b9f0bdc3a380dd108916d65a3806e865f0cbc1b3452b8c46148e24e852a887b20c43c181c88613118418443b18aca0ec21f6c273085506f603e81bd07d90e461c8843c825f16d41ac4043808604ba246c61f08a905260a48076865f12341974515801233da262c0051909049e62c83e719f1033609380cc897f09ac30e84039e4203cc74541a7834e13e2200c6790c7619fa1f9c2f30bc60ac21dbc5ad076e0fc4200406580ca11cc10d834e86cb0fcc201406588e601941aa41d598f207546b24147898a12fc388414182820c5c0a3851506c9140621b8398897b083454b4081897e12f4040437d9c7627621a6c37d069a10bc74244ab9e32148c77744958a02030221ec38d00f9) (ReplayFast.packedGroup 6 0x383c05081911d8a36a4031c06301ba0db41af884e830b01ac046813903ca11c46db8db11b4206440c28cc907022b4c6d9832b085236d42b584ad077e0d52195c45b08ca184c12a4185811a05f4249406b80d6023409c81e51b2636446cb81910a7e1ca44ec818481c700d46d0406b81c601aa141c4d109be3d4401940e388c6038c20c813903ca0a0c3d08c3a8507026c01581410cea00ca071c1e508323682035c0e300d6023401a8d9080d7038c662808d027205f46c88d971b3a06446cb87a10666055406e84a11d8a01ac427836d06be366a0a1c4df1cbd038e071828302720cac22e82af00463a8c0a18c38865f29ac019432b811a04e422e80231d4636942d184f68507038c195828302710cae09c81e500560cac0a0803286570f1426f8e3881c707946c9813903ca038c0198023068d038e09c81e51992038c1a3801d1875038e073802b011a07940718edf0655038e0f280e300020d1a071c02b011a07940be80e300c60db44698db486571dfc6d881551c8e037431a43259476050215ac0231545050e0a18642850f089c52b41cf801236420c2c7a1186d023609c837f011902b661e87a11b45023609c80ad1da2295c1438023028609940a0808d1e36022c0e7818500e90a0e66387a11849073e04582af00463e2c1cb83950286270c282832b1d9505061578a570046050c0e782d11d9502b600480ac82570ad471f40ad82560a0c0f28033027205046d083311c1e3a6422d84490ace17ac30f80fb02820ce42578c3909ea36a42d38115045202b415ac74b1c790a0e00482b502560e2c6d1412b80120ad409c812b05060e241978d9485073644095c49b02560c9473583e102721e8436e82b50e6a3ecc61e412b83ca04e415a849b099e0cdc707803318720a0c1e2811506fe04ac32e81cb07ba24e2267c2b51b450a0e1bf828289370ad40f28daf064a3682238ca3b187511760f282ad0065105630286ba8763122c525438383be01ba1bfc62101ba180c3a381b7011e004a04fc5650726027a15ac1e5006604e41bf82b507050e7e1e28e5e856b0ab4004871d1b220cc42b382b487070e0c6c984b5070d0e0e1c3833307061674204876f06d62b4c6da848706da23021c1c3330aaa11bc6da8e0f01c50dfe0f2803306fe0e0c0f2803305d200241cf856708ba36421cfc1e5006600241d8813d08120e7a1d8c1e500660ba46c88331056b1bcc6d385a7056a3a0427f438383ca00cc1bf81e50706364c004838b1b410e0e09c81e500660e0c1c7c333070f00246d0438388c6383c33a8c3a86ff33241bf85670aca33142c786b886ff33241bf813d0012331a1bfcccf0b4e00241cf8cc6868f3a8c6d0431f86da06fc78343099cd60e2416bc7e70b7a2dca141ccc7064a332a09cc28303ca04e40198a57044e001427e834718f90a5e2d586190dfe0b5c25f4283852e002414180050b56079409c8033054a0abc52b862118f631dc1d8830885070024002817d03ca04e401981ed1da231dc63f83331cd639a41c5852511423c6c63a84150eee0f7c0e583c308660a0c50e43099eb61c0c31085ab17c6295c113831f1b520c246c8431f870e0e0c03e42a59ec613c426782af021a0a9214bc1e5042f001463c413980120a5a05bc139071e085c3548241016d0a5e002849b0a5631da0a0c61f17c6159c34a837f0b560c7c238846d052e05043038ecd0d9914262d586ff0cfa1aea27accc707163312050c62101421982060c3ab0726030226dc433082112fe37f86190b56151225cc71d1b2112be6d3838b1b31126e004849a80c7018c00144a58b461eea24dc73d03ca001463c849b18ed117e256845f04a9126e0f28720892b3d6c11144758f021a1a22fc45b0e3111762d1839e888b06fc1e78f0680d7055403544038012368a140cd3d05ba35120f2c009080616bc0fe81e51a7909de13b828088070794398440188b6111424a43fd89da187c73743ed83222762126c61f07a213b4126874306b20f1e29383b283cb00240f2437b879e308a1afc2270bc50796399835d078e07940be837b0ae60644002835f18ea1d741c08c81094202ac627435f878e0b7460f83cf06bd0dee1e385af066a001460f8c7d0ede39a41c58c81090e31d41e7857e86bf307c1aa8c7e81c7055412080e286bb0cd479a83e286ab06fc2ff859f09ad0c860028c8c83cb07946d18273878e1cf20f2c68d02a60f8a030c45b00c104d674482e6824f097411040d1837619a201dc4630f71004600884b8806700ec09a815f19f233ec25f8d050066034467b8cf9024e0f945028cfe826b0d5409a82731a0633e401d826903ca0632187c2690dcd079667b8d050ed2150c62c81e519fd0c1e134879a84e700ec10f8cfa834f063c7e64135826a00ec0b4c1030a8d04d667a81a706ba05a4187803b19f21e5c09a8797064228141838d2c826b1dcc1398135019e037465141a799b60d741878169007633e41af83ed034e1bfc2d585a30db61dcc65182730a25069e2d18321034d0d7e5028cf90b4615c4139818f08560c8478585191a490d76187803b01a233da187c169061e33d467c803b06aa0d746998cf909ba16a42aa8e310faa0d7c7d4435d8f2e122c2aa84511f761f542318fa9195a3c8c698435585ca00ea190c3e50f1e0d742228e30861f33dc2ed8cf48417137442341ab8356)) (q (ReplayFast.packedGroup 6 0x1fcc3e98db483fb098c6dc4151888a3132083c30703a604243c9806103b619ec083803309c207f433d81d302a1041e03081db02121e4c33d8033074a041c3e98f231be10c3e22e8c3883fb36ac6d388cd0fa60a6c3548da880e336ac4668da680c30424030866b03fa00cc33d807114d6364a030c1090f2600cc18381d30cf601841a98d9103a60c3c6c943539bba37946f387571bd1018633d81d306a613840a880611b4105463cc8db702a237321a9c67b074a37b43ac806182060182187cd990a863672084c10903b508ee2508df50b4a37ca0f0cdbd119a37020edc30f199608ec335830f0e2e3504556826903c2076c0c58235031e14f46df430f847619ac0fe830f00660d4c1318cc886a708ec0fe830f006619ac13187131b7213842f785871b690c3e031823a84c7108c535423b83a60d4c6d1879306a61d6c6d0830f006613ec1838dad09ba36ac6638da70dda0bac2f78d911b5228ec30b8c39022a15dc14d884d044a08ec13181290e1226021a9c1d306a50e966dc87851b9d0d4e187879306a600cc6d78dc3084e0c1c6de4353861e1e4c019830706a50dde6db8db9083e1e621a9c35308460ec46e681511ba90d4e6db8db90e261e62187cec50ac20c3a197c08b002508be7078c3c837310942cb40678b42373a01dc03b0a561734259403b9a82019c21485cd09660ccc0dc8d3f0b4e32c401d8c2f1c1e1cc201dc03b1a7506e62e684b3065e10a403381b9045e169c19983771a6e14d46578c6107d20e943dc80331e3630b2117c1b900ae169c19982e51a6e14d43dc851883730b9469c403f807e132424040678b9a12cc21483fb0b9a12cc1bb832f0c422a8c1c5838116ee151c1b3856b00ce0d4c11782950372031c18e86888853173419781e51a6a0dde2e682e5065f350419784290a2a12cc2da8377073600cc4218cb11a96117c1758d3a88bf32c42f78d470ad6117a1bbc7931a7d00d61bb8034865f04c425b839b0a2a12cc19785b580c612ca25bc5b5026309a45568f79096e04c410e45b5896607f469f45878c2e0c3a0fec1fd0aba0c3a2bfc45b0b7d15de72b87630d6d14d665784631a6d12ce0af8d3c884f138c46e42d3866e383a0b7c4610b7d057e6a28535084e057c0b78d3f096634ea0b7c15302dd057e0b785770a2a14d42138787066e0b4c6a48ec502bd0b4e69f83e51a9634ec19b8e0f185e0f144bc8f8d0f860b4c6a1457782de109c2b8c3371e690b4e3f682d285970b2c158454988b6134441543c184a60f02213c4271a8914666308e0f1859109e6a08519084e1e1a29fc5a708a108d611a89908a33146469f45358a6a3512213c5a707ca074c6a485430e8a352c5558cda808b09a40e980dd008a3c542c384268a6b146469f85a707ca001c6318a3b161630ba294c0dd01750d9601283650de905b622d88de82670cc479a409f8ace0e4c1d5809f0c1a1a642404123824604cc0ae869b0d2e05b2291c3351e351466003879318c50c5e23683168a2b352c2d28d448a270cd479a870a81070efc04141198c46127c08c84588a0b118c27fc5a30f710b5e16b836687f70e042958b7707f60d9a27acf1b187913c61e480888937137424d44e5878a022204ec4dd078a38b4795809c8227044c54944cf81ba3322257cfbb1b0d0da61f48f9680e30e041b48367154601c4033818d018e08ba250c5a90b4e37e224ec52b1b85126e1e28e5c892b0f1478686bf13f5124e2d1877888eb06fc69a4397872e34fa238c1ad02ed11761e28754833706740cd429985321a7434f81b1003110a663180051a6910962658594807f0ccc1c084ad045e000c21d803f1f05025e0bc809702f5108e2d385a91b9d0e5e2d48d4a872b0e6c2d4864e86ff1b5436541dd8786020a0cdc19b0b69068e03781dd03450d7e1e28ad68313382440286830dda0ae40c484871ed63d621aac56f0a8d097e1e2825e808f0ccc0238002868f11b4211432b8702029a104c2290849080618e8208832f187429a411f8402065a086c10d0dc502062a48080820b041408f432588621a2a12fc5a90dc104e6103875280d310d403440e38c3a097a01cc163007101161348044815b00e46a0408d8c421252035c0391a79018e1998ec48087383c61b403980120c9401c852b02720cdc0218e0f1871010e0468da503220a940f2811f1b5600cc19b817d0056010c6638155016e36a40318da4808736940c885d713b100e609c832b064a01ac0f28dbd1b460ccc071813915a60db403586ad1b8202346dd81910666039c01c8e0f187a168c27283c90e4e3c1c6df80431b2900e61b6806b02720ccc66580ad1c1e0e0408a8d95078a139401c432b868e0cac19281390a560cdc0c88e0f0c5230e21a3c32b064a04e40c8806b0c5202b2195c3250b4e01ac04681391b76369419b861f093a3f0422a84d108b6028477f839d1b2d0c9603581e51b5e0a0e2958da084ef137c2d18060830b137c030c0611c9d038e76280328143383c61f406b80120284046803503ca023405080e300d60cc46d2813304ee064411384751b4d0286035818501420a0c0f2813901360c9438e8032850704e40f28a3b0506390461c40a1814204e451d808d02fa0cac2498c2486570cac0be8139011a06441c0849315a618a4667432b811a05f42498ccc81430cc4046813902fa331c6d58da502aa) (ReplayFast.packedGroup 6 0x65a0e9c32902ed06f630c864a834f01146c8417f801230e46d48da302de36420b6c5a3187504260f3863a815b1bfc30c85ab1eb60a5c0bd40818f263682036cd95094a31ea035c5950f3e1662032c61f1cde139c239848d07fa0e4404081da808b011401c806500da15bc295855280cb011401c806503ca0274198806b1d8a00cc1a9810914d602b2084c03903ca34fa035c065001201ac022406586aa019205dc005077501961fb8045021202ec032410987ee0024080856f01f504062d18da081f70cc46d18da1030a03067628cf68177150408440a19852015467f40658ade05fa022c04500ca15bc0ff4065808a11cc42080650e2214740508f5f09f10286050802b008a14ac19880c08143019402284730e2211dc2b388410a3a13441c8834f077e027420f8f0b1c7627ec0e94065808a028407d80648143011440684731082188c05d816501420e12032c3d300ca1f72050c38d07a20d3a00dc599085a006a022c04502c60402022c0a1020201140d380091b5a36942d08f0b032238ec4ec87331871028600480a108f63a62050c045034e36b46d18da90b42163436a87d50142197411583aa8143159c2918e6302da33da022c1a708060404022841f1e1638ec19881a7014206444ec80c1801230e470783e2814336946d88dc909ba39043e280a118f90116060839307560de4022843b0fcd030619880c10005069e0d381bc83a736c41f68c3a837b0e0423e41a7896a05f40d341a987020d9c5bb84070a0e06f20d3c3311e360e0410983af16c906962fc85b08347001c63e418d9b42369c1b48c76820304042b78331047a000c0bd8041003e025a0c5c69306d5040604e8133013a0cc4762884314760d1c69f89fb079230ba04bc23d012e04020bfc17f072207420bfc3d1072215420b4c0071b59055e0bc8177044e06ec307414f8b420dfa09bc247065504c62898104819f19ac008406180c20042052c52b08ad02766318005002234d2046c2af011901161b182e100f90046022821f00210116022809d043e3502022c09d18c6001c0228131013a0b94067839710ca09a413080a5041e068c24382350546087411c8a1916b9033e04e8443008a0b941cb81311086278c04e8397014b21941348215041e3c54052823502ad011600381310b9a02741404011802202746314011813a053c6a9814f0262027400880cf15560e5c1348865026e011411a800702af355c6a88cb51aaa048626e85ee819f2034008c14f026209a40818865026e01140c5818d046a0044067409d843e027463d8007013a368c2c38121013a0b946d78157013a048438a816906660d7c27a415784d22ab4067809d02421c540b48dbf035636ec06e8f0b0412332a04ec15705ca02740b4817f034a0b040e984dd0b5209a417587d318aa1fcc64e41a58fb632120bfc09d024231e20abc09d18ee0274172817f190a05a40908c7902ae09aa0bfc121013a0b941a2816918f205fc33982ba813b001c0d2809d02d204c417281d303de36ac1348865026e08d40ab81a8834b027409081d31b6d02760038169024204c4172809d0eb636846d6826910ca04dc26e86e70316063411a8561031e36a4230839d18723c6c0d38032813b05a4090813105ca06940fe80330b0e02740ab846f03c2205c134886504c2068c4f882a30539027619985dd1ba6027478d8c4283fb17942c385dd14d506960b4812102620b946dc826910ca04dc556818b046a063c6da846103fa069466485111fa906961348865026e08d46da818b031e0ccc0d28f1b1b6210141b682d683fb00cc06784e10a96133a090c12118f60484098800705ba368a090c169026204840fe829e8583074c65042bb8b0e327a14fc29f03a6320a14fc26b087e0dc4134842b18f909ae1348865026e08d464041fd800e04820f7c1d31ba907861358dc88353074c6e8412185ca04c40b4826910ca04dc0c5818d046a063c16e8da908c236b42d68335034e33dc01382bb05821ca41f881671faa3e140dd8cc7024219720d3c0e709c2033c2a581e082d305a40f78c74834b09a443281a9034905a60b481a7000e31ea0d3c16903a607f400384fd05ca069a0fec00706ca0a7a0d3c7d90e5207f40198aa5034d07f631b8c930f3232520d2c1a503fa01ba14fc2c30fb21ca439981a787be069a0f7c00702d305a46d181d302d204c41728d91053e09a40818865026e062c11a818f03de1d6c6d68dab1b4236946d4808912821c9a0f7c2690316063c3998dad187216841ba416983de05a46ca41fd85460b620f7c1ef0e5e04c416e81691b2507be17281691b3d069e0d38166829f040c0a74131955a09a423581ef03fa04c21b2c1030dbd0d4e2d18d3e868f16846a54345872a193c2d28c90860f140400b42798b46364a131c4ed0e860f1c1a3423b8b5a158a07dc5570aba03ea0fec3451da9078606e8cc68043008475141db85ee02443f340678b3e019a030c2e500c107060e0827912f101561f28054831337846ef8de309162612084c4eb06c9041e01d8d5e80c3076c0848061020e1e843358793047600cc0e98dc31b7a36bc61e8dc109c606246df86a9053607820c4c7551c7a1fbc1e2881f0fea36540c484b51b75041e08480610f2600cc1838dc31b4636f42138dae80c304240ed8061020e19ac3c980330cf607f453584e104d2)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec19981211d8a0b5407140fb801205fc07d83f6825f00fc1188237044e026409e81bd02820e1c013812f0ce2328c2f68cc6825f0764004817109be04ba0a0c099027a009c0a083f6807f08c411b82270132012c01386af029e00fc10e822f1b8236fc6dd8dbd0bfe1a0c07b87ef08b60b543fa8a011d4908be3108267045d00fe0a7803f046e012c0138129199636bc6dd8c3d19f636f41e481150bfe00246d181210c120f744b5414f813204f4046c04b080500fe04c8ed100961abc1188237007e087417e808d0abe3c6a01fc0990096009c0028009007e36540a0814e82e334042328170845f1c043b641bd897e08640de41dd800a053e15e837b1e1904861c084ad07b6120204cc02d02421ccc0a7804b0242009c033809905aa1e4c071409980960484013800901320d720a7c121027f1e4c16e83f681db3c340768e4e8153012c3c986e8813315bc12383810f260954240813f099202a404c41218242053c0ee8da10f42085a0eec22f0242009c664804b03ba36ba0a7c22f0242012c6d780271992118c6dc8767187504860168243029e009c025812105aa0b9c0048dad0f421312121c1210096009c0a782d5045e090c6e98c47073e137c00480051a0a36b412ec0631909090e2d484dd0f6a1f4439288250fa6310a0a7c04b045e1c546e18dbf048630f40138ccb1b7e053c29b83bf000a27cc63d414f83763cfc15f814e8487009c02587af199508be0908d9f005a012c6ca802705aa0b9c6c9421389c233e20eec41f0ee506ce11887ac825b15a411881b302f10486016812100120d546d041218ade151c0968009004e1d6c090412f8bde36a2090ccc71b5a04846d4412d801215bc02585471b4500fe2b7804b004e0ad41908381007e0952095c47100dd012e004852b00963d7c1f1404b801200b42958da9001214ac67b80090a56009c663812f0a560024096804b0ade07740ed8101087a089c31183ad08b604140958212825f012c097812c83bb0024016852b1b520024096856f087a089c31183ad08b614ac0ee4213989203dc62541dd81de36b20b8ccfd01ee340a097c56f03b904b6013804b005a14ac0048c39198e36446d4846707c60f3c3c9834303b21e9a025cf61009615bc21e8231046e188c1d683371c1e0874483826501a61264097404b8e660cdc2958e0f004e097402580091b4233dc3b88dac80972d1c1178213025a012c121817084c306d43ce8f5484bb14ac0368d90846b0bcc10e417183ae072412e821d00de08d40b880930af20f5a121c25d0432113a025cb470a56198c0258231043a01bc11a817101260c1a11ac329091201ba117cb470456084e1558212845715a421e82310d5504be09783d506b10876037832908e1084e13281d6841f0aa4112420b836a1efc7aa40e3800a307c2df8c7481ab035419640bb81c602ea0fecf65108d07760da8f5507260b3c20b801683b7112430f8263015d07166988ec5193d069e0f383828183030463b40e3804a0ef2014c4ed01d1009e0148009004e14ac0d340b382ee0b3c20b8012805300a40048027066e383c10740298166009c2958337005200246d68c391b420f143aa80c107c502ce013852b012d028e1f383e91bb500f62a0851d0145009e013803c812f1e4c1fb4027847a009c39980dd016605ea020c00918ed009e19a8003004e0102036c00718e900f60168029012e107c2b4855b007a01140718dc31b5e36541e18e090eaa15543928cfb1dbe207403640e3847a1564111829b005215a402280e3038a0ab4105823d0ab2088411182f11a0a1df43d18667089d07166cd87231b3d038e11e822104460bc414d8029083e01146c98db51b7236c423086d51c7a13643fd84e10c5e33e4341877d01c5025e04b823d03b605ec0dd81c503fa36bc0ee8dbe83fb00f4014841f03fa13743e98dd1055a1f6c680881d1b5107f6014841f1b6a36dc23086d51e161fac31786830f9a36c20e2c029012e370c6dc85d51ba5070e12481c502f5025e04b80451b2a00a46cf84dd1b3600f426c829b047a05e40bd821d03860714144826500dd025e0228d92807b00a40228097083e15a40fe803d187a36bc6dd85d306be368a01ec41f007a0f0c1098c43042b1c346234213811205bc6e941fd9b26365461b818989e2367a071c23d01c636da014c02903121e340fe8742841f14ac1f142098b5e0ecc29384aa83fb07fc11e884b016507be0218c7483b300240804189801200a4022852b02020a0c33c8d90814b1c142a24029814a00a413981ee814b0114014823d005a0f642b4855b014a1abc2aa87c91dbe3764036cdbb1b5e368c2db822f00d90556004825a805307bc0c48f7d055608f452b8621044200b40aa80290f421e4c142806f03b207f420481df081507f601e8a6b1a0205bc614403d9b6a05bc61d4029847a0f647be82ab14ae05540fe802905ba02ea014c23d1d4600a422782430cce06c401e41fd847a295c396802d03fa0014640873302de307a0fec2ad042d07be11e83d914ae0024016804504b60dcc1f140e381c6113a0c4c1ef03120e6c022823d14ae09e45358cf483df01140e741e18f26364a0c4c189047a00b4052c045014906260f0877b008a0f642ac856d0ad208f4110825303121e4c13c4189808a1fbc40d87930311078602286d6831306246eb41db847a) (ReplayFast.packedGroup 6 0x5e19b81db003e0ccc6b18017066e076c00f87e880a30cdc6b3401f802e0ccc1fb4017802e00044f740178ac20cdc0ed8001066a077400b8323076a07a40f582af01be3b242b081dd066e076c19181e903d6007c1da800101f20244072832f0272214200bc56103ba0cdc0ed801703d201bc15181250db2012a00bc33100020cd41038093040a005c028843707ad077e0338cbf1aea36243008d7a838b32e46b28d631ac235ac0e28d6e83bb0be410741db8ab605e628180608207040c0bc41578ade055a0ecc0670f6e3dc20e7c0671db1071e0338450838b118c29f41c19c7606f60338f0a8367118c0d5c50f02b7019c2aa40fb80ce3932074cdff098e1a82057c269015d01060208c6500222d4c020826918c902be5a980108143019c73040418a560102001c003002206ac63240298c3e13b401480af0e86093423683b70411000e0d5861f04b2028463580e918ce07f400140e980ce09640d580a118d614ac634861f0ade11241d68c7108da0bdc1c68351077e10ec00b818f036a31bc0748c7302b61c9a074c2590356187c2b783ad08da0bdc1c68351077e0284635830d01d1000e12c81ab014231ac19b852b0006019c6348fad1e1a0db41b883c518de098407d40a180ce09640d580a10e6602bc633857f1839031e0b280c7088d06ae00d8039013905e60cf8178833705cc6b1419385ee123c0d9416985220a540bc40fb877230d2067c0071af5019e067801b00ce079401c8352810f2274043885a80cf019c20f40cf819e03ec033c0670f260b7416185a102d103ee2ce81930356004407d81a1033503ee0c981ab0b3a00440cf858113ae2d1c07d810302f208645a941ab8f26033e0c980cf0203087c03040cf8b3a102420f80cf0202161400384fc819f06ac067819b83c6066a0d9c61f062e11520c9c1b3032506e655d8cb8832f065c6b141b3836606e46b141b385ba06ca0dcc1970367168c6b241978f261fa20c9c59f1ad505460308d34820f006c6a5810715a60e046cf81b305ba041c36e8dc903221e84569836d032e0542083c1b9000a0b742958c99192a006c04e83331916064c083871b015629ac0e241b9800a0b743428c948367001464287a1188d065e002819105ba0f140cb831f15a5065e17684f6820f01142d1810719ae0b742cf8cd8820f168c19c8381020e14ac38d806705ba37d40558df6820f006c0838ad30139064e62b8045191506162d1864682ff001c6be4173803634f401c8dac82e316843cc416d9b0635f46bb86c118d905561c28496829f0c741068516824306fc09040d58ad603520a4cd73000e319a00ec01d0012025e04b8da0803b052401c861d029e05540b68009000a007463b416d8072073c0048c3909ca36b20aac33102aa383c1fb41558072002461c84f11b59053e1cd8009020a368a0a4c01b0aa505060ef8e36827f0db419f41078036353c02281068077011401d413d8bee0894069880902960ac200ec26d02ba17dc00e40df89f6007c279401d803a022c0a0813d01be04fa0a0c1e705e904fe158806f03be2d4209ec6030b220ac2097c4dd0425024603e80910a75049e2b2823a8153089c054411d817615b4194824b0439035612382550702035206dc5a901b503fe17c82c481df03fc03b82010be103b6194847103d5007e00f808b081a0522071cf0d0a9227ea05dc1b1048902a622d80ee814315bc0ed409f85a2012a04ccf1b19ed023678d8c5e8097007432640358462049a013c231050a088200dc099003616bc19a88270036009c04f808d025e00d43368cc519a205bc3998c24806b026400d85af006a04bc013804b05aa023404f80a10176162a050ce4f09a2047436b80ed01c50236013804b0036027c09780350d8e02a4012873303b900960128ea2806b027c050808d006a04be00d80990ade1b7a01ac01b000a002401a87930e6630840b78c8e81430024299409f827e006a01fc621014100d60048793190d006e01a812f006a15a404c803f013e06cc00d409f813200d401f804b004e011c04f84d502a903ee310852f1d1500fe2b480fb032e04b401f8f54825f08fc2c1401b9eaa06d42b481290372082c7a9879f012a006a094c569035e05dc10881b881f718840968b47015a028403740ad8ad206bc36486050996165a01fc569015a0aac0298329082a071a01ac02d004e012c01f856f090602645a3803505aa04a46d78db7199236d46d88d930d0604bc09e8a5719f203ec10b413d844e08c40b981930d3e16ec512412f8aaa114476f87d50a163682094c03f0ade009c02582d5006a02640b1812f027a168c156841919463344666812919a504f63578318825f0b546ca85b904f236746cd812f02530a1c07b40fb8ab6383c094816d022a0a644ba4035807e15bc02580fb006a0552097cd9b198a14c467a40fb89aa026201fc0990c4200fc0d9817b02f203ec052832881f712f411140a18556028201fc099046e08c401f821d014b0aac1328e8a814316ac052403f807e089c0258027025e102407d80a10fb21d3c09e8141199230ec2d98db4828315543ea818505aa07ea09ec1711945028607d812f081200fc11882370132009c117806f08e206ec01a8387027a15543e487d50142061438f85e1198902860508cf6827b310c6e58dc71b5204861e481c081f704bc20480270096)) (q (ReplayFast.packedGroup 6 0x19c27b407980ce108203bc0671f1901d603385ee80e7019c775406980ce3c3202fc0671c79016e0338e0880b3019c2e4405780ce1712029c0670b8d014603385ca809f019c35a404d80ce1762025c52b1b02001c2b88c648093000478d403d80ce1f6200fc0670ca5005e07d8eb8802b188c21e80a907590036632800b9c1e00062ad8331066e076c00b8163003600041898275036205a47a087b101761eb4197848310660a4c1d3887910c221cc44f81f7097606547c987888003156c00b801b066e076c1988001002a003408e81d30652087404a8053036a05ec15982490e820b4434f84831066013443c888510ea227c00582df03ea045c430400d802a157c00b801b066e076c1988333066a0b6c00f800d028a053417f82fb060600f478a804f0bf60714028403d98ca0cdc199855f066a25b406285890bf612a4260807f112e226443e885f0cbe0362006c015066e0ccc039804b007a005c00d833703b6005400f8c650ab6157c1988333066a015c069863d01963b543138177001a012423f805901be17ec03c807f1112223c19d889280b315841124057866a319418883330abe03c42fd805e8097005400f896d04ca034a01ec01700360cdc0ed8015003e31942b083330002157c19a803d01a60be417e82f100ae07cc2fa84330822147c025887b10e2016442e40578666157c19a85fb00ad00f600a862512da005c00d833703b631942b083330002157c19a862b094e147401e804b01be1a8c02bc07f10ee216402c886e80971b4408886fa807b2254438805b10b9007e045814b003e034c313804a802b000400a808b007a0424029c0170ab60ca410e809f02f500f600a808b002e156c000805300ae01d405f814b0079015e19a8333002a014c0458057002e006c19b81db066200ac0348077003e0c0417980d31daa124410d841b085e10cc7c58659036a039c0428d691ac60dc46b040859116215c446888310da080c28d808480ef156c00b833703b603b2029c08b0ab6005c0008e1d00ee02c417f803d8386087200ac01700360cdc0ed8333066a3194051801503e607b403f805110ee021c04883411ae100560518017066e15842ad833500a6030c08e81d3012a06d400a803d09e5030e2b083330abe0cd413887070cfe17ec2fa86a309b5025600b855b06521e2c10e401580a6028c00b801b066e076c2ad8001066a005408e8329043a05ec12482d1018500562b0855f04e21c1c33f83050bf6051400a40538146005c00d833703b631942ad855f0ac2000419a874101be087418a830105fe03fc138867f1daa128c0668111002a1bec2f9889510e2014c02d869710ba025475540cd866e0cd427940a38ac2157c05186ff019e037c06686d0819f028c37f80170666156c2af8335019e14242fd854d090a104416686a308820872051c017066e076c05140df8ab6005c19b81db0e8208d2066c55b002e0cdc0ed80cd0146033c3a082ff0439028e19a801b18ca0ccc05140cd866a0cdc0ed80170036319419980cd019e07cc02fc07f10de017c43b40cf8666157c19a86ff0a1217ec28f8410819b134419a833703b6156c00b801b0662158419981ed0e821bfc10e82710cfe121c0b680671005030e029810f0df501ce17e807301a60384315407386060bf4065404f8666000419a8411019a10d4217804e802b0ccc000833509460c942088435085e0054027c04f08a61842034c33300020cd417f806900e614b408d854f082102fe199833503e6022c00080750a5a103c2178b510cb102c619b81db0002022c0778e1c814707cc0f6807f10ee001c048c4131afd021e0ea8d8480ff01fc6bd83e91afd01fe1f583e71b0901e60f68333066a07cc63283311aea1c3c051887680a70cdc19888330906226a025c3370666000403b80d30a4a129a00bc56100a6088c113815d00960ccc03c8553066a005c019804b00ce00e419983350fb21ca40b581bb00fe0ddc6d0407f80ce137c4fd863907ed01e603c804a80a7012c0298079866e0ccc201405380960ccc0298553066a005c019804b00ce137c14d833703b60ccc004817300f236ac4668e3107ee369c1f0814100fd01e619a8337007213ec199826d003a21fc1f9818110f5014e0258335071d012e19a833703b60ccc0258c65019e0cd400b80330122012c19b81db18ca0cc4199814901be0a6c00383c300ce137c19b81db06660e8c71287c708b6118c3b08cbd022603d2025c091002e000403f804b0432014c19780c301ba0802029c323062a022c000814f040e0c9c03c80dd00ea27cc29683cb061602fa025c0e5012201fc18e83150116005c1988561000208840298183029e01e40db804b1e2a04ec1e5405380ce089c191831d062a022c02b833500660cdc0ed83310666156c000832f1f16012c26681bb00a6084470e8075056203741f0852d0862094420783990b9a1aec2b986c90c8a021c29a81df02d60f34409404b8116012c05885168187022c00080c280ff158407c822100fe0a2c144832e80ff0bc403f806f0592012a07cc08b00020b1c07c864105ea01ba07cc291051e0cba048c09101cb0cdc0ed8d6681bf0cdc0ed833302fd007e000801e81230cd400b803301220cdc0ed83330c6e358a048c067066a0cdc0ed8331066635d46bd815d1b12077c24586a9095d007e17c82fb00e9) (ReplayFast.packedGroup 6 0x1d940578051808614ac028800b18710146021852b1b22369432d802b079e01446b1801b1a7a19740c8808680a314ac0218d911b4e369432a82591a79013600a8d708087001c021815f009a006c0c380db18c901360ad87c9066e001c0268dcd1906383c3c98c4500aa36da026c0570086057c02680070036014402982591ad5014e02d8805037a1f940ad87b3089217fc029806d0afa019434183e51b6a1e4c640406d8ade0db40e883bf0d8a2752032c15906c1014e2ff81bd0fd61f940ad87c90036030c632868303b215f40c7836d02ae074408e83bf12f10136028806d1b320cdc7078c3702b61f2402a81e08087015c028833702c6027c0088187019201346cc8d9d0176367c02181530242364a026c05100ae027c0b1812b01ca00440de8e3b009a31042e08793199e3d7c032834c809b06f471d81630256061c008804d0162048446e8c4509a2014a058c153187617040328cc880a7188c22c8487078202c2026c05b100a06f43ff85ff0f26014c6238c3b188a1bb41f2804c80a717fc09081bf00a636e2072c163002203246e58d9b0256310c09087931b69032619b84491b32010c09085711b25027e04f80090185027e064809f024903266cc8d6b032201140188cce813f0cdc04f8d61032206f471d89d90085027e51d807701260484072409383220df40de40779862064402280311849015e0288d971b8a068c0ad87c9147630fc02a81331b6101460288057066e383c0d14057803e30fc028c051003e001c03b8c1f07861e4c61d405185a600d200fc057012613bc2688051079e007c410801b019a043469f401f80ae024c2778051079e007c03b80cd021a04040d08d3e812701441e7801f00ee33f4062810d08ce336c3e68ca280af0f3c049884080a304441e781cf079e0dc406486d300ae371c04f8051037606fc7aa8d4680af0324369837106da0f3c04f8051037e179c02b839b021d015e1e786d3013e015c2fe882b003e040421c85930c7e0722064c01f02b61f240648d011082134427780a91b6903261b8836d003e00ac30a882b09a202a408080c901ee13bc08740c98aca032411385cd007a1ca43eb827d02bd03de67e8cff01ee03ec01941019b6213bc67e409f8ff2016a00fc21f0012049c65c8115013e35a408d8101003e174208dc583027a089c29c409f8012087c1e7811b0c3e0ce429585b70f52049c39b8cb91c2611d401681311ada027c6b7400382a6000a08dc009023600241e786a70272056c02d803d00be073c03b80c50e721fe4394881f06de116c3888487027a04040df816702d601640398e1304f608b4332811e8203040469a413d805a087c0938d6d08ce32e209cc139043e35ba09cc6230e1609b424f813c825728ec008411b843e35c205dcd970dda366c05d868304a60ae44188487044e046c38840718a5601c46d641278a5600646b140db866e383c004815b0f9235ac61880db00aa3592092c0090fd1000e0038002823b35940a98d708237116c05f410f805a1124080810f1ac211240878009022f14ac6c8410f8202185408b852b1b42358c249810f1871045e00481010c2a359400384930082044e0058c3080a71b54029411188b60312087c00b000a0102086c1bd1c7606fc1e780c502d618b4039404f825e013a084c165088d03fe0e08ec2815702ac38d8d6c80f70f1476f87c90f820d6c03d408d8002023207ec569041502b619180ac807f0c4401f40fb866a049a07cc01b1ac903de0da85690b2e181410540f58e663592061c0c31ac100c601881bc81e30cf40de40ef86460c6c0e687b081db006c01c815e818711246b640b98ed6018205bc01b0065029633b8c648127116c034407d84ae186c5f1856f046e01bc0d7817704220a9c424807d02aa125c29084e709d20d2c0d2401f8e6e016a00cc019003e35ba00cc0191ace18dc0038d650f26319200cc0190c420ce41ab80b71ada027c6b483a9014a173a00fc01f0262359a00fc7cb003e35b200ccd71003235bc0ad87d50f9604c46b686f91acd00666b880e702e2359c19c83570c460b8c6b6809f1ad20374301801903920b2c05c40198c46037430182330472130c037801900260db404980c308b614a2072c7931ac9036e3c980d9808214ac4074035800e0102014c449007a1cec1528ced01b232e40528623021a00a46b2800718ca28ec6188e41079238542688e131a6a07e40dd856f006a04aa06cc62306620ff47378d6509a2001c7208c651c1e30c204fcd6302b63b7c2b98d6107ea09bc1b88cb91ace03f404f40959aca0f1406c8069011238e42318d7109be32e457a8cec808f02546b2804719720e2c2828d60812b02543528d60812b00ac1e780951cd20c2424381b8812b0f3c1ff836706da073a023c095008e34d204ac095096a358204acd65078a00ac2b9852b1ace03946b884dd0936036c04a845b0f8e35b432488350c2e1aa4120865705361b4c02740e58a56359c2cd80e51ada2bd41568cec81cb11840a18ee301c70a1c67640e188c213fa06fcd6701b335b4069c46100d1019e03380e2819f019c0b740cd80ce1252065c06706bd031603385be8187019c7d640bf80ce03da05dc067033102c60338a9e8153019c41240a380ce3eca04fc0670e4d025603381608123019c177408b80ce0d22043c06709ad021603387d280ff))) (q (q (ReplayFast.packedGroup 6 0x195405080c500e61924361400d800600a40308d63005234f4001802900c2003461c8da30336007c2728d91008a331c19884dd000a0614060400d801a000c01480611ac500a601a8da1005236442b7803700060cc46d18277013100de0018c39006a36846d180291b2215bc198801b1ac609dc67b8ec507920adc0c64029800600d419c803704b6039c19c8028806f000c01a8da10036358c6d18419198e067c12740358736007a014c035009233da00fc0971b42358c00f800300c21ccc014856d006b000c6d18d911872033c6d44029800605e200fc0030172358a00cc01f070e0ce40be800903360bac00c401f80160e1c00d817d0012364469e819b18720ad400f84dd030a00ca00ccd91001e3682009c003017100460d48ea2801f006400d800f0022004c658803919aa016c26e8725015201246124013802600640088af500520024002825d02e500a600c80110092003c26e805b0e4a02a400480051872018c60f40138032003c008801b0092004c69d8c3700720622009c01b0026006c0708c2f00720852009cd47188600e41e280128033000c00c8cc5006a358200cc00f0022006465c858719a2163c014870d19a900a6001858719a201840ce8e8d016a295c5a3806f19a6089c09480bf1999006600180490032018404a8c308033012411e8a57047a00641e281031861006601680138112034c6e9400f8006332c00780351acd003e0018d951b5e004400d8d410072370c001801b1a82012461e83c51766003c0518e3900d2073c28684d3083a12c43ef8e93021a11a2008c00300220064009801f004e36546d78d671b7a006c6a0805b00721c946e188a304be03ac1f48c3d1b461e8463d4027803e006400980271aca03e469f8cc91b2600e402d815b1b721d7c3ea812f089a112c0428db504821aa414d8400804f00640098011004e18dc38e8da6804f009c00c8013003e1c7400984df005218dc0cd845d001a30e2014c8dd1b21009e00c801309be007c0088d6b1ac223746b1809518621e84052401f804e00660018061003200dc66540198022006401f8ca3199e137c46e801e8023000c008802900c215bc00c803f199609dc651403f800600d601b80608033000c00c806080530044013c013004e35940228cc8804f005431b80270e3a358a013c045003f1c7466340158006332c0228d66802702dc67640118006004400a80131ace359431b8cec8027000c00a80110026054400c8037194618dc6654015800600440098151002a359400cc0371991005600180110026054400c8015097233d200cc003199600dc6b34015802a331c6b18cf71e46137c0428da8802b000c0a8871d19da00dc65140138006058c03080331ace32e46b28d6109be00640ad808b1ac5004600d80330026002400d80111a7a34ec69f80cb185d00460be80390022066c6d0830f1b2100460ad87d500b61c9400a80110316041a00ac0031b2a36bc61e825f0939004e001801b006600240ad800d0f4200446d7827f1b290046002871d18f10036002800b18ed000e0068009000614ac63b8005001b000c10f80d8800714ac006801b0aa60034004800b0a56003400d865d0006364422480451b5203fc66340038a56002c61c8003021a36a2001c52b001630e41e7800300ce3682001c6150a56002c61c800301f601fc6d2400d801a002c10f8003002211246b68d350b36004c10f800d1a6a002c618859b002211246b680150dca35c200ac00b043e30c41e4800d1a6a166c00884491ada187c71c80ff09a239bc65c40139aca0474041805c8023002c10f852b003e358a006c0030f26043c005800d01fa0414056400d801a087c3c9810f1ada002c008856f01de08dc009806f01ae0e340c9804c802715bc10f8d6d000600fc0264011843e000c3c9810f001a35947af800b1866188c013823d046e069c009806f007e00446b840138f26043c04781ad01ae004c084813b1e89003610f80030f26043c6b28f5f001614ac2c1800d002a188c013803f168e16ac03781ad01ae05d40a386cf07f20e6200ac21f1ae230cc008cd61043e03343aa8c26801b15bc21e4003806a075c41880f30082000c076811900520032001c0030b62188c0088be3001b000c0288d6500a60102001c0410012000c021800c8007000c6b880410022007c61884490ace11dc025801508ea32e407f815e8007000c020403580a2015401a8041043e1ccc00f4055843e01446b28041006a014e6b0801f0d820032028c009008100d60208009008201440af8449043e35b4008856708ee0cdc65c80ff0b36383c01a4051802215a40288449025a10f411b826500de01f40d780e900d605da028c0110ad2014421e823704ca08aa028c02d002215a40ff8623036a031c059401f9ac2007c6184043800e010610f852b1b4e066c6b186a7003634f408c8dab13d238ec311804104a602f4002848718ee116400584d10cba0a840384041823214ac6b1801b1a7a066c3538dab1b4e016c73689e91c761bb40eb88310536089c03886b309a21b544208da908b6112408b816b0b8601a2008c52b00860104224865b1b4e36946d480111ac6006c02289e91a7a331c71d8574802311242958da9030e36ac34189e903b21f940c7857d06da0144008812b1872197423c808080a3042c06881d08083010c29580510082) (ReplayFast.packedGroup 5 0x4002802118fa01fc60f4021803e00340128019802a006400540158042000c00a816300c2004401c8d9f0016364c004805f001a392c3fe4021800600540b1806100221b5c001801502c601840088001186e00841ff8e6b0126365a011c00302c601840088e6b07120ffc1f7869101ba029a00ac015071600860018020802b000c00a800b02c60184008800518fa1e4c15a8db10066002438e800c802b0054001816300c200440c883a101e10056001816300c200440c88045000200f4394801513b2309200ac00302c601840088191007203c4113805b1cda002c11480151baa3744002856b0c2e2644426865119060a6c36982b50f26013a00ac00302c601840088001032203c4114803d0e52007c006801501aa276462140158006058c0308011003e00340c880f10452089c02d8e6d002a008c111829b0e36000c005816300c2004401c8dcb1ba636d426e86b6804715642a340158006058c0308011003a000c0b1806100220114005803905ba00540118ccd1b9236c426e80750e36371a011c00302c601840498010802b000c000816300c230fc03b871b1885002e001816300c2002c00a802318f6000461e803d0e760ad43c98cfb1c2a36ba005c003004631ec0008c3d1b2a007c0068003037a38840658daf027e1e42000c0030002002a00fc003003d000600180010043003400fc16300c200240084001800600040b18061002201143d086910006007c00087a102c601840088039004631f46428191006232042b58021026a31e2011c00302c601840028010803f0e2c000400b82c6018400580108003000c0b1806100220004005c00b0e790006000873300310006001816300c200440158001000a07ba00ec00900190066001816300c2004400f801d004e001463c80231d46006200ec4630356000c231809b02c601840088039003e00340e380911b6e36c400e8122803f000c19c816300c2004401c800f08c613fc1758c47000a0ba4005808c802300a4008800d003e358409987e88053000c0088d67003e35840ad87c91aca1fc451d82b5186233b41e480788023000c01482dd1aca359c0088c310b3613c46b880a10e3a038a014c0031ace004461880471ad235ac2ff81630396166c00f8d610702182450881c108f2059c6b2857b01aa04dc0f88a308023007c6b080031ace056c3e480111ad600a440e8cec80531e84632802f01e900460148011197100a600180ab1acd007e00180291aca007c6188d67055a01246764029803e1ccc618401f82c611d400f83cf00b600f405081cf0ff21ca402c816704f6047a00fc02b00060f3c2cd80df0c2e000c6b380cf079e)) (q (ReplayFast.packedGroup 3 0x96400d81970017003c12c800f0036002c002802d1ada00440678c3080230014007801b005a35b40ad87d50666002c78d873319da17846b2400f8006002c00283390002054404e879300c61e8469f80b7185e0f14146800e8017000c005400580060014005c0011a82006c12c8d66800b00140008d3b003609646b0400580060004005856f0ad6054404e80051a8e01146a28cb1002e121c1b5801c8017151c006800b0036004400987e88023004c005801b0f260ad46b2827719d9002e0018547001a0004004c00902a10016001800100760542000c01f001a006400a800b000206cc0114001800600540b180610022) (ReplayFast.packedGroup 1 0x300160034000800900360964005800d000a003c6b2815b000e01ec0898c64801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28353 : (runProg 6 (evenMask 217) (s28353,get4 s28353 0) p28353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h73 h75 h85 h89 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s28353 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),Z5423,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2017,Z6652,Z2017,Z2017⟩,(R u54 Z2852 54)⟩,⟨⟨Z357,Z4512,Z357,Z357⟩,⟨(R u32 Z1430 32),Z5723,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2185 u110 110),(R (R Z7115 u21 21) u85 85),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3052⟩,⟨⟨Z658,Z4935,Z658,Z658⟩,⟨(R u96 Z1607 96),Z5922,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),(R (R Z7431 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3250⟩,⟨⟨(R u3 Z953 3),Z5186,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u68 Z1848 68),Z6372,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7602,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5486,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u48 Z2039 48),Z6892,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨Z475,Z4716,Z475,Z475⟩,⟨(R (R Z1487 u21 21) u25 25),Z5764,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u75 Z2233 75),Z7172,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3101⟩,⟨⟨Z702,Z5064,Z702,Z702⟩,⟨(R u96 Z1651 96),Z6080,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z7472,(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1019,Z5253,Z1019,Z1019⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6454 u21 21) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u54 (R u49 Z2686 49) 54),(R (R Z7652 u21 21) u85 85),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3618⟩⟩,⟨⟨⟨Z281,Z3878,Z281,Z281⟩,⟨(R u89 Z1343 89),Z5541,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u112 Z2076 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2986⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4775,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1533 32),Z5813,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z7220,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3146⟩,⟨⟨(R Z749 u11 11),Z5101,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6148,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R (R Z7505 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3395⟩,⟨⟨(R Z1116 u21 21),Z5287,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u54 Z1927 54),(R (R Z6480 u21 21) u85 85),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2750 54),(R (R Z7671 u21 21) u85 85),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3661⟩⟩,⟨⟨⟨Z320,Z4096,Z320,Z320⟩,⟨(R u75 Z1394 75),Z5628,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2144,Z7082,Z2144,Z2144⟩,Z3009⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4904,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1575 32),Z5853,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2314,Z7403,Z2314,Z2314⟩,Z3181⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5145,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6293,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2518 113),(R (R Z7568 u21 21) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3446⟩,⟨⟨Z1191,Z5373,Z1191,Z1191⟩,⟨Z1977,Z6572,Z1977,Z1977⟩,⟨Z2815,Z7745,Z2815,Z2815⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3824,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1235 96),Z5455,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6670,Z2021,Z2021⟩,(R Z2887 u118 118)⟩,⟨⟨(R Z379 u4 4),Z4560,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1444 96),Z5738,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2201,Z7130,Z2201,Z2201⟩,Z3066⟩,⟨⟨(R Z665 u73 73),Z5036,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1629 32),Z5951,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),Z7446,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3259⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5197,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u68 Z1854 68),Z6392,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,Z7610,Z2670,Z2670⟩,Z3514⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3862,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1327,Z5499,Z1327,Z1327⟩,⟨(R u48 Z2047 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2959⟩,⟨⟨(R Z482 u9 9),Z4734,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u89 Z1504 89),Z5784,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2242,Z7196,Z2242,Z2242⟩,Z3108⟩,⟨⟨Z718,Z5068,Z718,Z718⟩,⟨(R u96 Z1655 96),Z6102,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z7477,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3328⟩,⟨⟨Z1024,Z5261,Z1024,Z1024⟩,⟨Z1900,(R (R Z6460 u21 21) u85 85),Z1900,Z1900⟩,⟨(R u49 Z2698 49),(R (R Z7657 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3635⟩⟩,⟨⟨⟨Z289,Z3882,Z289,Z289⟩,⟨Z1350,Z5562,Z1350,Z1350⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7003,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2990⟩,⟨⟨(R u75 Z557 75),Z4799,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1547 96),Z5819,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R (R Z7230 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3153⟩,⟨⟨Z765,Z5107,Z765,Z765⟩,⟨Z1752,Z6162,Z1752,Z1752⟩,⟨(R u112 Z2481 112),(R (R Z7510 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3415⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5303,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u54 Z1934 54),(R (R Z6488 u21 21) u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R Z2757 u50 50) 54),(R (R Z7677 u21 21) u85 85),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3668⟩⟩,⟨⟨⟨Z335,Z4172,Z335,Z335⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5649,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2159,Z7098,Z2159,Z2159⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z621,Z4915,Z621,Z621⟩,⟨(R u32 Z1579 32),Z5863,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2334,Z7409,Z2334,Z2334⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5160,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6302 u21 21) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2552 113),(R (R Z7572 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3454⟩,⟨⟨(R Z1195 u85 85),Z5388,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1993,Z6600,Z1993,Z1993⟩,⟨Z2823,Z7768,Z2823,Z2823⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3832,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1242 96),Z5469,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,Z6698,Z2025,Z2025⟩,(R u113 Z2921 113)⟩,⟨⟨(R u68 Z386 68),Z4620,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1451 96),Z5745,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,Z7148,Z2223,Z2223⟩,Z3075⟩,⟨⟨(R Z670 u73 73),Z5056,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1643 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z7454,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3264⟩,⟨⟨Z993,Z5217,Z993,Z993⟩,⟨(R u68 Z1859 68),Z6414,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2674,(R (R Z7643 u21 21) u85 85),Z2674,Z2674⟩,Z3564⟩⟩,⟨⟨⟨Z263,Z3868,Z263,Z263⟩,⟨(R u89 Z1335 89),Z5503,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2061 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z497,Z4748,Z497,Z497⟩,⟨(R Z1516 u85 85),Z5794,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2253 48),(R (R Z7203 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3126 u57 57)⟩,⟨⟨(R Z723 u110 110),Z5072,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6121 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2457 48),Z7487,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3337⟩,⟨⟨(R u68 Z1029 68),Z5265,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1907,(R (R Z6465 u21 21) u85 85),Z1907,Z1907⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7661 u21 21) u85 85),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3644⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3886,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1359,Z5582,Z1359,Z1359⟩,⟨Z2115,Z7046,Z2115,Z2115⟩,Z2994⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4854,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1557 96),Z5833,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R (R Z7235 u21 21) u85 85),Z2295,Z2295⟩,Z3157⟩,⟨⟨Z777,Z5127,Z777,Z777⟩,⟨(R Z1761 u66 66),Z6196,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2485 112),Z7531,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3432⟩,⟨⟨(R Z1147 u118 118),Z5308,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1951,Z6536,Z1951,Z1951⟩,⟨Z2795,(R (R Z7685 u21 21) u85 85),Z2795,Z2795⟩,Z3701⟩⟩,⟨⟨⟨Z342,Z4236,Z342,Z342⟩,⟨(R u75 Z1405 75),Z5698,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2170,Z7104,Z2170,Z2170⟩,Z3032⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4920,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5869,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,Z7416,Z2340,Z2340⟩,Z3224⟩,⟨⟨Z924,Z5167,Z924,Z924⟩,⟨Z1821,Z6320,Z1821,Z1821⟩,⟨(R Z2574 u118 118),(R (R Z7577 u21 21) u85 85),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3464⟩,⟨⟨Z1199,Z5395,Z1199,Z1199⟩,⟨Z2006,Z6608,Z2006,Z2006⟩,⟨Z2833,Z7795,Z2833,Z2833⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3849,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u89 Z1281 89),Z5478,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2029,Z6710,Z2029,Z2029⟩,(R u113 Z2930 113)⟩,⟨⟨Z403,Z4648,Z403,Z403⟩,⟨(R u96 Z1458 96),Z5757,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2228 75),Z7157,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3086⟩,⟨⟨Z678,Z5060,Z678,Z678⟩,⟨(R u96 Z1647 96),Z6068,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),Z7460,(R u48 Z2410 48),(R u48 Z2410 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z1015 u4 4),Z5236,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1865,Z6440,Z1865,Z1865⟩,⟨(R Z2678 u115 115),(R (R Z7648 u21 21) u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3873,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1339 89),Z5507,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2070 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2979⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4760,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1522 32),Z5807,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),(R (R Z7215 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3133⟩,⟨⟨(R Z745 u11 11),Z5093,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1712,Z6132,Z1712,Z1712⟩,⟨(R u48 Z2465 48),Z7493,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3378⟩,⟨⟨Z1037,Z5277,Z1037,Z1037⟩,⟨Z1920,(R (R Z6470 u21 21) u85 85),Z1920,Z1920⟩,⟨(R u54 Z2743 54),(R (R Z7666 u21 21) u85 85),(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3654⟩⟩,⟨⟨⟨Z308,Z4020,Z308,Z308⟩,⟨(R Z1385 u11 11),Z5603,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2135 u73 73),(R (R Z7070 u21 21) u85 85),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z2998⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4879,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1561 96),Z5837,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2310,Z7289,Z2310,Z2310⟩,(R u54 Z3166 54)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5141,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z6212,Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z7539,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3437⟩,⟨⟨Z1173,Z5336,Z1173,Z1173⟩,⟨(R Z1972 u110 110),Z6556,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2808 u51 51),Z7734,(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3708⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4396,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),Z5707,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2177,(R (R Z7110 u21 21) u85 85),Z2177,Z2177⟩,(R Z3046 u115 115)⟩,⟨⟨Z647,Z4926,Z647,Z647⟩,⟨(R u96 Z1603 96),Z5883,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2345 u110 110),(R (R Z7426 u21 21) u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3234⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5179,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1843 u4 4),Z6340,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2647,Z7594,Z2647,Z2647⟩,Z3489⟩,⟨⟨(R u32 Z1209 32),Z5414,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2013,Z6628,Z2013,Z2013⟩,⟨(R Z2838 u115 115),Z7829,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3820,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1221 32),Z5427,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z6660,Z2018,Z2018⟩,Z2865⟩,⟨⟨(R Z375 u4 4),Z4516,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1431 32),Z5727,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2187 u110 110),(R (R Z7116 u21 21) u85 85),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3054⟩,⟨⟨Z659,Z4984,Z659,Z659⟩,⟨(R u96 Z1608 96),Z5930,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),(R (R Z7432 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3251⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5188,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1850,Z6376,Z1850,Z1850⟩,⟨(R (R Z2652 u50 50) u51 51),Z7605,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3859,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5487,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u48 Z2041 48),Z6894,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z478,Z4720,Z478,Z478⟩,⟨(R u89 Z1498 89),Z5765,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u75 Z2234 75),(R (R Z7190 u21 21) u85 85),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3103⟩,⟨⟨Z703,Z5065,Z703,Z703⟩,⟨(R u96 Z1652 96),Z6092,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z7473,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3318⟩,⟨⟨(R u68 Z1021 68),Z5258,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6456 u21 21) u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u54 (R u49 Z2687 49) 54),(R (R Z7653 u21 21) u85 85),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3619⟩⟩,⟨⟨⟨Z282,Z3879,Z282,Z282⟩,⟨Z1347,Z5551,Z1347,Z1347⟩,⟨Z2083,(R (R Z6979 u21 21) u85 85),Z2083,Z2083⟩,Z2987⟩,⟨⟨(R u75 Z544 75),Z4777,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1534 32),Z5814,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),Z7224,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3147⟩,⟨⟨(R u75 Z761 75),Z5103,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6156,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R (R Z7506 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3397⟩,⟨⟨Z1133,Z5288,Z1133,Z1133⟩,⟨(R u54 Z1930 54),(R (R Z6481 u21 21) u85 85),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 Z2754 54),(R (R Z7672 u21 21) u85 85),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3663⟩⟩,⟨⟨⟨Z328,Z4100,Z328,Z328⟩,⟨(R u89 Z1397 89),Z5643,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2145,(R (R Z7083 u21 21) u85 85),Z2145,Z2145⟩,Z3018⟩,⟨⟨(R u68 Z605 68),Z4910,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1576 32),Z5858,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2315,Z7404,Z2315,Z2315⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨Z883,Z5146,Z883,Z883⟩,⟨Z1796,Z6295,Z1796,Z1796⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R Z7569 u21 21) u85 85),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3447⟩,⟨⟨Z1192,Z5374,Z1192,Z1192⟩,⟨Z1980,Z6580,Z1980,Z1980⟩,⟨Z2817,Z7746,Z2817,Z2817⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3829,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1236 96),Z5459,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2022,Z6672,Z2022,Z2022⟩,(R Z2888 u118 118)⟩,⟨⟨(R u68 Z380 68),Z4576,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1445 96),Z5739,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,Z7136,Z2203,Z2203⟩,Z3067⟩,⟨⟨(R Z666 u73 73),Z5044,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1631 32),Z6032,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2402 48),Z7447,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3260⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5203,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1856,(R (R Z6401 u21 21) u85 85),Z1856,Z1856⟩,⟨Z2671,Z7611,Z2671,Z2671⟩,Z3515⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R Z1329 u25 25),Z5500,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2048 48),Z6939,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2962⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4744,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1505 89),Z5785,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2243 48),Z7200,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3109⟩,⟨⟨(R Z719 u110 110),Z5069,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1656 96),Z6112,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z7478,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3331⟩,⟨⟨(R u68 Z1025 68),Z5262,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1901,(R (R Z6461 u21 21) u85 85),Z1901,Z1901⟩,⟨(R u113 Z2718 113),(R (R Z7658 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3637⟩⟩,⟨⟨⟨Z293,Z3883,Z293,Z293⟩,⟨Z1351,Z5563,Z1351,Z1351⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7007,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z2991⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4805,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1548 96),Z5824,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R (R Z7231 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3154⟩,⟨⟨(R u75 Z767 75),Z5110,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1755,Z6166,Z1755,Z1755⟩,⟨(R u112 Z2482 112),(R (R Z7511 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3417⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5304,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u54 Z1936 54),(R (R Z6489 u21 21) u85 85),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 (R Z2759 u50 50) 54),(R (R Z7682 u21 21) u85 85),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3670⟩⟩,⟨⟨⟨Z336,Z4212,Z336,Z336⟩,⟨(R u89 Z1401 89),Z5652,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2162,Z7099,Z2162,Z2162⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z622,Z4916,Z622,Z622⟩,⟨(R u32 Z1580 32),Z5864,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2335,Z7410,Z2335,Z2335⟩,Z3211⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5161,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6304 u21 21) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2556 113),(R (R Z7574 u21 21) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3456⟩,⟨⟨(R Z1196 u85 85),Z5389,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1996,Z6602,Z1996,Z1996⟩,⟨Z2827,Z7769,Z2827,Z2827⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3842,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1244 96),Z5473,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2026,Z6700,Z2026,Z2026⟩,(R u113 Z2924 113)⟩,⟨⟨(R u68 Z391 68),Z4624,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1452 96),Z5746,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2224 75),Z7150,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3077⟩,⟨⟨Z671,Z5057,Z671,Z671⟩,⟨(R u96 Z1644 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),Z7455,(R u48 Z2407 48),(R u48 Z2407 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1002,Z5221,Z1002,Z1002⟩,⟨(R u68 Z1860 68),Z6424,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2675 u115 115),(R (R Z7644 u21 21) u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3572⟩⟩,⟨⟨⟨Z267,Z3869,Z267,Z267⟩,⟨(R u89 Z1336 89),Z5504,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2064 112),Z6961,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z498,Z4751,Z498,Z498⟩,⟨Z1519,Z5798,Z1519,Z1519⟩,⟨(R u48 Z2254 48),Z7205,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3127 u57 57)⟩,⟨⟨Z738,Z5077,Z738,Z738⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6122 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2458 48),Z7488,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3339⟩,⟨⟨Z1030,Z5266,Z1030,Z1030⟩,⟨Z1911,(R (R Z6467 u21 21) u85 85),Z1911,Z1911⟩,⟨(R u54 Z2736 54),(R (R Z7663 u21 21) u85 85),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3649⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3976,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1360,Z5583,Z1360,Z1360⟩,⟨Z2121,Z7050,Z2121,Z2121⟩,Z2995⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4868,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1558 96),Z5834,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2303,(R (R Z7236 u21 21) u85 85),Z2303,Z2303⟩,Z3158⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5133,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1762 u66 66),Z6200,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z7532,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3433⟩,⟨⟨Z1148,Z5309,Z1148,Z1148⟩,⟨Z1957,Z6540,Z1957,Z1957⟩,⟨Z2796,(R (R Z7686 u21 21) u85 85),Z2796,Z2796⟩,Z3703⟩⟩,⟨⟨⟨Z346,Z4288,Z346,Z346⟩,⟨(R u75 Z1406 75),Z5702,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2171,Z7105,Z2171,Z2171⟩,Z3035⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4921,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5870,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2342 u110 110),Z7422,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3228⟩,⟨⟨Z927,Z5173,Z927,Z927⟩,⟨Z1824,Z6324,Z1824,Z1824⟩,⟨Z2628,Z7588,Z2628,Z2628⟩,Z3465⟩,⟨⟨(R Z1200 u85 85),Z5408,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2007,Z6616,Z2007,Z2007⟩,⟨(R Z2834 u115 115),Z7799,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3852,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u89 Z1293 89),Z5479,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2030,Z6712,Z2030,Z2030⟩,(R u113 Z2933 113)⟩,⟨⟨Z459,Z4656,Z459,Z459⟩,⟨Z1466,Z5758,Z1466,Z1466⟩,⟨Z2229,Z7169,Z2229,Z2229⟩,Z3087⟩,⟨⟨Z679,Z5061,Z679,Z679⟩,⟨(R u96 Z1648 96),Z6072,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z7468,(R u48 Z2411 48),(R u48 Z2411 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1016,Z5240,Z1016,Z1016⟩,⟨Z1871,Z6444,Z1871,Z1871⟩,⟨(R Z2679 u115 115),(R (R Z7649 u21 21) u85 85),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3615⟩⟩,⟨⟨⟨Z275,Z3874,Z275,Z275⟩,⟨(R u89 Z1340 89),Z5508,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2071 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2983⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4763,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1523 32),Z5809,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z7217,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3140⟩,⟨⟨(R Z746 u11 11),Z5097,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1723,Z6134,Z1723,Z1723⟩,⟨(R u48 Z2466 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3380⟩,⟨⟨Z1095,Z5280,Z1095,Z1095⟩,⟨Z1922,(R (R Z6472 u21 21) u85 85),Z1922,Z1922⟩,⟨(R u54 Z2744 54),(R (R Z7667 u21 21) u85 85),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3656⟩⟩,⟨⟨⟨Z309,Z4024,Z309,Z309⟩,⟨(R u89 Z1388 89),Z5608,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2136,Z7075,Z2136,Z2136⟩,Z2999⟩,⟨⟨(R Z591 u4 4),Z4899,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1572,Z5848,Z1572,Z1572⟩,⟨Z2311,(R (R Z7399 u21 21) u85 85),Z2311,Z2311⟩,(R u54 Z3167 54)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5142,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1772 3),Z6218,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u113 Z2509 113),Z7545,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3439⟩,⟨⟨Z1180,Z5337,Z1180,Z1180⟩,⟨(R (R Z1974 u110 110) u118 118),Z6560,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2809 u51 51),Z7737,(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3710⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4404,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1424 32),Z5712,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2182,(R (R Z7111 u21 21) u85 85),Z2182,Z2182⟩,(R Z3047 u115 115)⟩,⟨⟨Z652,Z4930,Z652,Z652⟩,⟨(R u96 Z1604 96),Z5887,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2346 u110 110),(R (R Z7427 u21 21) u85 85),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3235⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5183,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1844 u4 4),Z6344,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2648,Z7597,Z2648,Z2648⟩,Z3491⟩,⟨⟨(R u32 Z1212 32),Z5416,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2014,Z6632,Z2014,Z2014⟩,(R Z2839 u115 115),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3821,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1229 96),Z5430,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2019,Z6664,Z2019,Z2019⟩,Z2873⟩,⟨⟨Z377,Z4528,Z377,Z377⟩,⟨(R u32 Z1432 32),Z5733,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2188 u110 110),(R (R Z7117 u21 21) u85 85),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3055⟩,⟨⟨Z660,Z5007,Z660,Z660⟩,⟨Z1624,Z5942,Z1624,Z1624⟩,⟨(R u48 Z2360 48),(R (R Z7433 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3252⟩,⟨⟨Z967,Z5189,Z967,Z967⟩,⟨(R u68 Z1851 68),Z6380,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,Z7608,Z2668,Z2668⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5491,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u48 Z2044 48),(R (R Z6905 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2946⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4732,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1499 89),Z5779,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u75 Z2235 75),Z7193,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3104⟩,⟨⟨Z705,Z5066,Z705,Z705⟩,⟨(R u96 Z1653 96),Z6096,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z7475,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3322⟩,⟨⟨Z1022,Z5259,Z1022,Z1022⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6457 u21 21) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2692 49),(R (R Z7654 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3620⟩⟩,⟨⟨⟨Z283,Z3880,Z283,Z283⟩,⟨Z1348,Z5555,Z1348,Z1348⟩,⟨Z2084,(R (R Z6980 u21 21) u85 85),Z2084,Z2084⟩,Z2988⟩,⟨⟨(R u75 Z545 75),Z4778,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1535 32),Z5815,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R (R Z7228 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3151⟩,⟨⟨(R u75 Z762 75),Z5104,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1749,Z6158,Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R (R Z7508 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3399⟩,⟨⟨Z1138,Z5293,Z1138,Z1138⟩,⟨Z1931,(R (R Z6484 u21 21) u85 85),Z1931,Z1931⟩,⟨(R u54 (R Z2755 u50 50) 54),(R (R Z7674 u21 21) u85 85),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3665⟩⟩,⟨⟨⟨Z329,Z4124,Z329,Z329⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5647,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2146,(R (R Z7095 u21 21) u85 85),Z2146,Z2146⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R u68 Z611 68),Z4912,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1577 32),Z5859,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,Z7405,Z2332,Z2332⟩,(R Z3206 u118 118)⟩,⟨⟨Z894,Z5147,Z894,Z894⟩,⟨(R Z1812 u115 115),Z6300,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2550 113),(R (R Z7570 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3451⟩,⟨⟨Z1193,Z5381,Z1193,Z1193⟩,⟨Z1989,Z6596,Z1989,Z1989⟩,⟨Z2821,Z7747,Z2821,Z2821⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3830,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1238 96),Z5462,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2023,Z6692,Z2023,Z2023⟩,(R Z2890 u118 118)⟩,⟨⟨Z382,Z4588,Z382,Z382⟩,⟨(R u96 Z1446 96),Z5743,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,Z7138,Z2217,Z2217⟩,Z3073⟩,⟨⟨(R Z667 u73 73),Z5048,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1636 32),Z6036,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z7452,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3261⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5211,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u68 Z1857 68),(R (R Z6402 u21 21) u85 85),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,Z7615,Z2672,Z2672⟩,Z3528⟩⟩,⟨⟨⟨Z261,Z3864,Z261,Z261⟩,⟨(R Z1330 u25 25),Z5501,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2050 48),Z6946,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2965⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4745,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1508,Z5788,Z1508,Z1508⟩,⟨(R u48 Z2248 48),Z7201,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3115⟩,⟨⟨(R Z720 u110 110),Z5070,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1657 96),Z6118,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z7485,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3333⟩,⟨⟨(R u68 Z1027 68),Z5263,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1905,(R (R Z6462 u21 21) u85 85),Z1905,Z1905⟩,⟨(R u113 Z2719 113),(R (R Z7659 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3639⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3884,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1352,Z5564,Z1352,Z1352⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7015,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2992⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4817,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1549 96),Z5828,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),(R (R Z7232 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3155⟩,⟨⟨(R u75 Z769 75),Z5116,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1759,Z6168,Z1759,Z1759⟩,⟨(R u112 Z2483 112),Z7528,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3418⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5305,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1941 54),(R (R Z6490 u21 21) u85 85),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2787,(R (R Z7683 u21 21) u85 85),Z2787,Z2787⟩,Z3688⟩⟩,⟨⟨⟨Z340,Z4216,Z340,Z340⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5658,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2164,Z7100,Z2164,Z2164⟩,Z3028⟩,⟨⟨Z628,Z4917,Z628,Z628⟩,⟨(R u32 Z1581 32),Z5865,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,(R (R Z7411 u21 21) u85 85),Z2338,Z2338⟩,Z3222⟩,⟨⟨Z920,Z5163,Z920,Z920⟩,⟨Z1818,Z6312,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z7575 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3460⟩,⟨⟨(R Z1197 u85 85),Z5393,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2002,Z6604,Z2002,Z2002⟩,⟨Z2828,Z7775,Z2828,Z2828⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3847,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1245 96),Z5476,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2027,Z6704,Z2027,Z2027⟩,(R u113 Z2927 113)⟩,⟨⟨(R u68 Z392 68),Z4632,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1456 96),Z5748,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,Z7151,Z2226,Z2226⟩,Z3078⟩,⟨⟨Z676,Z5058,Z676,Z676⟩,⟨(R u96 Z1645 96),Z6062,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z7458,(R u48 Z2408 48),(R u48 Z2408 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z1010 u4 4),Z5224,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1863 68),Z6428,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2676 u115 115),(R (R Z7645 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3870,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 Z1337 89),Z5505,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2065 112),Z6962,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z501,Z4754,Z501,Z501⟩,⟨(R u32 Z1520 32),Z5803,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z7206,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3130 u57 57)⟩,⟨⟨Z739,Z5083,Z739,Z739⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6124 u21 21) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z7489 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3341⟩,⟨⟨(R u68 Z1031 68),Z5267,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1912,(R (R Z6468 u21 21) u85 85),Z1912,Z1912⟩,⟨(R u54 Z2738 54),(R (R Z7664 u21 21) u85 85),(R u54 Z2738 54),(R u54 Z2738 54)⟩,Z3652⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3984,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5585,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R Z2133 u73 73),Z7051,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z2996⟩,⟨⟨Z565,Z4875,Z565,Z565⟩,⟨(R u96 Z1559 96),Z5835,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2305,(R (R Z7237 u21 21) u85 85),Z2305,Z2305⟩,(R u54 Z3163 54)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5139,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1763 u66 66),Z6202,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7536,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3434⟩,⟨⟨Z1167,Z5312,Z1167,Z1167⟩,⟨Z1963,Z6544,Z1963,Z1963⟩,⟨Z2797,(R (R Z7687 u21 21) u85 85),Z2797,Z2797⟩,Z3704⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4344,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1413,Z5703,Z1413,Z1413⟩,⟨Z2172,(R (R Z7108 u21 21) u85 85),Z2172,Z2172⟩,Z3037⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4922,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z5871,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2343 u110 110),(R (R Z7424 u21 21) u85 85),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3229⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5175,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1839,Z6328,Z1839,Z1839⟩,⟨Z2645,Z7589,Z2645,Z2645⟩,Z3467⟩,⟨⟨(R u32 Z1203 32),Z5412,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2009,Z6620,Z2009,Z2009⟩,⟨(R Z2835 u115 115),Z7802,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5480,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2035 48),Z6888,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z471,Z4660,Z471,Z471⟩,⟨Z1476,Z5759,Z1476,Z1476⟩,⟨(R u75 Z2230 75),Z7170,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3099⟩,⟨⟨Z695,Z5062,Z695,Z695⟩,⟨(R u96 Z1649 96),Z6074,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),Z7470,(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1017,Z5242,Z1017,Z1017⟩,⟨Z1879,Z6446,Z1879,Z1879⟩,⟨Z2681,(R (R Z7650 u21 21) u85 85),Z2681,Z2681⟩,Z3616⟩⟩,⟨⟨⟨Z276,Z3875,Z276,Z276⟩,⟨(R u89 Z1341 89),Z5537,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2073 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2984⟩,⟨⟨(R Z508 u73 73),Z4769,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1531 32),Z5811,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),Z7218,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3141⟩,⟨⟨(R Z747 u11 11),Z5098,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6138,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2467 48),(R (R Z7503 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3393⟩,⟨⟨(R u54 Z1113 54),Z5281,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1923,(R (R Z6477 u21 21) u85 85),Z1923,Z1923⟩,⟨(R u54 Z2748 54),(R (R Z7669 u21 21) u85 85),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3658⟩⟩,⟨⟨⟨Z310,Z4032,Z310,Z310⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5621,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2139,Z7078,Z2139,Z2139⟩,Z3005⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4900,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1573 32),Z5849,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2312,Z7401,Z2312,Z2312⟩,(R u54 Z3175 54)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5143,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u3 Z1774 3),Z6224,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2515 113),Z7551,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3441⟩,⟨⟨Z1181,Z5348,Z1181,Z1181⟩,⟨(R (R Z1975 u110 110) u118 118),Z6564,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z2810 u51 51),Z7740,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3756⟩⟩,⟨⟨⟨Z353,Z4484,Z353,Z353⟩,⟨(R u32 Z1425 32),Z5720,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2183 u110 110),(R (R Z7112 u21 21) u85 85),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3049 u115 115)⟩,⟨⟨Z653,Z4932,Z653,Z653⟩,⟨(R u96 Z1605 96),(R (R Z5906 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),(R (R Z7428 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3236⟩,⟨⟨Z936,Z5184,Z936,Z936⟩,⟨Z1845,(R (R Z6353 u21 21) u85 85),Z1845,Z1845⟩,⟨(R (R Z2649 u50 50) u51 51),Z7598,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3493⟩,⟨⟨(R u32 Z1215 32),Z5417,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2015,Z6644,Z2015,Z2015⟩,Z2840,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3823,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1232 96),Z5453,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2020,Z6668,Z2020,Z2020⟩,Z2885⟩,⟨⟨(R Z378 u4 4),Z4536,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1440 96),Z5734,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,Z7128,Z2189,Z2189⟩,Z3056⟩,⟨⟨Z664,Z5028,Z664,Z664⟩,⟨(R u32 Z1628 32),Z5946,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),Z7444,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3255⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5192,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1852,Z6388,Z1852,Z1852⟩,⟨Z2669,Z7609,Z2669,Z2669⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3861,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1307,Z5492,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z6933,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2958⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4733,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1502,Z5781,Z1502,Z1502⟩,⟨Z2236,Z7195,Z2236,Z2236⟩,Z3105⟩,⟨⟨Z714,Z5067,Z714,Z714⟩,⟨(R u96 Z1654 96),Z6098,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z7476,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3324⟩,⟨⟨(R u68 Z1023 68),Z5260,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1899,(R (R Z6458 u21 21) u85 85),Z1899,Z1899⟩,⟨(R u49 Z2693 49),(R (R Z7656 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3632⟩⟩,⟨⟨⟨Z288,Z3881,Z288,Z288⟩,⟨Z1349,Z5561,Z1349,Z1349⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6981 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2989⟩,⟨⟨(R u75 Z548 75),Z4779,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1546 96),Z5816,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R (R Z7229 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3152⟩,⟨⟨(R u75 Z763 75),Z5106,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1750,Z6160,Z1750,Z1750⟩,⟨(R u112 Z2476 112),(R (R Z7509 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3412⟩,⟨⟨(R Z1142 u85 85),Z5298,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u54 Z1932 54),(R (R Z6485 u21 21) u85 85),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 (R Z2756 u50 50) 54),(R (R Z7675 u21 21) u85 85),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3666⟩⟩,⟨⟨⟨Z330,Z4148,Z330,Z330⟩,⟨(R u89 Z1399 89),Z5648,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2156,Z7097,Z2156,Z2156⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z618,Z4914,Z618,Z618⟩,⟨(R u32 Z1578 32),Z5862,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,Z7408,Z2333,Z2333⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5152,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6301 u21 21) u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2551 113),(R (R Z7571 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3452⟩,⟨⟨Z1194,Z5386,Z1194,Z1194⟩,⟨Z1990,Z6598,Z1990,Z1990⟩,⟨Z2822,Z7765,Z2822,Z2822⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3831,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1241 96),Z5464,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2024,Z6696,Z2024,Z2024⟩,(R Z2892 u118 118)⟩,⟨⟨(R u68 Z385 68),Z4592,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1450 96),Z5744,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2219 75),Z7142,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3074⟩,⟨⟨(R Z669 u73 73),Z5053,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1642 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),Z7453,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3262⟩,⟨⟨Z989,Z5213,Z989,Z989⟩,⟨Z1858,(R (R Z6404 u21 21) u85 85),Z1858,Z1858⟩,⟨Z2673,Z7617,Z2673,Z2673⟩,Z3536⟩⟩,⟨⟨⟨Z262,Z3866,Z262,Z262⟩,⟨Z1333,Z5502,Z1333,Z1333⟩,⟨(R u112 Z2058 112),(R (R Z6947 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨(R Z485 u2 2),Z4746,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u89 Z1511 89),Z5792,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2249 48),Z7202,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3121⟩,⟨⟨(R Z721 u110 110),Z5071,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1658 96),Z6120,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),Z7486,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3335⟩,⟨⟨Z1028,Z5264,Z1028,Z1028⟩,⟨Z1906,(R (R Z6464 u21 21) u85 85),Z1906,Z1906⟩,⟨(R u113 Z2724 113),(R (R Z7660 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3641⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3885,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1353,Z5581,Z1353,Z1353⟩,⟨Z2110,(R (R Z7041 u21 21) u85 85),Z2110,Z2110⟩,Z2993⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4821,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1556 96),Z5832,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),(R (R Z7234 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3156⟩,⟨⟨Z774,Z5122,Z774,Z774⟩,⟨(R Z1760 u66 66),(R (R Z6185 u21 21) u85 85),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2484 112),Z7530,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3420⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5306,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u54 Z1943 54),(R (R Z6492 u21 21) u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2789,(R (R Z7684 u21 21) u85 85),Z2789,Z2789⟩,Z3697⟩⟩,⟨⟨⟨Z341,Z4224,Z341,Z341⟩,⟨(R u75 Z1403 75),Z5679,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2166,Z7101,Z2166,Z2166⟩,Z3031⟩,⟨⟨Z634,Z4918,Z634,Z634⟩,⟨(R u32 Z1582 32),Z5866,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,Z7415,Z2339,Z2339⟩,Z3223⟩,⟨⟨Z922,Z5164,Z922,Z922⟩,⟨Z1820,Z6316,Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R (R Z7576 u21 21) u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3462⟩,⟨⟨(R Z1198 u85 85),Z5394,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2004,Z6606,Z2004,Z2004⟩,⟨Z2829,Z7781,Z2829,Z2829⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3848,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1247 96),Z5477,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2028,Z6708,Z2028,Z2028⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R u68 Z398 68),Z4640,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u96 Z1457 96),Z5749,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2227,Z7155,Z2227,Z2227⟩,Z3080⟩,⟨⟨Z677,Z5059,Z677,Z677⟩,⟨(R u96 Z1646 96),Z6064,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),Z7459,(R u48 Z2409 48),(R u48 Z2409 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z1014 u4 4),Z5230,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u68 Z1864 68),Z6436,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2677 u115 115),(R (R Z7646 u21 21) u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3871,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 Z1338 89),Z5506,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2067 112),(R (R Z6972 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2978⟩,⟨⟨Z504,Z4757,Z504,Z504⟩,⟨(R u32 Z1521 32),Z5805,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z7212,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3131 u57 57)⟩,⟨⟨Z740,Z5091,Z740,Z740⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6130,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2462 48),Z7491,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3375⟩,⟨⟨(R u68 Z1034 68),Z5272,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1918,(R (R Z6469 u21 21) u85 85),Z1918,Z1918⟩,⟨(R u54 Z2742 54),(R (R Z7665 u21 21) u85 85),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3653⟩⟩,⟨⟨⟨Z300,Z4012,Z300,Z300⟩,⟨(R (R Z1383 u11 11) u25 25),Z5586,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R Z2134 u73 73),Z7052,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z2997⟩,⟨⟨(R Z588 u11 11),Z4878,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1560 96),Z5836,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2308,Z7271,Z2308,Z2308⟩,Z3165⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5140,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z6208,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z7538,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3436⟩,⟨⟨(R Z1172 u21 21),Z5323,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6548,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2807,Z7733,Z2807,Z2807⟩,Z3706⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4392,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z5704,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2176,(R (R Z7109 u21 21) u85 85),Z2176,Z2176⟩,Z3044⟩,⟨⟨Z646,Z4924,Z646,Z646⟩,⟨(R u96 Z1602 96),Z5872,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2344 u110 110),(R (R Z7425 u21 21) u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3233⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5178,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1840 u4 4),Z6336,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2646,Z7590,Z2646,Z2646⟩,Z3488⟩,⟨⟨(R u32 Z1206 32),Z5413,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z6624,Z2010,Z2010⟩,⟨(R Z2836 u115 115),Z7816,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z3855,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5484,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2038 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 Z2936 113)⟩,⟨⟨Z472,Z4664,Z472,Z472⟩,⟨Z1482,Z5760,Z1482,Z1482⟩,⟨(R u75 Z2231 75),Z7171,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3100⟩,⟨⟨Z697,Z5063,Z697,Z697⟩,⟨(R u96 Z1650 96),Z6076,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z7471,(R u112 Z2429 112),(R u112 Z2429 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u68 Z1018 68),Z5247,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1892 u33 33),(R (R Z6453 u21 21) u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u54 (R u49 Z2682 49) 54),(R (R Z7651 u21 21) u85 85),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3617⟩⟩,⟨⟨⟨Z277,Z3877,Z277,Z277⟩,⟨(R u89 Z1342 89),Z5540,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2074 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2985⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4773,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1532 32),Z5812,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),Z7219,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3145⟩,⟨⟨Z748,Z5100,Z748,Z748⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6142,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R (R Z7504 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3394⟩,⟨⟨(R u54 Z1114 54),Z5283,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1924,(R (R Z6478 u21 21) u85 85),Z1924,Z1924⟩,⟨(R u54 Z2749 54),(R (R Z7670 u21 21) u85 85),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3660⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4092,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u89 Z1390 89),Z5624,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2142,Z7081,Z2142,Z2142⟩,Z3006⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4903,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1574 32),Z5852,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2313,Z7402,Z2313,Z2313⟩,(R u54 Z3176 54)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5144,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u3 Z1783 3),Z6228,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u113 Z2516 113),Z7563,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3445⟩,⟨⟨Z1184,Z5368,Z1184,Z1184⟩,⟨(R (R Z1976 u110 110) u118 118),Z6568,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2813 u51 51),Z7742,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3758⟩⟩,⟨⟨⟨Z356,Z4496,Z356,Z356⟩,⟨(R u32 Z1426 32),Z5721,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2184 u110 110),(R (R Z7114 u21 21) u85 85),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R Z3051 u115 115)⟩,⟨⟨Z654,Z4934,Z654,Z654⟩,⟨(R u96 Z1606 96),Z5914,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R (R Z7430 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3248⟩,⟨⟨Z941,Z5185,Z941,Z941⟩,⟨Z1847,(R (R Z6356 u21 21) u85 85),Z1847,Z1847⟩,⟨(R (R Z2650 u50 50) u51 51),Z7601,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3495⟩,⟨⟨(R u32 Z1218 32),Z5422,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,Z6648,Z2016,Z2016⟩,(R u54 Z2841 54),Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28353 ok28353)
