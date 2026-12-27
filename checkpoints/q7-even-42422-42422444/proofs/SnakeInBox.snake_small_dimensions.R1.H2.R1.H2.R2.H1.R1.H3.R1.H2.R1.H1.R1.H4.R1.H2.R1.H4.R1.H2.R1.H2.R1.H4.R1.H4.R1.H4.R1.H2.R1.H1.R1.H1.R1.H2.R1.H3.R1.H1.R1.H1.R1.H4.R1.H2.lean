import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s22847 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9297996769550045495326) (lf 90117) (lf 90117)) (node (lf 168229171806259) (lf 945863684692525124) (lf 168229171806259) (lf 168229171806259)) (node (lf 16443416773) (lf 13557252122) (lf 16443416773) (lf 16443416773)) (lf 2105593)) (node (node (lf 113811198713999) (lf 9372026952319524274228) (lf 113811198713999) (lf 113811198713999)) (node (lf 16845873339) (lf 111060069826572) (lf 16845873339) (lf 16845873339)) (node (lf 14832853197) (lf 1126034058402234406) (lf 14832853197) (lf 14832853197)) (lf 3277107)) (node (node (lf 51129237069837) (lf 9372081028500401651824) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105521) (lf 7305604285601620901902) (lf 2105521) (lf 2105521)) (node (lf 1108013067185733798) (lf 137454524383336) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3187075)) (node (node (lf 31338833174565) (lf 2105366) (lf 31338833174565) (lf 31338833174565)) (node (lf 121509793849485) (lf 1044919782924828694) (lf 121509793849485) (lf 121509793849485)) (lf 9298276040562678857908) (lf 9372026936926361485336))) (node (node (node (lf 13490135175) (lf 9372026940224896368670) (lf 13490135175) (lf 13490135175)) (node (lf 12416622757) (lf 137452242346054) (lf 12416622757) (lf 12416622757)) (node (lf 1108007568621101254) (lf 91270471270436) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3514795)) (node (node (lf 14026940557) (lf 8043744286519220420662) (lf 14026940557) (lf 14026940557)) (node (lf 8389107765) (lf 909818393589497868) (lf 8389107765) (lf 8389107765)) (node (lf 14967070879) (lf 1107996570953891890) (lf 14967070879) (lf 14967070879)) (lf 3342661)) (node (node (lf 86441664369572614550798350) (lf 1157540562351046668) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125908377247941) (lf 7305658328797149446158) (lf 125908377247941) (lf 125908377247941)) (node (lf 8855486620552901755048) (lf 16779231350) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 981891931754414110)) (node (node (lf 15637881001) (lf 1157540563290570778) (lf 15637881001) (lf 15637881001)) (node (lf 999913480378728646) (lf 1107983372787269654) (lf 999913480378728646) (lf 999913480378728646)) (lf 135805189939383) (lf 8043591149838238384156))) (node (node (node (lf 42332338626565) (lf 8855364989270316662824) (lf 42332338626565) (lf 42332338626565)) (node (lf 135801968418983) (lf 1108000967859552338) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 9076689887159191650340) (lf 14564368537) (lf 14564368537)) (lf 3408153)) (node (node (lf 1252047977422454807) (lf 9298140900131284402234) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341883) (lf 107761535320076) (lf 8523341883) (lf 8523341883)) (node (lf 2105567) (lf 13557596228) (lf 2105567) (lf 2105567)) (lf 3424597)) (node (node (lf 1319057) (lf 1157532865903755278) (lf 1319057) (lf 1319057)) (node (lf 8486466157489772093634) (lf 1125997772907364366) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13577380161131920359472) (lf 7600770206279531741200)) (node (node (lf 1433647) (lf 801732003941990438) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 135253487173654) (lf 14027448465) (lf 14027448465)) (lf 9445854497302006923448) (lf 9298140883638609985564))) (node (node (node (lf 1171471) (lf 8855337970971087274030) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 141304023400566) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 909835987520634918) (lf 120410684874907) (lf 120410684874907)) (lf 3178789)) (node (node (lf 32437673615371) (lf 9372081008709192351820) (lf 32437673615371) (lf 32437673615371)) (node (lf 516145) (lf 135249326424076) (lf 516145) (lf 516145)) (node (lf 1892547) (lf 127556637229126) (lf 1892547) (lf 1892547)) (lf 3441009)) (node (node (lf 1324087980348211239) (lf 137449759162382) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399365) (lf 1098989369283215374) (lf 14027399365) (lf 14027399365)) (lf 68727597867093) (lf 6715317487938654404632)) (node (node (lf 3288670225) (lf 141304022745126) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954113218) (lf 7748371185964799000602) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1153060609204125884) (lf 6863008537417445982238)))) (node (node (node (node (lf 2483134469) (lf 9371864810638310735902) (lf 2483134469) (lf 2483134469)) (node (lf 133053122248883) (lf 137452108128324) (lf 133053122248883) (lf 133053122248883)) (node (lf 65426781003847) (lf 9076743924857162055706) (lf 65426781003847) (lf 65426781003847)) (lf 3195139)) (node (node (lf 113811198828687) (lf 8855337975369133785142) (lf 113811198828687) (lf 113811198828687)) (node (lf 16845889723) (lf 6567734521552385032204) (lf 16845889723) (lf 16845889723)) (node (lf 14832803997) (lf 8560172053591711318066) (lf 14832803997) (lf 14832803997)) (lf 3359035)) (node (node (lf 12684861595) (lf 725157614727577612) (lf 12684861595) (lf 12684861595)) (node (lf 1630403) (lf 9002704740385986658318) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 1108019662308687988) (lf 62129453998121) (lf 62129453998121)) (lf 3416479)) (node (node (lf 101716168335525) (lf 16778534934) (lf 101716168335525) (lf 101716168335525)) (node (lf 990906280989720716) (lf 882795691481792534) (lf 990906280989720716) (lf 990906280989720716)) (lf 66528440148023) (lf 6862900449926877265948))) (node (node (node (lf 92369178460294) (lf 9150368779262130241576) (lf 92369178460294) (lf 92369178460294)) (node (lf 16443154597) (lf 1654945) (lf 16443154597) (lf 16443154597)) (node (lf 5973385289) (lf 7231925407792333471780) (lf 5973385289) (lf 5973385289)) (lf 3211535)) (node (node (lf 14295670937) (lf 9371927874227233570870) (lf 14295670937) (lf 14295670937)) (node (lf 12685107373) (lf 1125991175703281676) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 9076743938051301589042) (lf 17114587343) (lf 17114587343)) (lf 3260743)) (node (node (lf 999887088878043278) (lf 1098966829160628236) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1026937276964839618) (lf 91268994875406) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1040497) (lf 1144031966183538774)) (node (node (lf 1425580) (lf 1098966830100152346) (lf 1425580) (lf 1425580)) (node (lf 999913480378695822) (lf 1107993268392067094) (lf 999913480378695822) (lf 999913480378695822)) (lf 9150697582724241866934) (lf 9150404801462079504412))) (node (node (node (lf 42333143932933) (lf 9371909852132142661672) (lf 42333143932933) (lf 42333143932933)) (node (lf 1107989974287311026) (lf 15570575464) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 52232909905947) (lf 13557334052) (lf 52232909905947) (lf 52232909905947)) (lf 3522841)) (node (node (lf 10330573028833030774806) (lf 8855365006862502707272) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341855) (lf 108861046964236) (lf 8523341855) (lf 8523341855)) (node (lf 2105565) (lf 9076743947946906239044) (lf 2105565) (lf 2105565)) (lf 3375457)) (node (node (lf 1315075283132653572) (lf 111061480095758) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8486466157489704943750) (lf 107761669537806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577896691) (lf 8855220860888101011472)) (node (node (lf 11879702671) (lf 1157533967026012198) (lf 11879702671) (lf 11879702671)) (node (lf 14027399313) (lf 1098993765584617494) (lf 14027399313) (lf 14027399313)) (lf 1144052860663513306) (lf 8043537107742221467678))) (node (node (node (lf 25840603766799) (lf 9150512897748741242926) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622745) (lf 6567680478356856487948) (lf 12416622745) (lf 12416622745)) (node (lf 8191345281055680184474) (lf 9076689888258703278118) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162407)) (node (node (lf 10404224882845128286218) (lf 9150666037728258162766) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1564857) (lf 747675606019391502) (lf 1564857) (lf 1564857)) (node (lf 15638241477) (lf 135253218738246) (lf 15638241477) (lf 15638241477)) (lf 3342709)) (node (node (lf 100617059377319) (lf 91270269943830) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638077641) (lf 115458251046926) (lf 15638077641) (lf 15638077641)) (lf 1675405039931916340) (lf 6862900447727854010392)) (node (node (lf 11879702697) (lf 141300801617970) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158341) (lf 7305712378589747757082) (lf 64327135158341) (lf 64327135158341)) (lf 140204578889951) (lf 8043600158137004769310)))) (node (node (node (node (lf 1368199) (lf 8043735266125826129950) (lf 1368199) (lf 1368199)) (node (lf 31339638579237) (lf 1157540566243360838) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415315) (lf 135250265948186) (lf 135804250415315) (lf 135804250415315)) (lf 3285391)) (node (node (lf 927837191354318991) (lf 9371864823832450269238) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001260109979) (lf 7748326142271943819276) (lf 138001260109979) (lf 138001260109979)) (node (lf 6376087639) (lf 108863597101106) (lf 6376087639) (lf 6376087639)) (lf 3440961)) (node (node (lf 8117414157133615939724) (lf 738678858970333196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 42336097181701) (lf 909817294212071438) (lf 42336097181701) (lf 42336097181701)) (node (lf 1621361843598065704) (lf 134154512400466) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3359103)) (node (node (lf 12416524455) (lf 1157516374034399258) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 11140382742) (lf 52232104501263) (lf 52232104501263)) (lf 140204444672243) (lf 8043492070646436053020))) (node (node (node (lf 109962438312080) (lf 9150404808059149271080) (lf 109962438312080) (lf 109962438312080)) (node (lf 34638307680279) (lf 135253487526006) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973286937) (lf 909834887874773028) (lf 5973286937) (lf 5973286937)) (lf 3457297)) (node (node (lf 116560313417880) (lf 9298276005921082507318) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058205) (lf 7748434228663000907788) (lf 12685058205) (lf 12685058205)) (node (lf 761945) (lf 16778674226) (lf 761945) (lf 761945)) (lf 3359055)) (node (node (lf 1318945) (lf 141296773808142) (lf 1318945) (lf 1318945)) (node (lf 179226167279687) (lf 7231925395697705566222) (lf 179226167279687) (lf 179226167279687)) (lf 8523751471) (lf 5829873768000938803216)) (node (node (lf 11879686309) (lf 137449759260698) (lf 11879686309) (lf 11879686309)) (node (lf 5436448841) (lf 13288128534) (lf 5436448841) (lf 5436448841)) (lf 66528440393833) (lf 8043618171436002656284))) (node (node (node (lf 112710479126669) (lf 9371864818334892130348) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655833) (lf 17248977012) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 9076743930354720194596) (lf 138003542139083) (lf 138003542139083)) (lf 3293467)) (node (node (lf 1777817) (lf 9150548940839411433544) (lf 1777817) (lf 1777817)) (node (lf 17114325179) (lf 1044946173620453388) (lf 17114325179) (lf 17114325179)) (node (lf 1777825) (lf 945866985710436422) (lf 1777825) (lf 1777825)) (lf 3514795)) (node (node (lf 125905692598437) (lf 1157540562485264398) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098593321030) (lf 8560181040999756775438) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 16846348531) (lf 7896026197850478526480)) (node (node (lf 105015105872015) (lf 1157540564095877158) (lf 105015105872015) (lf 105015105872015)) (node (lf 185823237144659) (lf 16375513110) (lf 185823237144659) (lf 185823237144659)) (lf 1144052310303523002) (lf 8043555122140730982430))) (node (node (node (lf 43432789794827) (lf 9371909855430677545006) (lf 43432789794827) (lf 43432789794827)) (node (lf 16711622809) (lf 8559928838321111941132) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 1098989370893828134) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309863)) (node (node (lf 120409073901723) (lf 9372081009808703979598) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548473) (lf 945833992576483342) (lf 1548473) (lf 1548473)) (node (lf 15369543845) (lf 1126035160061362246) (lf 15369543845) (lf 15369543845)) (lf 3309943)) (node (node (lf 127005875364007) (lf 107762944606230) (lf 127005875364007) (lf 127005875364007)) (node (lf 113263389532354) (lf 127552879132686) (lf 113263389532354) (lf 113263389532354)) (lf 136905641074869) (lf 7527091320773662916632)) (node (node (lf 11879686289) (lf 11946696754) (lf 11879686289) (lf 11879686289)) (node (lf 14832804051) (lf 9002812833374113513498) (lf 14832804051) (lf 14832804051)) (lf 1153061708849987774) (lf 7379535385880762466334)))) (node (node (node (node (lf 13356032135) (lf 8855419026968287068190) (lf 13356032135) (lf 13356032135)) (node (lf 12416622771) (lf 1098987171535028294) (lf 12416622771) (lf 12416622771)) (node (lf 9076798002144061571270) (lf 7305658340891777351716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935)) (node (node (lf 10035389090458612408334) (lf 9371873831031705026614) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4094124077) (lf 9076491715581447454732) (lf 4094124077) (lf 4094124077)) (node (lf 8523603999) (lf 945866984368259122) (lf 8523603999) (lf 8523603999)) (lf 3178821)) (node (node (lf 52228882915351) (lf 882794047046451212) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463588810756) (lf 9076536752677232869390) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 132506789159081) (lf 1126035160866668626) (lf 132506789159081) (lf 132506789159081)) (lf 878288799225069596)) (node (node (lf 128104984289445) (lf 891801247240732698) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912858300559) (lf 945853783786012694) (lf 114912858300559) (lf 114912858300559)) (lf 140204310421719) (lf 9371657643955939688476))) (node (node (node (lf 1155085) (lf 7896107275837910876200) (lf 1155085) (lf 1155085)) (node (lf 65425170161687) (lf 1157552661676752978) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885015) (lf 909835987386417188) (lf 16711885015) (lf 16711885015)) (lf 3277079)) (node (node (lf 47830836387863) (lf 9371864826031473524794) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 9076599801972504543244) (lf 16980091037) (lf 16980091037)) (node (lf 106390194915959185433296928) (lf 108864805060676) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3277139)) (node (node (lf 270353) (lf 747686058359308302) (lf 270353) (lf 270353)) (node (lf 127008023060679) (lf 8560090969007209201678) (lf 127008023060679) (lf 127008023060679)) (lf 647215) (lf 6346391609265000529936)) (node (node (lf 12684992653) (lf 945846092506480676) (lf 12684992653) (lf 12684992653)) (node (lf 5436416017) (lf 115462277578774) (lf 5436416017) (lf 5436416017)) (lf 136905775554793) (lf 9371783744745506291740))) (node (node (node (lf 112160656195725) (lf 7896026214343152943150) (lf 112160656195725) (lf 112160656195725)) (node (lf 3825541145) (lf 2105594) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356811) (lf 16778559524) (lf 138003676356811) (lf 138003676356811)) (lf 3440925)) (node (node (lf 17044376608779) (lf 9371900864724097204300) (lf 17044376608779) (lf 17044376608779)) (node (lf 17114325167) (lf 9002956940865608237068) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1107996572296069190) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 125356406538405) (lf 1098966829294845966) (lf 125356406538405) (lf 125356406538405)) (node (lf 13490512069) (lf 1126008768023805966) (lf 13490512069) (lf 13490512069)) (lf 16846315699) (lf 7896134284241535614992)) (node (node (lf 7583703087) (lf 1157559255793827878) (lf 7583703087) (lf 7583703087)) (node (lf 8929206034056162730178) (lf 137455328985110) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1711438235534327868) (lf 8855220868584682405918))) (node (node (node (lf 9961593105864873598986) (lf 9372080992216517935150) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1414164371881812018) (lf 693631310174011404) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 6241820701) (lf 127554489745446) (lf 6241820701) (lf 6241820701)) (lf 3457321)) (node (node (lf 119859250954395) (lf 9298276023513268551766) (lf 119859250954395) (lf 119859250954395)) (node (lf 1515697) (lf 137448483110926) (lf 1515697) (lf 1515697)) (node (lf 15638257831) (lf 1108000970611015762) (lf 15638257831) (lf 15638257831)) (lf 3449251)) (node (node (lf 1035927981128999046) (lf 115459526115350) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912724082885) (lf 1126034056791621646) (lf 114912724082885) (lf 114912724082885)) (lf 9298276040563618513076) (lf 9371864807339775852568)) (node (node (lf 32439284441139) (lf 1157560356110778418) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704738771141) (lf 8560181047596826542106) (lf 134704738771141) (lf 134704738771141)) (lf 1056889) (lf 7896044219945569435678))))) (node (node (node (node (node (lf 17314168836) (lf 9371783745845017919518) (lf 17314168836) (lf 17314168836)) (node (lf 102816619602099) (lf 1157540566109143108) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406084) (lf 8560235090792355086362) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105585)) (node (node (lf 96217938911367) (lf 9372062981116543303732) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819325107) (lf 945832893064855564) (lf 12819325107) (lf 12819325107)) (node (lf 16980353243) (lf 1126035157913878566) (lf 16980353243) (lf 16980353243)) (lf 3309875)) (node (node (lf 10478164998020239958042) (lf 9372081032898448162936) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105505) (lf 7748326143371455447054) (lf 2105505) (lf 2105505)) (node (lf 1908841) (lf 16376217716) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 57727112241189) (lf 141303619682326) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 10334978070) (lf 114912724033677) (lf 114912724033677)) (lf 2023543) (lf 6346391615862070296604))) (node (node (node (lf 13490266247) (lf 7379481348182792060968) (lf 13490266247) (lf 13490266247)) (node (lf 134702591025317) (lf 141304023007302) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 9002758795676143108132) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3547567)) (node (node (lf 7674638256168252850316) (lf 8855401025763917086774) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 91268860657676) (lf 8389107757) (lf 8389107757)) (node (lf 14967038159) (lf 137452510920754) (lf 14967038159) (lf 14967038159)) (lf 3162439)) (node (node (lf 86441664369572614550765582) (lf 1044923633632083980) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 954875284611965122) (lf 909818393723715598) (lf 954875284611965122) (lf 954875284611965122)) (lf 9150634525732254580904) (lf 963877534855512118)) (node (node (lf 8560118009301034123428) (lf 1157552657918656538) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8191291231262545068174) (lf 891820483057057814) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372063017957968363734) (lf 6863008536317934354460))) (node (node (node (lf 24740957921293) (lf 9150512894450206359592) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802505322663) (lf 1157560358258262098) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564270233) (lf 1126008769500200996) (lf 14564270233) (lf 14564270233)) (lf 3424537)) (node (node (lf 1252047979033067543) (lf 9371927876426256826426) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309023) (lf 909835985775804428) (lf 4228309023) (lf 4228309023)) (node (lf 1826977) (lf 1098989372907094084) (lf 1826977) (lf 1826977)) (lf 3359067)) (node (node (lf 1351717) (lf 891801246435426318) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 7305793436785970806798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140753663492272) (lf 7895918111459421437968)) (node (node (lf 34637770711055) (lf 1157522971909570598) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432137) (lf 16778870806) (lf 14027432137) (lf 14027432137)) (lf 9445854496202495295672) (lf 9371927859933582409756))) (node (node (node (lf 17043571204107) (lf 9150485876150976970798) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416639129) (lf 639588114377064460) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855771) (lf 8560181054193896308774) (lf 138003407855771) (lf 138003407855771)) (lf 3195173)) (node (node (lf 50029859659787) (lf 8855401038958056620110) (lf 50029859659787) (lf 50029859659787)) (node (lf 499761) (lf 16778362892) (lf 499761) (lf 499761)) (node (lf 1990851) (lf 9003056051943247773766) (lf 1990851) (lf 1990851)) (lf 3482023)) (node (node (lf 161631296618535) (lf 141304022548494) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107668906181) (lf 1107996568537972750) (lf 128107668906181) (lf 128107668906181)) (lf 68727597867061) (lf 6862891440528599253016)) (node (node (lf 7583703081) (lf 882803394304573490) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 90170288537626) (lf 1744981) (lf 1744981)) (lf 2089087) (lf 7527091324072197799966)))) (node (node (node (node (lf 4630618117) (lf 7896134291938117009438) (lf 4630618117) (lf 4630618117)) (node (lf 133053390684339) (lf 111063963279430) (lf 133053390684339) (lf 133053390684339)) (node (lf 47834326425623) (lf 1126015365898977306) (lf 47834326425623) (lf 47834326425623)) (lf 3219847)) (node (node (lf 783713206245908614) (lf 9150485880549023481910) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 138001528610971) (lf 7231817308207136849932) (lf 138001528610971) (lf 138001528610971)) (node (lf 16980353229) (lf 107764085456946) (lf 16980353229) (lf 16980353229)) (lf 3506491)) (node (node (lf 14832345243) (lf 1157503178955145228) (lf 14832345243) (lf 14832345243)) (node (lf 1663171) (lf 6125057700878335901710) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 137455329689716) (lf 66527500509225) (lf 66527500509225)) (lf 3441021)) (node (node (lf 11342766245) (lf 17249026070) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 891802890870751254) (lf 1695823) (lf 1695823)) (lf 69826975031351) (lf 7526983236581629083676))) (node (node (node (lf 109961364504710) (lf 9371729708147047514152) (lf 109961364504710) (lf 109961364504710)) (node (lf 9002857885867424759972) (lf 2105546) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901717) (lf 909824992269975588) (lf 8120901717) (lf 8120901717)) (lf 3244303)) (node (node (lf 14295670941) (lf 9150666024534118629430) (lf 14295670941) (lf 14295670941)) (node (lf 12685107357) (lf 7231925394598193938444) (lf 12685107357) (lf 12685107357)) (node (lf 14966972575) (lf 127555295051826) (lf 14966972575) (lf 14966972575)) (lf 3293511)) (node (node (lf 999903581619609754) (lf 1107974028415385612) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1630279) (lf 9002758783581515202574) (lf 1630279) (lf 1630279)) (lf 925775) (lf 1144046259834699888)) (node (node (lf 1523884) (lf 1157559254988521498) (lf 1523884) (lf 1523884)) (node (lf 999912930287337614) (lf 111063962533910) (lf 999912930287337614) (lf 999912930287337614)) (lf 9372063017957162926262) (lf 9371765730346996776988))) (node (node (node (lf 42334217805837) (lf 9372026945722454507560) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986675685277862) (lf 17248878696) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1558297154291458074) (lf 1107996570014367780) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3195163)) (node (node (lf 10330573028833030774806) (lf 9150512912042392404040) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325111) (lf 9002902897670079692812) (lf 12819325111) (lf 12819325111)) (node (lf 1810593) (lf 127556503011396) (lf 1810593) (lf 1810593)) (lf 3408225)) (node (node (lf 1315079681179164676) (lf 111060204920846) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1646665) (lf 9076680867865308987406) (lf 1646665) (lf 1646665)) (lf 16846332147) (lf 7527091316375616405520)) (node (node (lf 12819226791) (lf 111061815795750) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1108000964973576214) (lf 1728595) (lf 1728595)) (lf 1144052860663513274) (lf 6862963501421172195358))) (node (node (node (lf 43432789811215) (lf 9298086850338686091310) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 7305550241306580729868) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 1126008769634418726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211559)) (node (node (lf 10404368998033204142090) (lf 9298239990318203011150) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1564849) (lf 801718802353143822) (lf 1564849) (lf 1564849)) (node (lf 15638241445) (lf 16778838086) (lf 15638241445) (lf 15638241445)) (lf 3211639)) (node (node (lf 127005338443943) (lf 141298384551958) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638143177) (lf 9002956941965119864846) (lf 15638143177) (lf 15638143177)) (lf 139104664576213) (lf 7600770210677578252312)) (node (node (lf 11879702673) (lf 945853789087875122) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230546) (lf 7748434236359582302234) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140204578889919) (lf 8855256897381701435422)))) (node (node (node (node (lf 1630343) (lf 8043744273325080887326) (lf 1630343) (lf 1630343)) (node (lf 33538661834789) (lf 1157552660871446598) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415303) (lf 16778477594) (lf 135804250415303) (lf 135804250415303)) (lf 3293443)) (node (node (lf 927837191354310790) (lf 7896134305132256542774) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16845856923) (lf 8559982881516640485388) (lf 16845856923) (lf 16845856923)) (node (lf 8523604059) (lf 9002902918560800620594) (lf 8523604059) (lf 8523604059)) (lf 3506497)) (node (node (lf 1302559) (lf 1157515273583230988) (lf 1302559) (lf 1302559)) (node (lf 46734143692805) (lf 7748371179367729233934) (lf 46734143692805) (lf 46734143692805)) (node (lf 136904835915945) (lf 135254024044626) (lf 136904835915945) (lf 136904835915945)) (lf 3383707)) (node (node (lf 128105521160359) (lf 801729254693158938) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302181903) (lf 882803388063301654) (lf 5302181903) (lf 5302181903)) (lf 140204444672215) (lf 8855148809891132719132))) (node (node (node (lf 1006739467) (lf 9371765736944066543656) (lf 1006739467) (lf 1006739467)) (node (lf 30239992635415) (lf 141303754604662) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901657) (lf 7748515306650433257508) (lf 8120901657) (lf 8120901657)) (lf 3490065)) (node (node (lf 14228553880) (lf 9372062982216054931510) (lf 14228553880) (lf 14228553880)) (node (lf 16980091061) (lf 8560090967907697573900) (lf 16980091061) (lf 16980091061)) (node (lf 761937) (lf 909835989533900868) (lf 761937) (lf 761937)) (lf 3162451)) (node (node (lf 270367) (lf 725164211931660302) (lf 270367) (lf 270367)) (node (lf 179226167328839) (lf 7305712371992677990414) (lf 179226167328839) (lf 179226167328839)) (lf 7583948847) (lf 6715317483540607893520)) (node (node (lf 11879686285) (lf 747687706754334756) (lf 11879686285) (lf 11879686285)) (node (lf 7583965261) (lf 1098987168514752534) (lf 7583965261) (lf 7583965261)) (lf 113643749955258445950812216) (lf 8855274910680699322396))) (node (node (node (lf 112711552868493) (lf 9372026947921477763116) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639465) (lf 16510099574) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139035) (lf 1126015366570065956) (lf 138003542139035) (lf 138003542139035)) (lf 3326235)) (node (node (lf 14564139161) (lf 9371909869724328706120) (lf 14564139161) (lf 14564139161)) (node (lf 12819292335) (lf 13557137420) (lf 12819292335) (lf 12819292335)) (node (lf 2105553) (lf 1044946177512767558) (lf 2105553) (lf 2105553)) (lf 3539297)) (node (node (lf 125906229502117) (lf 1157552657113350158) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 108861181181966) (lf 114912455614661) (lf 114912455614661)) (lf 16577880275) (lf 9371765723749927010320)) (node (node (lf 855780697969049742) (lf 1157552658723962918) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823505580115) (lf 16509747222) (lf 185823505580115) (lf 185823505580115)) (lf 2072701) (lf 6862972508620426952734))) (node (node (node (lf 43433863536651) (lf 9150666020136072118318) (lf 43433863536651) (lf 43433863536651)) (node (lf 1531963) (lf 78074720927756) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 1107996570148585510) (lf 6241869909) (lf 6241869909)) (lf 3326247)) (node (node (lf 102265185861787) (lf 9372026969911710318676) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548465) (lf 1044913185855029262) (lf 1548465) (lf 1548465)) (node (lf 1099005867796758692) (lf 1044950575827714130) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3375481)) (node (node (lf 819750800968704134) (lf 108862456250390) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119860459299010) (lf 9076842997451894620174) (lf 119860459299010) (lf 119860459299010)) (lf 139104664461525) (lf 7600878297068635340824)) (node (node (lf 16174686381) (lf 17248436274) (lf 16174686381) (lf 16174686381)) (node (lf 134704470319301) (lf 9076599809669085937690) (lf 134704470319301) (lf 134704470319301)) (lf 2105473) (lf 7527109338470707314718)))) (node (node (node (node (lf 10268844167) (lf 9150566932148176764958) (lf 10268844167) (lf 10268844167)) (node (lf 12148170917) (lf 1157559257941311558) (lf 12148170917) (lf 12148170917)) (node (lf 999917878962176198) (lf 909818395200110628) (lf 999917878962176198) (lf 999917878962176198)) (lf 3416479)) (node (node (lf 10035389090458612408332) (lf 7896161326730020814902) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4094124061) (lf 909817294077853708) (lf 4094124061) (lf 4094124061)) (node (lf 14967070935) (lf 1044946176170590258) (lf 14967070935) (lf 14967070935)) (lf 3195205)) (node (node (lf 34636696870927) (lf 891801246301208588) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857246212) (lf 1125990076325855246) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 136904835670185) (lf 134155988795496) (lf 136904835670185) (lf 136904835670185)) (lf 878304192388087836)) (node (node (lf 12416524453) (lf 1157533966220705818) (lf 12416524453) (lf 12416524453)) (node (lf 122609439695047) (lf 1044932977064558614) (lf 122609439695047) (lf 122609439695047)) (lf 135805995245751) (lf 8043537106642709839900))) (node (node (node (lf 15944059559947) (lf 9371846801737359360040) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424633159703) (lf 14094180434) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 8560181053094384680996) (lf 14564384921) (lf 14564384921)) (lf 3293463)) (node (node (lf 47832447000599) (lf 8043735281518988918842) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 7305793435686459179020) (lf 4228341815) (lf 4228341815)) (node (lf 1827037) (lf 9002902928456405270596) (lf 1827037) (lf 1827037)) (lf 3293523)) (node (node (lf 1319071) (lf 801729253887852558) (lf 1319071) (lf 1319071)) (node (lf 118210990497927) (lf 97866064740366) (lf 118210990497927) (lf 118210990497927)) (lf 8523472943) (lf 6715326490739862650896)) (node (node (lf 97318390243469) (lf 1157540563961659428) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 127556905664534) (lf 7583965201) (lf 7583965201)) (lf 136905775554777) (lf 9371864809538799108124))) (node (node (node (lf 112161729937549) (lf 9150404811357684154414) (lf 112161729937549) (lf 112161729937549)) (node (lf 8120639529) (lf 1157560360539963508) (lf 8120639529) (lf 8120639529)) (node (lf 122610245001371) (lf 7305712385186817523750) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 32437673631771) (lf 9371909871923351961676) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 9076743917160580661260) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 137452511084614) (lf 1990885) (lf 1990885)) (lf 3309935)) (node (node (lf 125356406571173) (lf 1157559254183215118) (lf 125356406571173) (lf 125356406571173)) (node (lf 14564270279) (lf 945866981952339982) (lf 14564270279) (lf 14564270279)) (lf 16309182643) (lf 9372026932528314974224)) (node (node (lf 3288703017) (lf 1107976778603741222) (lf 3288703017) (lf 3288703017)) (node (lf 981902380739748034) (lf 137455463219222) (lf 981902380739748034) (lf 981902380739748034)) (lf 14020102025498824769596) (lf 9371729702649489375262))) (node (node (node (lf 96216999387271) (lf 9371765743541136310324) (lf 96216999387271) (lf 96216999387271)) (node (lf 1414164371881811994) (lf 801717702841516044) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8389369933) (lf 134151559610406) (lf 8389369933) (lf 8389369933)) (lf 3506473)) (node (node (lf 119859250970779) (lf 9372062999808240975958) (lf 119859250970779) (lf 119859250970779)) (node (lf 1515681) (lf 6125012664882062114830) (lf 1515681) (lf 1515681)) (node (lf 16577781959) (lf 15570911336) (lf 16577781959) (lf 16577781959)) (lf 3473785)) (node (node (lf 1035927981531652230) (lf 141301337702422) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724082829) (lf 1126035156303265806) (lf 114912724082829) (lf 114912724082829)) (lf 9298276040563618382004) (lf 7896134288639582126104)) (node (node (lf 1378133375436881971) (lf 141304022843442) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14564368581) (lf 108861986488346) (lf 14564368581) (lf 14564368581)) (lf 1056881) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 1597575) (lf 8043681222930297585694) (lf 1597575) (lf 1597575)) (node (lf 133603213615283) (lf 13154656324) (lf 133603213615283) (lf 133603213615283)) (node (lf 1761367) (lf 115459056353306) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 113810124955783) (lf 8043618185729653817398) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001528610995) (lf 9395421196) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853149) (lf 7305793456577180106802) (lf 14832853149) (lf 14832853149)) (lf 3326259)) (node (node (lf 10478164998020239958028) (lf 141302814277665) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9445588753034933305504) (lf 8559982882616152113166) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 16510435446) (lf 66528037642313) (lf 66528037642313)) (lf 3375485)) (node (node (lf 10920940896786848227366) (lf 135250735710230) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 990906280989769924) (lf 1107970178647539734) (lf 990906280989769924) (lf 990906280989769924)) (lf 69827109511255) (lf 6641539521041959993372))) (node (node (node (lf 13490266257) (lf 7600842277067709333544) (lf 13490266257) (lf 13490266257)) (node (lf 16443187381) (lf 127556905664545) (lf 16443187381) (lf 16443187381)) (node (lf 8120901719) (lf 9076545771971115532324) (lf 8120901719) (lf 8120901719)) (lf 3383707)) (node (node (lf 12147990681) (lf 9371909859828724056118) (lf 12147990681) (lf 12147990681)) (node (lf 8389107741) (lf 9002758782482003574796) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 8560235103986494619698) (lf 17114587351) (lf 17114587351)) (lf 3211591)) (node (node (lf 122608365592719) (lf 10805673996) (lf 122608365592719) (lf 122608365592719)) (node (lf 1026932878649893058) (lf 7748380186566983991310) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9150666052579047833768) (lf 1144021519950659638)) (node (node (lf 12550791341) (lf 10805788698) (lf 12550791341) (lf 12550791341)) (node (lf 936862535504150670) (lf 111063828299798) (lf 936862535504150670) (lf 936862535504150670)) (lf 9372063017957968363702) (lf 7896026204447548293148))) (node (node (node (lf 42333143965709) (lf 8855401018067335692328) (lf 42333143965709) (lf 42333143965709)) (node (lf 855785096552530086) (lf 137453047652434) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 16711884953) (lf 945866983428735012) (lf 16711884953) (lf 16711884953)) (lf 3473689)) (node (node (lf 1252047979033116695) (lf 9372026955618059157562) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8523341879) (lf 7748524300655548481548) (lf 8523341879) (lf 8523341879)) (node (lf 1810649) (lf 1107996572161851460) (lf 1810649) (lf 1810649)) (lf 3391835)) (node (node (lf 29139809902597) (lf 1157533965415399438) (lf 29139809902597) (lf 29139809902597)) (node (lf 8486430125394151096454) (lf 909834886398377998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140753663295664) (lf 8043492064049366286352)) (node (node (lf 3154436111) (lf 882796797234806822) (lf 3154436111) (lf 3154436111)) (node (lf 14027432081) (lf 1044950569250865174) (lf 14027432081) (lf 14027432081)) (lf 140204578660539) (lf 9372026939125384740892))) (node (node (node (lf 25839664226315) (lf 7896134300734210031662) (lf 25839664226315) (lf 25839664226315)) (node (lf 16711622839) (lf 6051171644292049518604) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 108862791794726) (lf 138003407790235) (lf 138003407790235)) (lf 3309861)) (node (node (lf 50031738740763) (lf 9150548944137946316878) (lf 50031738740763) (lf 50031738740763)) (node (lf 96718788214909369626001440) (lf 693632409685639182) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 133056343867586) (lf 1126027463479853126) (lf 133056343867586) (lf 133056343867586)) (lf 3506545)) (node (node (lf 161631833489447) (lf 88521021014038) (lf 161631833489447) (lf 161631833489447)) (node (lf 14564270277) (lf 137452510625806) (lf 14564270277) (lf 14564270277)) (lf 66528305913909) (lf 7895909108658213191704)) (node (node (lf 7583703057) (lf 891810593559330866) (lf 7583703057) (lf 7583703057)) (node (lf 48933972369477) (lf 91269800181786) (lf 48933972369477) (lf 48933972369477)) (lf 8523800671) (lf 7600878300367170224158)))) (node (node (node (node (lf 4630814725) (lf 8855364983772758523934) (lf 4630814725) (lf 4630814725)) (node (lf 133053390700723) (lf 141300801781830) (lf 133053390700723) (lf 133053390700723)) (node (lf 65426781003799) (lf 127553684439066) (lf 65426781003799) (lf 65426781003799)) (lf 3227907)) (node (node (lf 927828394321764486) (lf 9371846809433940754486) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550824091) (lf 7305604284502109274124) (lf 12550824091) (lf 12550824091)) (node (lf 14832738461) (lf 909835988325941298) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 12684861581) (lf 88520081457164) (lf 12684861581) (lf 12684861581)) (node (lf 1728707) (lf 7231862345302922264590) (lf 1728707) (lf 1728707)) (node (lf 1621361844068098120) (lf 137455463907446) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3506557)) (node (node (lf 128104447402149) (lf 738678859909857306) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523106831) (lf 111061680554006) (lf 44535523106831) (lf 44535523106831)) (lf 1684412239320891446) (lf 7822131141761518780444))) (node (node (node (lf 109962438246534) (lf 7379517376979811090472) (lf 109962438246534) (lf 109962438246534)) (node (lf 1499191) (lf 134153975636084) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 97867541135396) (lf 5973385241) (lf 5973385241)) (lf 3293455)) (node (node (lf 12080873624) (lf 9298239977124063477814) (lf 12080873624) (lf 12080873624)) (node (lf 16980091067) (lf 7305712370893166362636) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 134152364916786) (lf 17114587295) (lf 17114587295)) (lf 3342663)) (node (node (lf 8191210140627843104910) (lf 137449759145996) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 9076545759876487626766) (lf 47834058006599) (lf 47834058006599)) (lf 925743) (lf 5829855753602429288464)) (node (node (lf 1523886) (lf 1107974029354909722) (lf 1523886) (lf 1523886)) (node (lf 7583965263) (lf 945864778902454294) (lf 7583965263) (lf 7583965263)) (lf 9372058511608756486326) (lf 7822257242551085383708))) (node (node (node (lf 81000834017453136196747268) (lf 9372062974519473537064) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1107989974287311014) (lf 1157560359734657128) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510733439179) (lf 137452510806052) (lf 121510733439179) (lf 121510733439179)) (lf 3244315)) (node (node (lf 1261056277933719577) (lf 9371873840927309676616) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819325103) (lf 9076689873965052117004) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 134153572876356) (lf 1777873) (lf 1777873)) (lf 3440993)) (node (node (lf 1315079681447600132) (lf 141300801323022) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 48933166964805) (lf 909835985910022158) (lf 48933166964805) (lf 48933166964805)) (lf 16443662547) (lf 7600878292670588829712)) (node (node (lf 11745419407) (lf 141300801519654) (lf 11745419407) (lf 11745419407)) (node (lf 50033618231379) (lf 137453047005206) (lf 50033618231379) (lf 50033618231379)) (lf 1144052860663316666) (lf 7527046288075924013086))) (node (node (node (lf 43433863553039) (lf 8855401021365870575662) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416524441) (lf 909805199449767948) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029609626) (lf 1044946175365283878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227943)) (node (node (lf 10404369013426366930954) (lf 9372026966613175435342) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564833) (lf 891790796242731022) (lf 1564833) (lf 1564833)) (node (lf 16443547845) (lf 9076897071433748742214) (lf 16443547845) (lf 16443547845)) (lf 3252619)) (node (node (lf 127004935774343) (lf 97867339808790) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443769540) (lf 9076743918260092289038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104933028053) (lf 7895918115857467949080)) (node (node (lf 16174686383) (lf 1157540564901183538) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 8560090975604278968346) (lf 119311307530437) (lf 119311307530437)) (lf 9445881521099733975230) (lf 9150404802561591132190)))) (node (node (node (node (lf 11208351879) (lf 8855401012569777553438) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412517) (lf 13288874054) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068499) (lf 6567788577942053109796) (lf 135804653068499) (lf 135804653068499)) (lf 3318163)) (node (node (lf 1187857) (lf 8855364996966898057270) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029082) (lf 84671790792716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087583) (lf 9076689894855773044786) (lf 6376087583) (lf 6376087583)) (lf 3522881)) (node (node (lf 17044242358287) (lf 747686058225090572) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463857270853) (lf 90169483231246) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 136905372803273) (lf 16778936402) (lf 136905372803273) (lf 136905372803273)) (lf 3506559)) (node (node (lf 15637749927) (lf 1157522971104264218) (lf 15637749927) (lf 15637749927)) (node (lf 12322848423588720590862) (lf 891810587452260374) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 140204444672183) (lf 9150296715071022415900))) (node (node (node (lf 1812045835) (lf 8043618178033072422952) (lf 1812045835) (lf 1812045835)) (node (lf 65424633258023) (lf 16778870945) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384981) (lf 9076680879959936892964) (lf 14564384981) (lf 14564384981)) (lf 3211543)) (node (node (lf 14228553884) (lf 9372080996614564446262) (lf 14228553884) (lf 14228553884)) (node (lf 12684992669) (lf 97865930522636) (lf 12684992669) (lf 12684992669)) (node (lf 1056857) (lf 7748524331441874059332) (lf 1056857) (lf 1056857)) (lf 3195219)) (node (node (lf 270365) (lf 738678859104550926) (lf 270365) (lf 270365)) (node (lf 127007486189767) (lf 909824990793580558) (lf 127007486189767) (lf 127007486189767)) (lf 1040463) (lf 6862891436130552741904)) (node (node (lf 12684992677) (lf 882795697723179044) (lf 12684992677) (lf 12684992677)) (node (lf 5436448785) (lf 1107994367903711254) (lf 5436448785) (lf 5436448785)) (lf 113643749955258445145505848) (lf 9150422815860589019164))) (node (node (node (lf 112711552966797) (lf 9372062976718496792620) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 17248993398) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066955) (lf 127554355527716) (lf 122610245066955) (lf 122610245066955)) (lf 3375389)) (node (node (lf 14564139161) (lf 9372026963314640552008) (lf 14564139161) (lf 14564139161)) (node (lf 17114325175) (lf 8560235083095773691916) (lf 17114325175) (lf 17114325175)) (node (lf 1712289) (lf 13557612614) (lf 1712289) (lf 1712289)) (lf 3178857)) (node (node (lf 98967590600869) (lf 10805690382) (lf 98967590600869) (lf 98967590600869)) (node (lf 119310502125765) (lf 9002902898769591320590) (lf 119310502125765) (lf 119310502125765)) (lf 16577880243) (lf 8043618164838932889616)) (node (node (lf 3288719401) (lf 11141390374) (lf 3288719401) (lf 3288719401)) (node (lf 185823505596499) (lf 2048022) (lf 185823505596499) (lf 185823505596499)) (lf 1711438235534524476) (lf 7600842271570151194654))) (node (node (node (lf 43433863667727) (lf 9298239972726016966702) (lf 43433863667727) (lf 43433863667727)) (node (lf 33539064487963) (lf 9002650696090946486284) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369947) (lf 137452510822438) (lf 8389369947) (lf 8389369947)) (lf 3408169)) (node (node (lf 119857371906203) (lf 9150666042126304673878) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548449) (lf 9529638926) (lf 1548449) (lf 1548449)) (node (lf 16577798375) (lf 14094516306) (lf 16577798375) (lf 16577798375)) (lf 3408249)) (node (node (lf 1035927981531660455) (lf 141300532297750) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119860593516738) (lf 134149948997646) (lf 119860593516738) (lf 119860593516738)) (lf 139104664461493) (lf 9371765728147973521432)) (node (node (lf 16174686377) (lf 1157559256599134258) (lf 16174686377) (lf 16174686377)) (node (lf 14295916741) (lf 107762474844186) (lf 14295916741) (lf 14295916741)) (lf 1056895) (lf 7600896314765679738910)))) (node (node (node (node (lf 13490069639) (lf 9298140884738121613342) (lf 13490069639) (lf 13490069639)) (node (lf 134702322573477) (lf 1107994370789785670) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568621101266) (lf 7748380198661611896868) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3449251)) (node (node (lf 9731956877) (lf 9150539923744552026166) (lf 9731956877) (lf 9731956877)) (node (lf 8389107771) (lf 90169349013516) (lf 8389107771) (lf 8389107771)) (node (lf 14967070927) (lf 13557448754) (lf 14967070927) (lf 14967070927)) (lf 3260741)) (node (node (lf 52231030431771) (lf 111061480079372) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747322053) (lf 6567788565847425204238) (lf 117111747322053) (lf 117111747322053)) (node (lf 9150666052579048063176) (lf 16779116648) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 981891931620196380)) (node (node (lf 128105521160357) (lf 111061480194074) (lf 128105521160357) (lf 128105521160357)) (node (lf 113813078204559) (lf 11945787414) (lf 113813078204559) (lf 113813078204559)) (lf 140204310323415) (lf 8043555121041219354652))) (node (node (node (lf 42333143932939) (lf 9371864816135868874792) (lf 42333143932939) (lf 42333143932939)) (node (lf 101717107957927) (lf 17248698450) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368585) (lf 108862657576996) (lf 14564368585) (lf 14564368585)) (lf 3326231)) (node (node (lf 47832447049751) (lf 8855419042361449857082) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 909834886264160268) (lf 4228341807) (lf 4228341807)) (node (lf 1827033) (lf 945866985576218692) (lf 1827033) (lf 1827033)) (lf 3342675)) (node (node (lf 1319069) (lf 1157522970298957838) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 9002812826777043746830) (lf 127008023109831) (lf 127008023109831)) (lf 1648386740366983214) (lf 6862900443329807499280)) (node (node (lf 103915460010125) (lf 11007172644) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 1654806) (lf 14027448525) (lf 14027448525)) (lf 136905775554745) (lf 8855419025868775440412))) (node (node (node (lf 112161730035853) (lf 9371765740242601426990) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639513) (lf 141304023384180) (lf 8120639513) (lf 8120639513)) (node (lf 138003676356763) (lf 97867675353126) (lf 138003676356763) (lf 138003676356763)) (lf 3359007)) (node (node (lf 50029859676187) (lf 9372026965513663807564) (lf 50029859676187) (lf 50029859676187)) (node (lf 9371806279240076607646) (lf 127552744914956) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1876163) (lf 115462009143366) (lf 1876163) (lf 1876163)) (lf 3375473)) (node (node (lf 1368103) (lf 1107974028549603342) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 1044946173754671118) (lf 15638012103) (lf 15638012103)) (lf 9224480056519836713138) (lf 9372062961325334003728)) (node (node (lf 3288702993) (lf 1157560355305472038) (lf 3288702993) (lf 3288702993)) (node (lf 1089988771796639938) (lf 6125057707475405668378) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 139105067245757) (lf 6862999530218191224862))) (node (node (node (lf 113809185431687) (lf 8043618184630142189620) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685107379) (lf 882782497342144524) (lf 12685107379) (lf 12685107379)) (node (lf 8389369885) (lf 135251071254566) (lf 8389369885) (lf 8389369885)) (lf 3162419)) (node (node (lf 1286173) (lf 9372026973210245202010) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 6567734522651896659982) (lf 2105529) (lf 2105529)) (node (lf 16577781927) (lf 1099005865984163944) (lf 16577781927) (lf 16577781927)) (lf 3506553)) (node (node (lf 1384489) (lf 141302814277654) (lf 1384489) (lf 1384489)) (node (lf 121509793849541) (lf 801725399422943254) (lf 121509793849541) (lf 121509793849541)) (lf 9150688575524852891828) (lf 8855401009271242670104)) (node (node (lf 168228903354419) (lf 891820489163980868) (lf 168228903354419) (lf 168228903354419)) (node (lf 134705007206597) (lf 9002902905366661087258) (lf 134705007206597) (lf 134705007206597)) (lf 2105599) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 1589382) (lf 7896125284738862252062) (lf 1589382) (lf 1589382)) (node (lf 102266796671155) (lf 17248583748) (lf 102266796671155) (lf 102266796671155)) (node (lf 48934106488855) (lf 9002956948562189631514) (lf 48934106488855) (lf 48934106488855)) (lf 3187075)) (node (node (lf 113811198697607) (lf 7896107283534492270646) (lf 113811198697607) (lf 113811198697607)) (node (lf 12819325083) (lf 1107962482066112524) (lf 12819325083) (lf 12819325083)) (node (lf 14832804045) (lf 909834888814297138) (lf 14832804045) (lf 14832804045)) (lf 3391797)) (node (node (lf 10537361549) (lf 2105377) (lf 10537361549) (lf 10537361549)) (node (lf 1614019) (lf 84671925010446) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 2048202) (lf 66528037642281) (lf 66528037642281)) (lf 3391869)) (node (node (lf 10920940896786848227364) (lf 141303753916438) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 990906280989769868) (lf 137449288450070) (lf 990906280989769868) (lf 990906280989769868)) (lf 69827109511223) (lf 6715326497336932417564))) (node (node (node (lf 13490266265) (lf 8855220874082240544808) (lf 13490266265) (lf 13490266265)) (node (lf 12685058213) (lf 127556905869416) (lf 12685058213) (lf 12685058213)) (node (lf 5973401625) (lf 1125991177313894436) (lf 5973401625) (lf 5973401625)) (lf 3244301)) (node (node (lf 14295474329) (lf 9150566945342316298294) (lf 14295474329) (lf 14295474329)) (node (lf 12685107381) (lf 9076545758776975998988) (lf 12685107381) (lf 12685107381)) (node (lf 14967038111) (lf 115460666966066) (lf 14967038111) (lf 14967038111)) (lf 3227975)) (node (node (lf 855771900802187406) (lf 17248124940) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1026937276696404162) (lf 8560036925811680657422) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9150666052578913616040) (lf 1144026468625399884)) (node (node (lf 12483674284) (lf 17248239642) (lf 12483674284) (lf 12483674284)) (node (lf 999913480378728590) (lf 13153894422) (lf 999913480378728590) (lf 999913480378728590)) (lf 9372063017957968232630) (lf 8043600157037493141532))) (node (node (node (lf 42334217707533) (lf 9150548923247225389096) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651925158) (lf 141304023105618) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1044946175231066148) (lf 1794139) (lf 1794139)) (lf 3490073)) (node (node (lf 1253401) (lf 9371864833728054919240) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 8560181039900245147660) (lf 4228243487) (lf 4228243487)) (node (lf 1810641) (lf 115461874925636) (lf 1810641) (lf 1810641)) (lf 3318163)) (node (node (lf 1315079681447624741) (lf 111060204134414) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8486466154191170060422) (lf 7748515294555805351950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1153054011328954544) (lf 7895963147455695224848)) (node (node (lf 11879702695) (lf 891803996489564198) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 14093533206) (lf 16174948553) (lf 16174948553)) (lf 138005018534075) (lf 6862945487022662680606))) (node (node (node (lf 43431850270731) (lf 8855364992568851546158) (lf 43431850270731) (lf 43431850270731)) (node (lf 12416622761) (lf 6124958620587021942796) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 9002902911963730853926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326245)) (node (node (lf 50031738707979) (lf 9371909873022863589454) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564861) (lf 738668406630432782) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 134153707094086) (lf 16443580645) (lf 16443580645)) (lf 3178869)) (node (node (lf 161631833538599) (lf 141297579147286) (lf 161631833538599) (lf 161631833538599)) (node (lf 15638012101) (lf 8560235084195285319694) (lf 15638012101) (lf 15638012101)) (lf 68727329169461) (lf 8043483061248158040088)) (node (node (lf 11879702701) (lf 111062621102130) (lf 11879702701) (lf 11879702701)) (node (lf 51132995625029) (lf 7231925402294775332890) (lf 51132995625029) (lf 51132995625029)) (lf 14093889002893308837950) (lf 7896026205547059920926)))) (node (node (node (node (lf 1171591) (lf 9371873817837565493278) (lf 1171591) (lf 1171591)) (node (lf 1482805) (lf 945864784204152902) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 134150754304026) (lf 65426780905495) (lf 65426780905495)) (lf 3260675)) (node (node (lf 927837190414786694) (lf 7896125297933001785398) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16845856947) (lf 909811796519632908) (lf 16845856947) (lf 16845856947)) (node (lf 16980353181) (lf 8560181060790966075442) (lf 16980353181) (lf 16980353181)) (lf 3408193)) (node (node (lf 14832345229) (lf 725164211797442572) (lf 14832345229) (lf 14832345229)) (node (lf 1613893) (lf 7305649321597894688782) (lf 1613893) (lf 1613893)) (node (lf 1621357445551554600) (lf 127557442535506) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539325)) (node (node (lf 128104984289447) (lf 747686059164614682) (lf 128104984289447) (lf 128104984289447)) (node (lf 6375989319) (lf 11006148630) (lf 6375989319) (lf 6375989319)) (lf 1684415537855774774) (lf 7895918118056491204636))) (node (node (node (lf 109962438312070) (lf 8855256902879259574312) (lf 109962438312070) (lf 109962438312070)) (node (lf 31339772796951) (lf 141303620386932) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901705) (lf 7305793448880598712356) (lf 8120901705) (lf 8120901705)) (lf 3440913)) (node (node (lf 14228357272) (lf 9372026953419035902006) (lf 14228357272) (lf 14228357272)) (node (lf 12685058221) (lf 909824990659362828) (lf 12685058221) (lf 12685058221)) (node (lf 778329) (lf 135251876560946) (lf 778329) (lf 778329)) (lf 3539273)) (node (node (lf 999903581619609742) (lf 88520215674894) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 179225630408775) (lf 1125991175837499406) (lf 179225630408775) (lf 179225630408775)) (lf 8523751503) (lf 7895891089861657165840)) (node (node (lf 1417261) (lf 1157560354500165658) (lf 1417261) (lf 1417261)) (node (lf 5436465169) (lf 1044943972181000214) (lf 5436465169) (lf 5436465169)) (lf 2039929) (lf 7896044218846057807900))) (node (node (node (lf 95118293082253) (lf 9371765739143089799212) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974220161190) (lf 141304023285864) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003542139091) (lf 115459727441956) (lf 138003542139091) (lf 138003542139091)) (lf 3277083)) (node (node (lf 1515673) (lf 8855401035659521736776) (lf 1515673) (lf 1515673)) (node (lf 12819325087) (lf 1126008767889588236) (lf 12819325087) (lf 12819325087)) (node (lf 2105561) (lf 16778821700) (lf 2105561) (lf 2105561)) (lf 3490145)) (node (node (lf 99517413531813) (lf 945844441963970574) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 7748524301755060109326) (lf 57729259987013) (lf 57729259987013)) (lf 16443662515) (lf 7822239221555506102288)) (node (node (lf 12819226767) (lf 945847192018108454) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846528083) (lf 15570108438) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 1135045111048782010) (lf 7895981169550786134046))) (node (node (node (lf 25840603750411) (lf 9150548926545760272430) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622825) (lf 7748272099076415275020) (lf 16711622825) (lf 16711622825)) (node (lf 9224362949183415074970) (lf 13557350438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260711)) (node (node (lf 10404369013426501148682) (lf 9372062995410194464846) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105535) (lf 111060204044302) (lf 2105535) (lf 2105535)) (node (lf 16443547813) (lf 1126034060549718086) (lf 16443547813) (lf 16443547813)) (lf 3277175)) (node (node (lf 100617059360903) (lf 141299189956630) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416455883) (lf 1126015365093670926) (lf 120410416455883) (lf 120410416455883)) (lf 139104933028021) (lf 8043492068447412797464)) (node (node (lf 11879686313) (lf 1044932980890206258) (lf 11879686313) (lf 11879686313)) (node (lf 121510330785989) (lf 97866870046746) (lf 121510330785989) (lf 121510330785989)) (lf 1153061709118423230) (lf 9371765731446508404766)))) (node (node (node (node (lf 13355835527) (lf 9371909846634584522782) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950966136868) (lf 17248600134) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804116164807) (lf 7231871364596804927524) (lf 135804116164807) (lf 135804116164807)) (lf 3326211)) (node (node (lf 82209907429036952849072140) (lf 9150512902146787754038) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124085) (lf 9002704739286475030540) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 1126008770439725106) (lf 8523604055) (lf 8523604055)) (lf 3547567)) (node (node (lf 34636696870935) (lf 801729253753634828) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459208065542299652) (lf 9002749776382260445198) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 136905372803241) (lf 9076897078030818508882) (lf 136905372803241) (lf 136905372803241)) (lf 3539327)) (node (node (lf 11879653541) (lf 882794047985975322) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300615) (lf 111062620192790) (lf 114912858300615) (lf 114912858300615)) (lf 136905775308983) (lf 9297870667660967264284))) (node (node (node (lf 1812062219) (lf 7600959370658021179432) (lf 1812062219) (lf 1812062219)) (node (lf 65424633258007) (lf 17249026250) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384969) (lf 1126007669988556836) (lf 14564384969) (lf 14564384969)) (lf 3227927)) (node (node (lf 30238650343447) (lf 8043681238323460374586) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091053) (lf 9002812825677532119052) (lf 16980091053) (lf 16980091053)) (node (lf 729121) (lf 8560181070686570725444) (lf 729121) (lf 729121)) (lf 3227987)) (node (node (lf 270361) (lf 1157515273717448718) (lf 270361) (lf 270361)) (node (lf 113812943986823) (lf 7748434229762512535566) (lf 113812943986823) (lf 113812943986823)) (lf 1040431) (lf 8043483056850111528976)) (node (node (lf 11611185293) (lf 891802896977936420) (lf 11611185293) (lf 11611185293)) (node (lf 7583965257) (lf 137452241600534) (lf 7583965257) (lf 7583965257)) (lf 113643749955257345633878072) (lf 9297996768450533867548))) (node (node (node (lf 94568470151309) (lf 7600869301964008489006) (lf 94568470151309) (lf 94568470151309)) (node (lf 8120639541) (lf 2048161) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356819) (lf 134151425392676) (lf 138003676356819) (lf 138003676356819)) (lf 3391773)) (node (node (lf 1269787) (lf 9372062992111659581512) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 115458116829196) (lf 12819226783) (lf 12819226783)) (node (lf 9445732885817342951584) (lf 1098989373041311814) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342697)) (node (node (lf 125355869667493) (lf 17248141326) (lf 125355869667493) (lf 125355869667493)) (node (lf 128106595147973) (lf 9076689875064563744782) (lf 128106595147973) (lf 128106595147973)) (lf 16846315731) (lf 9371864802941729341456)) (node (node (lf 3288719377) (lf 17248337958) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 1108019656671526934) (lf 120410953392339) (lf 120410953392339)) (lf 14020102025498824769596) (lf 8043564129339985739806))) (node (node (node (lf 9961593097067841052682) (lf 9372062977818008420398) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11584834534455804051482) (lf 9076437672385918910476) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869853) (lf 115459861659686) (lf 6241869853) (lf 6241869853)) (lf 3424553)) (node (node (lf 981886983952629915) (lf 9372026971011221946454) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 1107963581577740302) (lf 2105533) (lf 2105533)) (node (lf 15638257863) (lf 1098993771356258386) (lf 15638257863) (lf 15638257863)) (lf 3424633)) (node (node (lf 1035923583082487942) (lf 13557309462) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 16778379278) (lf 1679437) (lf 1679437)) (lf 9298276040563618513108) (lf 8043618169236979400728)) (node (node (lf 1466419) (lf 1107983375673507890) (lf 1466419) (lf 1466419)) (node (lf 16443416787) (lf 7748524308352129875994) (lf 16443416787) (lf 16443416787)) (lf 1056893) (lf 7822257243650597011486)))) (node (node (node (node (lf 11342651527) (lf 9371927861033094037534) (lf 11342651527) (lf 11342651527)) (node (lf 16443154611) (lf 1157560357452955718) (lf 16443154611) (lf 16443154611)) (node (lf 1108004270019068102) (lf 8560036937906308562980) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3482023)) (node (node (lf 11879456911) (lf 9371900852629469298742) (lf 11879456911) (lf 11879456911)) (node (lf 4094074909) (lf 7305658327697637818380) (lf 4094074909) (lf 4094074909)) (node (lf 17114587355) (lf 1098989371699134514) (lf 17114587355) (lf 17114587355)) (lf 3293509)) (node (node (lf 34636696838159) (lf 945844441829752844) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840344261) (lf 7231871352502177021966) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052579048063144) (lf 16779214964) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 878304192522305566)) (node (node (lf 15637749925) (lf 945844442769276954) (lf 15637749925) (lf 15637749925)) (node (lf 122609439694991) (lf 1098976173398310934) (lf 122609439694991) (lf 122609439694991)) (lf 140204310323383) (lf 6862972507520915324956))) (node (node (node (lf 15944059559941) (lf 7896134297435675148328) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669479) (lf 1157559258746617938) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 9002902910864219226148) (lf 16711885013) (lf 16711885013)) (lf 3375385)) (node (node (lf 1252030385236410391) (lf 9150566947541339553850) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341791) (lf 7748515293456293724172) (lf 4228341791) (lf 4228341791)) (node (lf 1827025) (lf 1044946177378549828) (lf 1827025) (lf 1827025)) (lf 3391829)) (node (node (lf 1319065) (lf 882794047180668942) (lf 1319065) (lf 1319065)) (node (lf 118211393151111) (lf 9076599803072016171022) (lf 118211393151111) (lf 118211393151111)) (lf 1974385) (lf 7526983229984559317008)) (node (node (lf 846773498580074636) (lf 17248321572) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448521) (lf 134153975529494) (lf 14027448521) (lf 14027448521)) (lf 9445854497302812229816) (lf 9150566931048665137180))) (node (node (node (lf 918828892453732493) (lf 7600959373956556062766) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 137455463571574) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 107763280150566) (lf 138003407855819) (lf 138003407855819)) (lf 3490079)) (node (node (lf 50031738724379) (lf 9372062994310682837068) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 134149814779916) (lf 516153) (lf 516153)) (node (lf 1990887) (lf 1126015368851767366) (lf 1990887) (lf 1990887)) (lf 3408241)) (node (node (lf 30239724216359) (lf 1157560353694859278) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 13557153806) (lf 128107132035269) (lf 128107132035269)) (lf 2007157) (lf 5829873772398985314328)) (node (node (lf 7583703085) (lf 137450094862374) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970819895490) (lf 7231862351899992031258) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 1153060609606779068) (lf 8043591150937750011934))) (node (node (node (lf 96217938927759) (lf 9371864822732938641460) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107355) (lf 891789696731103244) (lf 12685107355) (lf 12685107355)) (node (lf 14832853205) (lf 16778575910) (lf 14832853205) (lf 14832853205)) (lf 3195187)) (node (node (lf 33537051025421) (lf 9372063014101892137072) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 7231817309306648477710) (lf 1450145) (lf 1450145)) (node (lf 15503777959) (lf 1108013065238921320) (lf 15503777959) (lf 15503777959)) (lf 3539321)) (node (node (lf 26940786663461) (lf 1318934) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 882790193923571734) (lf 112713566560397) (lf 112713566560397)) (lf 9298262528114529304756) (lf 9371909843336049639448)) (node (node (lf 168229171789875) (lf 111063829061700) (lf 168229171789875) (lf 168229171789875)) (node (lf 14832804037) (lf 9076689881661633511450) (lf 14832804037) (lf 14832804037)) (lf 2105597) (lf 9150422816960100646942))))))
set_option maxRecDepth 524288 in
private def p22847 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106a6d5c4851b5536c620080b29b5f13c40ac4dad89d605626d5c49d09ad368618383bf093a369c6d084d706de10f41944da98982130c18245478c06151a6d3c47f09020ca26d2c36f07451a3e34782e49b430efc6d084d69b470c1c1934da186aa0e8a19bc309066e001a2d3c5a709be16aa6cfc4e3000d367625080f89b37188c3694711827a123402a81108d7f1c2435f46cf8c421b3c25c46c989721b2431287110bcd18d638186349b331c243434d79803235e26cbc0ef1b2b1adc326c6ed0c99364e27483269b23072c0d64d8f880208aa6c6c51b0b85244e48989110609362e16581ac9b130c742014d878aa213926c2c54b09c9360e27c84e49b030abc0f783049aff122c2f04d7d8032001a6bdc221031205626aac3071aa935e627f817a8ccf199c31a4d778436082a6bac21b015935ce2ac84e4824f04ec16781268cd7199c3354d7187260cbc0e280791adf35a43534d6d854a35826b5c0790cdb19b46b4c6ed0c55359e18583749acb0a3c0d642798c4a1a2413c434186120d026b0c5f708fa0b94082868f0e12195a6aac3f507bd354e1838357068135460db80569a5706bc02b4a5b89de1392508c55509c9280e114815a937719bc31cc6d90c7125ee26983030602014c051496f8aa63552453c8a7065d1aae36386aa8c1b18340014903801e0232478c6610cd123ae69d864c912b180c30088948c2b000c309c6150c25186630c8672915b19cc19988ab8c321ab2305c60b0d4a0cca325c11501de01e432586298e0618a2454cd5302cd229e35586c70ce1227630186010a12142c45548958a12142c47a488388121fbe19987ed87aa1ea635286678e061ad203dc5ff0bfa01ec2e685c909c6152c2a885570ab21ea433389f28d330c6c303c6990c0e181630280028ccf1324267840305de057417e824704e628f4528866714a91aee0db815a8ccf18042fe8d45046a1a0c30a86bb0cce281a3d4ca3d04e61ea435d86150d0629546a289f28f531ea46a389f9047625ba3d4c27305de057417e824714aa1ea41e88a5113e6180c2ff82010cfe182c375858f0b1a158429488ac8f530bdc0ae84c9060628ac1b9837506fe04443f687a9134d1fb630085fd114e161445447a98c06180418082ef0fde161445587a90a62037442d87ed0112074a3f7c5fd09820c0c17787ab01ba04ac3f7466787d20f4444e8585113d0d0e30c866680f7132426088b108d2220c185807b068613942ac89f2910701ec2ff85fd09b6172c14789f290eb15643aec28f0b950d0e2ff85fd09be172c14783428acb0c2c1bf83288a5b34bc359434380f627ca0b0c0031a56053203dc4c9098222c423484470bfe17f42b284df0b9609cc03d852d147e25ec26c84df0bfe18042bc820f0aee07dc0ae8603099e130417e82ef03f619f433f86070c161a6433586a50dd61d741238a430686284420284191472163c2c6833d067221540b085070a16222242ac53b0a6222523aec4d909be17fc300857909ea28e40b28183045226ea1a1cd5b12a20f8c185815d05fa0bbc1238a110a02005c1ce837106860ddc1a5831d062a280a296c4df09b207dc0ae86010bfe17f417e82ef0a5a0f541e9840507c615dc3ae82010cfe182c3358d5b12b635440ae86030bfa0bf4177824714b6102450d839d1ac21614457852b11311d7630085fd045a08d42d38a5a8a5b137c26c86010bfe1aec30a8683040207fc119820f0af2260a040c6c70d7501ee26484c108d20c2c0fb82f705de28f42af84d9088e057430186010bfe17f418082fd10ea1a0c30a86bb07a60fa447588f111fe240c295852d0ace23bc43b888306de06940e980810456237c03d88550eba011c49348f191d60f8c18586030bfe17f42b089010a56359447848eb87c60c2c30185ff0a5214d46b385611aca23aa6b3c3e30616180c30088e91acb0dbc1948a0690eb09cc0ff8d4110e921e636c86b890eb083c30085fd10ea359c29688791aca21da43cc20f0bfe17f42b18d6510f1359e30186010bfe17f447f8563120121d610786030bfe14a429b8d670ac6359443a4d67841e180c30088731acb06940ad89be92f708cc4bd4d598a5222aa508c4d90c0618042fe84f7142205940b3817d0a4e0d2c19785330a7622ba2b2c8b11ab2152c2a885c70aca28f26b1c1d30359358630186010bfa22cc455852f112d15965288d4702ba07dc17782fd048e111c2b286110cde06b40e081668acb18042ff86810d7207f42b283d29ab317fc2fe85cb04e635626afc3d50402357635d86c70d05356e0e281669ab307dc0ae86010bfa0bf417782450b4a351c100867f0c1619ac30185fd02ce14dc29688ae9a8f08d46a34d57830605926aac6010bfa0bf417782450b4922c622f8a2a8acb15942b388b09aa719ac305867f0401354612285a69a9f349433f4d4d83fa352e33f8d498c1619ac0b24d478466261a6a2c2350401350e33e86618e02198203dc30105de06dc02d81a903a601ec0034d41842a07fa69fc6010bfe0fdc2bb4d3d8db21a0269dc6ed0c1934e604e800f011d34de2c588769a6b16244774d338c0217fc10e85789a63005c0034d2f8e021a62696c21f0af134ae33087010c0934a6007800690d71c0c35248578c0217fc42b88690ac621aa693c41b0b453496381866a9a4718042ff85fd0b4e168c10184d90af1) (q (ReplayFast.packedGroup 6 0x18c2389c4c106060bbc007812e8cbb1c4c32e47278022001a0efc25703be1c9c00346eb8e061baa393c6010bfe1374271857683bf17f426784c107c60fdc393830909ba13840ef8a17147a27cc3dd841914aa102439447bb8c0217fc2fe85490b4616942bc8405045a083c1e887ab9aba07f23bcc2730b9629623bac60f00051d5e4c089f305fa0bbc1248a55046e0762393c257000d017e183805e8e4b285c51e840914a9077e30085ff03bd1b96285884a8dbb13bc0ac45278a0e20ea052c6010bfe029c05281e284af0044009825709b2136c3ba86010bfe17f426784c105fa0bbc10f820903c609341fb8d2684af095c29386010bfe15e405585768a8308a427780ad003e056212bc54104ae02d22a0c6010bfa133c26082fd05de0fdc12b80110026106c2a084d909b6168c3ba824d0411150630085ff0af2149e2a7877484af087c3ba405f88021c92012c0250c0217f446f85ff11c20bf417b805f04ae08ac2938a5084af15040be82570c0618042fe84cf0982139c28f84df09ee13d469f8a170832295451e840911b5150601289bf04ae17f4393860111be17fc470854111b2158452881e30e4a37541078a07069600341db83168a8300944df82570bfa180446f85ff11c20f8c36e8a07001a1504107856314a2139c2bc854b14b11b7602f80250c0217f446f85ff11c21a2443f85630f551a2617e82f71b1d15ee1b383248a830c6c1dbcdc7029509de301860109f2065428f405f80be00e412b86010bfe0edc52884e703bf153c696405f84ae140c01285fd0e4e17fc470860311ba17cc26484c106060c0417b82ef037e21440ef82a3120e15ec3ab805f07761eec2a081110dba1b9406b80070c4a18843448633001e1dd404c8981025e07dc14688091172047c13b477593e60bf4177801113ae09144c08687846607622bdc5fd06021c9c26983031a52028a292c1cd02ed095e2fe87270c02237c30188dd1496141428388c7107a008c0034025828618042fe88df0c0623742bd85050a0e231c41e80250eae149409c8775029e21fc30085fd11be095c2ff88e10542180c46e8507107a141446382170d0e186c32080270ef210cc06647ab880229423bac52514a21b7e2778a028a4b17f430088df0c0623742bd8505118e141c41e80250eae17fc47085630ac221fc46c814f10a2017c292457b8dbe292c2c085fd0af621fc27586010c06147c27a82fd05de086c12381d90ea727cc6a389d68def17fc2fe823514c21b862e5829300f51b7e0cf8a4a8b0313ac301860109f2063428f457b949613ac30085fd11be17fc470860305fa0bbc107856314a234cc2bc89f309be152428f8a55031a275c123823503b1149e2b1887e8a4b02ac3dd43b78c0217f446f85ff11c2158c2b0887f11b202ac05487bb0ef204d423e82a5020a10cc12e80cd0767195c384864080bf03f40d7804300be249a1d6c52709b214920f1c58109b615ea0ecc6030c0217f42f988af11660eb444683b7085e141437b8775026e09740ec884f03be0ecc2a041d98bfa180c457860111660eb444685050bfe22d418082f70dbe158c43d8a4b03c607640df41e38c0618040a9814f0a4d07662fe8603115e180445983ad111a141452586f70eea097421783b70be60c0417786e10a8207640f181e510ba20cc3a98195013a074a370c13707670ecc37046df8dbe294237bc6df113e17f430088b30bfe22d452885631bb11b7e44f85fd0c0622bc30088b3075a223428283b70bfe22d42f9855f1bae139c28e84df0af21bdc42781df0546150436f861b0e0e176c23e80ab0f551bde6eb84e70c0217fc30183ad0a3a137c2bc85270abe227c2fe830105ee053c0df8dc9007217f430188af0c0222cc1d6888d0a0a10bc1db85f304ba16dc37b861d1b9e04dc31787ab009e1d4c0f2809a9b9f17f430188af0c0222cc1d6888d0a0a10bc2ff88b50be6373a6ecc0a910f5227e2ff85fd116a1804459889f0ac20eb46eb8dd514a1375e2fe8603115e0eb44468601116614145254dd58c0618042ff84e70aee137c28e472589da0ca21d6c5fd0c0622bc30088b3075a141c41980230e49224604d862f0767187432180cc875b17f430088b30c0622bc2ff88b50be6292c1ae83671bae0eb4370861d0dee22441d9889f0ac210ac2db43b38bfa1804459889114960d741b38603115e375c1d686e10c3a19dc5038a1706960f8c1d9842508661dd40138833030e00341988319113334bc351489184b6097441980270ee90ece525835d06ce17f430188af1bae0eb4370861d0dee190c4838601116617fc45a85f30b6e16d42b18dd510f6032c6e443ad8bfa180c45785f309a61324260854107660eb41dd889111321d4c1c4809d0751375e0f181e5106600943a94dd58b0617f426784c114960d7450b8421081e22926e9c013000d374615085da9b9f0a9423e85b70bb6373637a8dcb8e121c1a6e4c0a90ee91afe1f586bf0de9371e332869f8d8e1a7a311c6230c913716081865b0c421c342ed47258e4a001a6e1c2f705de01ec14a4dbf8aae36fa148c55905220832699c4ef0a9e34ca6e0c3d50d73000c35c86d90c1d36fe2ff85fd0b92118c03d46738ce622ae45583309b7b08cc4544dbb8bfa12a426b434986120d226dcc4c1075136de17784c1025936d627483289b5704f46d54db3861a) (ReplayFast.packedGroup 6 0x15ea259c4bb097e0e1a23dc43709460efc26b442f800623ac074442b8aa2172a212c67302c90fae0e681ac876b256c4a985b112bd0ece2ad84e483bf154c0ef425b84b6061a1d7c37f00b10eb634b86ae872b1b44319409783ca0eec04b41df8c0217f427a85a28207152427384f509c902ae18483590649029627684e4809f013c3e187b901ca1e62027c04f10060374461407d89fe074a028c31d0711013e06f80db103d009630185fd0e56374c2fe86030e56001c2fe86010c0623fc01287c500fa013c0528781026e17cc21988090b06133c26082fd05de004412684210769013e03e84c9009e0bdc18185fd0c0600943e2811109a6130418082ef00a2003c00880130146256c3188833025e1d6c410806b11da0e8c146846101f501f62fe8603004a1f142ff89010c0223fc2b08563015500962ff85fd0c062404152847d0c0223fc08188f3004a077c3c0843300f9077e01285ff0bfa180c48082a508fa04d42f983ad1b89009601286030bfa130418182ef01ae04ac41080db01ba231447e83950f020eb40ef8a2e820700942ff85fd0c062404152847d0c0223fc2f984c909820c0c17785610856040c06b812b1042037447e84690796175c385861d075d040e2fe86010c0623fc2ff89010ac20a9423e81350be6371203ec13504ba03341d98102804b17f4300860311fe01f4479842b0bfe24042b0802501ae0a9423e813501fa1cac2f98103000e02bc32b801f0042186c42585270dea096c2db407d804a180c2fe83eb11fa11844c084cf099201f430185fd0e56133c260830305de001c0078013025e106c41088f701721e041d6840110650fae223802501fa180c2fe872b09820c0c1778d6701ea04bc042800681b30bf4177824509fa0922012c6030bfa009447e85fd0c060bbc26083030256208424a80dd0bfe2404152847d026a040c32a86250d86112a012c5ff0bfa180c48082a508fa04d401280d90f020eb408189ab0cb6188438684b281b300942fe860305de13044c08303025620842ff89010c0223fc26784c9017202dc47b81d907d6036447983d708d610742cd85ca81b3097421982a508fa04d430085ff0be60bf417783e30ac226ac08181e3043e195c06c824887d726042fe860305de1304181812b104202dc05c860111fe10cc01284470bfe2404152847d026a09cc1ca88f30ac226ac08181e3043e19644ca861d1abe0ebe36083ea804b17f4301872b004a001a1cac5fd0c060bbc2608981060604ac41085ff12021cac30088ff0be6133c264843304ba02e405b88f703b20f5c20e85830b42166c27283950abe158c201888109e2080c3444395854a11f42eb8dcd0b65036630d85830dea16ca03ec1df080500962fe860305de13044c083030256208408a804f0e5603641ca802506e201f43ad8045001e242a1cac6030bfa0dbc1ca88ec81b3260408a80fd001e03641d6854112b5036630185fd1302036426983010606013c051875b022a242c01f80030c1e184434080db01fa1e0405680b7041e086c0fd893c872b17f430182ef09822604181812b1042036c46280d90232045423d87050e0e189430d86b10d96003c2ff85fd0c06240423e8135009e180447f85f309a60c0c18080a3121624dc3ad8009075e000c25c83950c2e109421788aa88f717f430182ef09820c0c095847b104112ce152847d0be6157c2eb447b930217fc2fe860312020a9423e860111fe17cc17e82f70dca176c440855f0456080c1d681d9016e1e02193c4f1064d0ed647b858903b10cfe30085fd09fa09042aa85a485c71b8c33c42a3836e055a08fc6f90c85032634882e4809f013c028c5fd0c061c4a027c5fd0c02180c47f811f0f02097421980390bfe240417b805105c60a9415187c510a6041c388804f004a1d6c1da825680a317f4300860311fe047c3c0825d086600e42ff8901019212cc23e847b0f8a009402a805110a61d6c0ee8257826e2242082c6430df218ba064c00f019102ae47980ab1101032651585fd0c0613041778303025e208430088ff023e1e0412e8433026e17fc48085f3020a0dfc12b88f7017224c406486410c86186c30e883b0d221f14083805500a2259c429875b0236077417242578bfa180c260860111fe047c3c0825d086617cc2678013083610841e5858304ae157c1fb85b30d7e23ca12bc01309a620f46dc8d66820b17f430184c105de0c0c0978821023e1e043958257020a02e447b83710bfa180c395833f107a0dca082c5fd0c02180c47f811f0f0209742198137007217fc4808983019215842b1864111e6220430d80ab0cae04143e2483d8bfa180c26082ef060604bc41085ff1202180447f84cf08360f5c23088f30ac226ac4ad811513051c4e3958006875b17fc2fe86031202180447f85610ac623cc0548880823f00e430185fd0bfe2404395860111fe001c00f80210e26006c007884b075a149c410875b04b624144be895303c2047c08a8d6d1346041c3e2483b89a6132432b810500720e22419ca1b1306180c2fe84cf098228fc20d840b11ed202612e85b3019a1eee37e86478da2191a394c015000d041615281048dcb158c6e8463193ea276417e82ef0c62260a343c621026e191c0664631848a1a1a293c6030bfa149c28286e48a4f180c2fe852711a901f62698303060201f4051461f8c3e))) (q (ReplayFast.packedGroup 6 0x130420c89d10eb60ccc35287030cfe1ad41ea83d1088e078c0ff82730b9a27820f1c3e30c0217fc10781e313b216c42b388f88c5b09cc45446219ad6059a19ec5ff0bfa0a4c19e85cc8c3b1d4c39286248c230bf417784db0c3916ae10a81468b1b106c2d5458b8d8e18b229dc40f0665149e2aa8d26863f17fc2fe887482db134c267831f06d900762708dd30e5600740b683348a1707144ee45098c0217f42848d3503b114262c2858b112d0ce614985ca866b1384003401d803a1384393401d8e92018418082ef03a600720b8c5b10b190366301864301b2142c28388c881b3180c30088e90a12232a00ec0d90e92018427086030c0217f418181a902e2007427b84fb13ba29340e28679066a192451983710f8625ec6db853b0c4100760b8874900c2134c2608339003a277427a83a90f0219244e9401d867205c40d680d90e92018427084d3098236fc00e8dc307521f0c3cc86490a4e03646df8a4e803b03646df833902e206b4146801d0a4f13d4530401d8982134c3a4806107520c0c6db801d0cf21d644d1875d0c21007626084d30e9201841d483031b6e1384003801d0a4e19243ea89a30ebb04544be452786061d240308db70c0617f41c9853b133625d408a87da867306b43a4806109a613043ec83a90f02149c0d6874900c20c0c146880c82e303640b8875d09ee207c2c4880f067236fc33c89d2903f160c17e82ef0499203e27b8589067219e452747c388c20dd23aec1710b060bf4177824d0b06133c26084210b1105c60d681710fb2149e293829313c1149e17b82ef052a1d744e6417182e213dc26084d30e9201841d481ad06060a346db87d90f02149a2c3c1b7071105c62c181ad0e92018418187c30fb214cc0b88587052620366db85279322184408a896a82e30cd429381708fb307143a447c38b0614023aec0d909be1bbe2ff85fd0d13117c2e4465b8db21bba324c6030c022094434850710cd188601288770a0e20aa2c3c1c513c1149e17e82ef13a62774293858b0c9227846b28246867b119403d40d981b213846e941718e92018427f82ef0602074c27d84f705fa0cd419e862113a629340e28589048e1d7452740d9899e130406c84fd08321d2403084df0bfe17f418184c914b2172c2e4829308d236dc39284e10982134c3a4806107520dc427e84f90d1205c40b585870eb2196c1c9852f0d5e287a3acc39314251a263a4806103521a244bd806d101601a43ac46b18c06180447188e50fb220fa340c6b111cd161e30085fd11ce2394449858714a901b603680750e8503663e1868101b119e630086788c87180c30086428f871d243e1863310051f0e3a4806105de0c040e981ad0d020a4c3e18dc30f01200e03082ef0602074c26084d30752133c20c8a230726176a319ca230c6629823adc75b13b91bde37b89fa8f871a0426f85ff0bfa172414984471b8627243e189dc8f030e4c4e446898c0617f4432886d0a5e21c2340c4c1099e106c3a487810982134c03083a909921d74177830103a606b4146846b1ace1e6426f86010bfa169c691868104061a2442b8a5c8d131a240e289c88d13071434447d98a0e293a340c4c109a601841d487990bb519e633c86811052141441147818f021d7453047c5851a08323adc9c908122742310c6010c421d6a3e1c88313a11e0626784c108321d243ae87808f330e4c506478180c20bbc18081d305fa09344f081c50b111d7626f85ff0bfa1d72319c409148d18863008633112a18823a4c4df0bfe17f43cc85c90f021d2422f894c8e931e642fe84df0bfe172c1478781127a1d2427e895f09fe25142e4844704e625442048d5f046e24c23dcc67f0e061a94197479992c61e063a484e10e511d6e31988d10a0e20e23a4c4df0bfe17f452c85cb052601ec4eb472b89be17fc2fe8a590b961724147829300f61cac4e6845f01b11cae2fe84df0bfe172c147829300f6270c4e485c9088e09cc4ee89cd08be274420487531abd1c4e298852f0c491c2e45381668e0f076429788a28e0b0e2c6b340d98c0217f426784c101b119e630186010cf11bd60b386138006184c33846e38c061b8a372c53111d1176e30185fd0bb62192371c8a910aa0762361c1c11151036606c841b0b4d1b0630085fd004a23ec28288d28d63224c2c388e48d5f180c30088f50b0e228a319c603108a225446745278c0217f401285270c66142446b468992d6102c4e846818a0e1424431467990e6209c28588608cb718042fe802511f6141c424465994c2288c30184cf098210844c5840f046e228a32bc3330cab000c35287030c11192630186010c9222744448507111519263018601105e20c4282882c8c8721044218505106d18ce30085fd0a4e2132318ca23099e1304210898b081e08dc44945898c0217f42c4462b8c06180443488670a0a217a2edc8e70a62238a2c4c5db0b12161c2c288588b1317f430085db03b216244384625915a059a310c505108d1876126820c8c37138426c83248a7714bc3a4806b0fb114ce29d85330049184630185fd101e203429887d48c1f045403c80031a7618aa1d6c13504b203321a8c0cd06a20eb4324456b8ad615cc27245f383e2028a2edc85b1a6e21ba2ecc0cf016516861de8da48b370f0c24084d68af70f2405145638bfe09ac2b785be8ac30a942ec454189d2) (q (ReplayFast.packedGroup 6 0xc1c2a04375856a1c4219fc18505ca1a4419ec6f90ced0c0e17284b91b361a5217bc10701f1078e17286970d29077e00b834883b3027402d416f875612fc1d240d983b203642fe81e30aa617fc45885c881b318040f1801d0bfa07642a985a5061a134c26082f705de28ac06c833f0b1a0ea43e18295035a05bc00340d981b200740ec81e30aa60c3451584e509d218042fe85a503be134c26484c106020bbc4b78d290752074c1b88375035206b41c483d700aa080c05a4247806e183a0f1c1d903c636fc2fe85ff0aae172422f89cd063e007426984c10742133c17e82ef0842092432487130d61078e0ec830d0e4e288c0f182ef05fa091c3a989fb067a278213bc1c10359078e0ec830d003a0c0c26984cf09820c0417e82ef0ab61394308828d000e1084126812b001e0ea40e981e312be26bc4c3850b072604543ea41e38a1214cc2c441d9803a18042fe84cf098209dc2938a1703c60ed413b830b0982134c31883a906ea111c06c81d9063e133c20c86330cb228f4392822d003a180c30085ff0bfa357c2ed827302d2172c26d851e8cb327e444189ec8c6718c426083b50616134c1d48375088e133c20c85090eb918c606c863103b116061bf81be876b076413b831f0cb21c4c26984c107421d220ecc277063e0bbc17e8247099e130420c86030e4a1d4c0ec8529114509de5118581076a036400e86010bfa133c260841b0b46136c13b4631803a19e21dac3b50b03134c26082fd05de18cc1d48581049227ec5308963072618c22c0c0d90d02160426084d30c660ea418184c906020bdc1778a3706160dc41ba846b051a06ac0df8055025e03ca340c6330dc519e60e68015032a05da319ca370a0b0c2c694442b84e60ce60d781aa83c714d4295802481b3285c28281e30c0217f400e85530b4610142d2822d0bfe0c0c26984c105de036418f842b0b9225bc139829308be04ac1d0816d0e260ccc35287030cfe08044f4416d839a005404940d9949e1304269850503c6154c19c801d12de16341d4830d09ca18042fe85a505ee0bbc51b87c306e20a540b681ad02d21d6c06c458d861a1ca219cc1e306720cfc4f04585851a06b2282c1e3003a18042fe84cf09821414293c5511a4d141626784c10836078c29385fd0c0200742d184e30982134c28283a90b0a0dd42238a471316258c20586e08b0b17f430085a70982134c1d48713148e262c20586810bb5149e19c89e08a0b078c00e86010bfa133c2608505002a106c6cf85a28a0b078c1dac5270b19078e2ff85fd0b0a078c1da85570d110ed60f183390e5627820f1c585061619e41ba84470dca078c5268a3912a60e4c44141e38b0a0c2c33c83710dca078c31984cf0982106400e86030c0214141c9895112be102437b852f11ea0ed43608d848a0b1614282830b0cf20dd422384c1099e10643ac875d94861c943f7475b8726258a0f1c33903c62782372c50506721b9432c81e38b0a0c2c33c8371099e130420c8339003a180c30085fd13a627743ad81e30d8213942a589d90b6223d429488fa8d8305b429a86c08dcb19644f046798a0a130426983a9071619640f1c5050672274c0f189c28a0b16141858339003a134c26784c1063e298452789e10cf2156c27287290752258c1b8839302da1084282467986720c7c4f0858509a6130431583a90c67258c1c986328c570c2c39445858672134c26784c10742273433c86590e2628cc21087588a0b1424301860101b214140b485db0c561614372475985fa0bbc12485088e931304267841905fa0bbc12486b18a1228ca319c4cf09821064301860114c2293c319850911ca176c471850702d220fa340c1690d61142628486010bfa1a02395c30d0e4d141630085fd004a23bc28288cc8e271e644a646f78bfa239c1c989568dc30e4c3f74659803a0bf417782490c93073400a817a8c3b0c2c27243398bfe17f419c84db0c3a1b84511461d8c3a192452c461d8672136c0ae82fd05de0ecc123861d1b7e27ec37b833d83b229844c58659081e1c4a03dc33d00f518761d984cf098210640ae82ef05fa091c30187530e4a1cac30e4707852606b2371c6331006258a1d9c31f14b10ce60ae801d06720ecc4b7858c8c9301ec149842b8bfe17f421543b38672007430085fd099e13042aa85a308360c34272433986720ecc18684d3098219243e18d290751192619c8dbf146d0ece1d9815d00f60bbc17e824706720c3400e86030c0213942a68a4f13f6298452e82350b6235640ec43b386720c3400e83b2867317fc2fe864909c61d2438386e30eb20ce451146e38e921b8c0d6475983821872383c07b0e0d1d2618f8707861628da30ec15d0ea60bbc17e8247099e130420c87250c061872324c64902ba0c0417781ad1a52074a324c4cf098210640ae860305fa0bbc32482471b860a4c51186e303821d4c392861d8e0e1872371c15d1b860a4c26784c10832288c17782fd048e09cc3a487590a6616244fc87530dc51d6651184cf098210643a487250bb51d260ae82ef05fa091c26784c10832180c1c587530e4a1874395c1d90a62228a33cc31f146d192614684c109920c7c23584d3146e0dd46948db88c8721ac33f4527803a18042fe84cf0982149a2c6c01d0c0217f426784c105fa0bbc122858c8acf0a4c2e641e393ba27242ff85fd099e) (ReplayFast.packedGroup 6 0x1ab2325c4350c67128c03d45ff8ab2082a078c2cf094203c409545398d3621ac692832f0a72058a2f3c2331089171e0f581a8896f12c425a84b7058220b22cdc26f0bcd159e0d681a9055207c40df44d7856e0eaa086c10d015911162228526899f138426e851e8983117c1b9447b83520b340d544578902121c1ef43b38c5218d403c86910189007600e880c860b007422b4301803a166a17ec01d08f50bbe00e8da0825b00746d540d9803a18ca03dc01d09ad0096182801d945629643778a3d14b200740128a2b061613942a88a55076627cc52c80d904e628ac2b3807b09820bbc4eb83eb025a255c2b389a714b200740128a2b061613942a883b305fa0bbc2678249130210342fe40d99456296400e80250616139418085c701b2359c1ce82ef0ace1304096855107660bf426782490c96255c2ff89a68c9710344c045ff930217f608a82370fcd0c0652c80d9145606b4180801d061617f426783488bfb28ac2ff8a590bfa173406c839d0716111c0d681c10ace255c4d3864b1301159e52c8a2b0bfe17f423285669157111c38248a786ee0e2c1b8489f84e606b244ec0dd0f6d225e0198614876f0edc18c486d86fe0e923e8c17d02b11b2624c82c90d91133e012801d099e13043e8886d09c922561f486588ecb1e3c05b876490e31e1c05c87608fa3009443847cb8f061f4406f87ca91230274015488d852606aa445c08107a52226207823b0849220611981fc8de309cc37848579182036c3e04779806e215a012c02514551d5e26e80068c03003418b45c9838206a2294c107016900960128980863f0a3407d402589b6220451e8889003a18042ff85fd004a1694116852914b2172418f84471abe27ca294c4db0bfe17f43bc4025947a133c260841d09b6222401283b313e5009652a82fd05de07dc3ab82490a520092444c01d0c0217f4202840d0b462952407c00f101d22063778a588c9700dc325487f88c20dca43dc389020e03d243bc1bf035521d61bf837090e70fdc1ee4871803a21be2ab84e490db154420e4869861235f2433c011031600ba432c00d0635218e0c1816290c3062c0ab424f801a093a42fc52d07a12176116820f04111f660be87d890b70ddc18b48598db2359a377c5570ddd215e08a80788f570f4410a87aa90ab05f4423485382fa06bc4234851849205e2180c30105de005c00c81d2909f07140b1484d806e1852425c3091ba521266e585de908f00340a446639a92198a422c61302c9210e0c588408d0f1a1c1724841802205da41fc34f062e20f644c832e8563044415880b2907306b41b88089107120ee2ac8d7683db07b42a1483985ae04b241bc93f1282135a419c655065d14861a585208d2707043494831881a0f52417c409066520b62eb8dcb0d1d20ae20683d0905308b40bc4827846a0592412c5571aa9208e1f183dc87b310141f183d89043118c37c481f846e0802407c30d000d203615781e706091c0e2e885cb09061c0a404c921123e0c12401c9a1133e0c123edc23503f907ce0f985428fb3083c0ac47d5846a1d760b2817d0eb91e660cf81588f03196c337475d8dee05623a9c4f90ea51d6e5ca86e5881a1b923acc40906611d4e0c681768e93088c36e4725888e0f4a1e2c3c50b811c4e1e8834b080a0d1a388c3670b111c2669e8774855b17442e482ad0a651c0e15985328e030994269424f862e371c0a4424b849e0ba412543f187e20f7a22bc44f08ae135a37cc55707c1181e30383168def083c0fe46f19a7a0802376c54b09ce1392373c2370da51b9611d80c48dc713dc1ab83448dc308ec0b3468b8c6a031231ec65b0c79197e32f86f08c6318c434546d9888e0f5236ac30709d21392369c21503f91b461a583e31b451b361a783308d971ea41e846c7818618e43ba46c58c2a1a0c0fe46c184c20922358c22303121b72357c4f102b51a9622280b28d2f089c0ad46959a5e0c52349c22d02f51a46202838b06911a3615b85328d130854342c1fd0d03350c0a640a5860e152c052467789e20ca232fc08107a119661e8852d0635194e2a58a5a8ca30d64327c013005518f62c783d50bc6111c2e8435188620d4231dc5f9101104d609a8d60875b10b41d640258d5e00922b0c5f70ac118ce1338d808bcf18046c645b78bf216da2dac5f90b6917562fa85e68b6717e42d941398bee175204dc1390135033609b80cc819704dc06545d78bee175a318c6d10cbd000e34680028c4f1a3434246178d1a194a308c68d0c79183e36386508c131b1c31d46038e121b122f9c6d90c9d17c637686268bdf1c0437345ed8e021b5225cc6d30971178636684b88bbf1b2c25c42e58d260b92001c6170005176e30480028b870c1c00341218266048204cc1390131048e09981228b4312742d045c1828217ca2bdc1410af5025e09c80968b7f0c1c6da458d860e369a2c4c3071b2515162ff8d7e864b0c1c19240a38282028a088c13d02210dc61858370825f04ec097412b827604aa2a1c6030a891506301854286470c1c1914329860e0ca21eec30d07b90f6e18683da87b30c341ec434786120d1a1a2c30906890f7e18683de87c30c341f0437386160dca299c5ff0bc1149e30085c28a1717f42f845098c021702269c6010b7d04a609d8128825b04ec09644c98bfa17ba1dac5fd0bd90eae2ff85de874b)))) (q (q (ReplayFast.packedGroup 6 0x1cb609d813f114a205c05b877e8dc70c2c1a48065098626841e5844700c6139c26586ed09ca11ac2a7897f027604f420683d50d7a189c0798273103e27c21dbc4e705f60bb4124824d0a9e360a033c1d31ac9018e1e5890312ba00dc4d688c109a2130c17d814102760bb409f841d049226141db80630832019c21180bb0e59018e0a0813b027e018c05e8422883304ec09f876b0176202a1dbc14102760edc3a680630fc90ede0a0813b00ce01c439d4065828204ec37183b7038201940488909006a24cc2328960876f26841a486e306e20ddc1e584d10986111c20e841909ee26ac1a089bf0e9e0d5c49483b71231106622389a106921b8c3a084188e9f26841e58035006624cc23288c10ab91d060a0813f002206540144419828204fc20c89030dde0f5435a886b1a4a0cc41a5803102fa058c48a80331271106617682fb049a0f2c26884c30832050409e891b143a25cc4e3840d0476269a377c40908162612371c37106ee050409e83af1aa2240c3714349861626841e584d1027a132c09f810309ea0d2436a8403015d1b8e4d083cb09a2132c20182fb027a0bd409f86ef12b200dc37189a88ddf132c17a89a10796134420184c305f604f426a813f088e0edc41b8037132e1b8e46086e28693111c4d085550996130c1e5855108d60d241e584d10996050409e83af08060bd417d813f1aa21b8e11580b0876f000449843498aaa0dc41bb874109ea04ec09e8001135627241a48929121a0edc07982731abe0804202868306821a7c1a58357062e24621dbc2fb05ea0bfc176822d0466245400c86ef0dc605e41a5891902fa06341f483b712250d2626884c309aa132c000803312b224bc1a4822d046624e400c86ef0dc605e41a5883702fa06341f48935076f08541db4349806624bc4ac83cb09a2130c17d8141027604f426a84cb05da04fc4e8840506920d0400c8357048a20dc201887107d200ec3a749d1827604f44e68d5e8e8315541e584d1098604ec09e874102da27244c8841b13a600cc497840b07aa1af431389d11387050409d813d027e270a4e9c991121224341e584d10986050409d813f0816106c1ea806b0d7a189c4e98423016e019c40549d3827604f44e8c9cd0401264648d803312851d062aa8141027604f43a0891b138e2794019894301220704079897304e636f23a0c555079613442618141027604f409f8741122a2704079841b12d209cc20589c31abd1d062a88555027604f44c88741139b09cc07947418aaa27244e68065125e102c1198d5e80cb050409d806f00e601943a049cd8aaa27244548233121a00cc49749c9922e00cc49d4991879613442618141027604f409f8091038203cc20d89911312102c1ea86b51a4a059c4e1c7650076108a4dfc4d509961b541c44903828204ec48149af828204fc01449ab828204ec00b839d0119269e3a8803b0f49268e00984d10282135409f836d131600c24d0ca3b134228a44d1803712a9268e23089a49343141451448f191e205224cdc141027a015a340c0010d0126560a0813d00b11a0634081fe932309cc0a0813d0382069402b890d122a36f448b498b85f60bfc00881a2930f032c08f80c893070a942eb498189ce16e4291497d835e05324bdc54f04111c26384820092eb0f8c10780b092df099c12f81788d2f06d434b472f86ba004c1a244238e8602dc397410587260d3c197409984ba10cc06581050131107e21184bd083d0b1e03482c7024525ae12e85b28c3712b409741bd86fe186a0ddc1bb037a0092296c3d10a5a0c624b3c39d06e1258e27e8d8692bf102c1e8495b87c602ba473c10701e51d4e0c5801109d613e43a9815910c205e4169825f003915ee008857b04d2098c473815890cf06dc0d5457b805215ec4334957872632324a9c483075525461108154929b13c46bd4945835606b40da81b103960092475c1b711d52506275893d89ea361a475c1a9035611ec4754937869e0c5a498c3e9115d249e25d838892430b6416881ac923f0b4c6c5490b85b2238a483c5cd120b17442a58532920313c447948fd91fa0dc221bc49b00f610dc21a832691ff0bf42518327086a01ea47ec4f10cee0dcc192843d093a11fc1df807a91ef0dc46b383450692236624d88d891eb11ec0e948eb836e0a8c47588f502b5212642485d691e706ac0d4815702b623cc15388f691eb0a9c47a48fb852603e247cc1ab035223de16688f583d20092479c15b04ce055a477c22111db066c0ac48eb836e0a8c133815a8ddf006437742af83160aba086c22702190abe0ab82af02b123a60da81a891cf13640bc42ab855606aa472c5a50b5a10e429348e38952142a470c011032205ca46fc4f90dd923760d682a90351236e13f810901e5236621b830091af0a4c07d48d5850206aa469c37d06aa01ea467c4ff0032233a468c1a90596098446448cf82ee09840d682cb1197232c0d644a7894e04ba466c2cf025d232e0d488c983de0aa401248c784c20092462cd8b02e5230e0d881a89163005445848b9828204fc00888b8918304ec09e828d01e522e60c58028916b050409d88b0916704f409f8d74915f22bc18d48b1839a022a457c52d07a5211620587ee905b04f409f80ae8ef7080c079406b828204ec09f877b0e5e01ac3b6480d8ab60f72377c4ff06891a4606283330c22) (q (ReplayFast.packedGroup 6 0x15b414c421d89860bb42c9850a82d704ec09e82bb05821fa40b4804e819304ec09c80db02821d1414d8767026204f406487c903c209640b5804f0f4e20642fd83bb043a0aec3f481691036141c12b825903c204ec09e82f505fe00e402187cb019a06fc322814305c6096a10ec259043905ae3b38259028204ec06d8745053604c42fa82c10439032609d813901b605043a28767026204f417a84cb02d6032416f825104ba09543f4881b0fbe145c40c83bb02d2013c15e85830b2e204c24b85d50e2a1b3c3b783b58ade14ca15ec13b027a036c0b4804f02821d141dd829b09a204c42b187010ede20742e6855f14be175c38685e50d9d05a626182ed0b2a142a064c13901b604ec390813d01920af415d82c10fae1fa40278169057f130c17682be82d305a426182fb05ea132c17f82ed075614cc0ee81a30a16167c32942bf8a16228c26440c98272036c0a0813b0e8a135417f80c903ca150c40c42998bae2072064c1310272036c0b5829b0192047c0668766852f135417f85190a8d05ae09d85fb0bf2206428b881a827304f417a84cb027e04e43e0853302d615bc2b680b0843b0784343416b89960bd409e81390f820eac299854b0abe04ec3c882bf02821cdc38e876709aa0bfc3df825d08660ed42a387bd03ca0eec43886ff05320a5c13a879d0f4215d4272816b0f36141c2db89ef0df6087430f81bf0072026a0b5c2fb05fe053c0d1816b03591bfe09e81410e6e0794219825d0bf2157c261813105da078c37f889c90e304f409c87c109960bd42e9c905075516c62a585d0876b04f426582f5075614cc2a5871d0ba2077626182ed0206142a09cc13b027a1e4415f81410e6e1d9c26a829d076a1efc52b81390a0607742e985cd086609742fb84c302620bb40f186ff0b6104e62e9825d0866295c2e685f7027a050439b84c30262135417f82ed0a8e1ef40f281e30dfe04e42d8c8710b6904e638785d3027216c452988a38aa2173a44fc119019522764b588718b06142a3d3c4d505fe150a0eec1dd03ca1e740f987bc876b174c1da85918b9a295a1dac5d309a2130c17d82ed0b220ed4269854b0b9d16462e9813b027a1e443b385910b2a1e9c05b85cf13111ffe0a0813b0e7a07943fe47b5827604f43ff80dd0f691da609d813d10e11d8e09d813d027e1d8c06e87688edf036c23e881c8ecf04ec09e813f0ede036c3b3451789aa0bfc28b854690e32274400424d84be093234ec69b0d3a21ac43c832f11560f4a41bc2d903a613f4285481783ce06fa40ac27d03551f0e24d841a8eff04dc099840b01811df632680ea8ed709ac2b885268ec300dc001474f87f20ff403d474d8d7a0f523a5c115017d1d061b983bd1acd1cee24083868e5b13c41fa83288df30a3410d82070416136c2c281ab02b2079c16981b5118d1b5614681aa8cef0c2c3e1464b839e072401246318416097c1064457829a10ac0ff43cf86aa368a193c3bd0aae115c2ab86f90c960f7a13dc307064d048627a86d480c70b9c1448921120d00f615f827b0c62048201dc03b0996130c4d083cb08d2119c09e813b052603ca01dc03b1342111c031838b007a0f8c1e7840b12fd182e30586b486df1ad435e8d2500cb189c1db403d8076018c1c589a1028204f42238065075e00f43f7840b121900f6031836f00ca19dc0a0813d075e00ec4d082f505fe111c19481bf09d21cb4327803d03551cb617d814102760bfc00789af1162068a032c03b00c60dbc4d0844700ca1cb41c58141027a1fbc205805912190f3e19987a9079d1cb601d8063006a0e2c4d084470e5a21144b2472d8076018c1c589a109860bb4223846509921fbc26883cb0656130c20d82fb028204ec26a82ed027e1bbc45888c1048a169c007802b0052146c1b6406589aa130c031803b06560ea201ec27311822724019832b07961344261841b125e102c4e18d5e807700ec01e806513221b8e00c824f8616001a032c141027622c201ec06306de265201dc06306de050409e86e312ce0194031836f12ce0bfc17681d313420bec0a0813b027a04fc22389950c9e23040d689c904e609141278909125e08cc6af872d10e202e401e803b0e7d1cb609e813f0ee200f43b046e380c60dbc4ca89c700c60dbc4d082fb028204ec09e82ed027e111c48d8035133223044f280f304e609144b982331abe21c401e803b0e95093e01981c5049e22a2327c64f006600dc487464f921200d44994065927200cc02c891480c7240c0318a4900ca25521dbc16704020d260e0889e80cb01940a0813d075e00cc492424f84662432032c37106ee268409d813d027e00042238065069200cc01b8919121e23044e483b7049e0c5a1dbc141027e0d2c1a7864f12350d261b8837709a2130c0a084d5099604fc0008909106e00d449988c113920d2418b834b069e193c4c84349827604f409f824f8d421a74313887907a60f8c05880f3041e09cc0ff406586e20ddc03184d10986050409e84d5099604fc6a88349106e24d41db8065049e05f44d1802880cb0d2c03243b7828204f46954349806e26942328a5680cb050409f89a30055018e18589a10796134426182ed088e0d240328063083a0edc37184f909ee142c4bf840d07aa1ad4435872d0e7614ec449823b138d1cee26a82ff0a861034297813b027e228c40a80b70ef9) (ReplayFast.packedGroup 6 0x1e040b84471888e0dca237c4470fdd11163558081086f0ccc216c38b10b1109e147811a876b06bc2e443ad871605aa193c45f09820c9c6b343958cd6058a1a9c66b07a10d46009835d068d0cf631a80c28607085444042e3851a082a170c2930ba10b7e11983b685930d240b342c7880a08b42d785a8858b06ac161c47b05290a9626d82a506e50b0634e8318857f06e446a42bd870201ea15dc46b009d0a961c082ac8543111c1bb8372853f102c1e886b50d6621ac697831b114e0cca14ec13706a10a660c5857a852f0c1c21b4271860e23fa12ec35311a5096e09b863a84b3072c462421d919e35e20f1c1c7118502ee21980ba80a313d402841e1802a14920eec4ed0802368a0c2c55b1aed032616880c882d713dc397416985b6186a09cc8b90ea504d613884448263122c26b41238ab6083208ec4f10649046e2ad820a8233111c20283e0822f0d3c30041018726071431240ff85d60be412240df88e212ec23740dd881e0cc2065c4d906f20c941df83708193171424f84c8817709742da409b86da00aa04cc4fd09c9025e2e785cd0aa2238a043c19f02ad014627385b90a3d013e09d813d01ee269409d813d012e014407280df027e1d7c26182ed009e021c285859d0b3e1e3c3c380bb12fd021e17a84cb120e295a027c2f50996013c299859109960bd429982be809f021c09e809700a203940a0813b01be1cc43d38793077607942fd813f0ebe04c42af80990f2e11d414e85d70e1a1b3c216842708661e343c787950ae208743c2804f04aa12da04cc13d012e0144072813b01be1c6417a84cb0756152c04c857509c9026604b805101ca037c09e813b0e3204fc2b580b0810f025c02880e5027a04ec06f8719027e130c17a84cb05da1244249878f009e142c26485990b3a13942e785330ae615d40584051828204ec26a82ff01321cf402883bb0a861ff2028c0970ec601443da843304ba021c09d813d01321e2423b81310136013c24980c90971026e04b876300a21ed4219825d010e04ec09e80990f1211dc261813105ea132c176809b0d9e1bf4386850b0b06032c2d940c98c46033204dc09700a21ed409d813d01321e2423b8763092211243fc843302761c7c26182f509960bb428584c90b0616742cc85cf09ca14cc2af857312d61afc3fb4051810e04ec04c8097027a03fc02880c90922124c3fc821d009d021e09d80990e3e04f417a84d509960bfc2fd85f50bee1ff402788010a8e077429940518276026409e8789012e1d8c26882fb085a109c21887f70ff21fc410e804f01ba1ffc02880870a12149c3b585970ada1f743f08769054209541628134810f03743ff813b0ffa03fc0a0873d05fe0bb409f85030a361f1c12c809b0c5e0cf40c2815d0a6214bc3e987f503a6021c01440518276050439e813d0f1213542658039008a01443f940dd89aa0bfc06e40ff8276050439e84d505fe0eec1dc87fd0fe2037628a85468193025c09d813d01321e2423b81310d9e12e43868623012e04ec09e80990f1211dc3b182f509960324065c55f0a6615843b440c9827604f43c482f50996260c40085330ade1f7412a80cc8133026426582f50ba6164404cc13d012e037426a82ff0132150c3d94099812e037409e80990f3e050439a84950ec6130c17a84cb05da142c26480cb0b0615443da843301fe11d43db85330abe03244b5859d0b3e1bcc3d787a30cba02f416340998132025c24a80dd0ec6130c09e82f509960bfc176850b0992160c2a880cb0f6a10cc07f84750f6e14cc2af80c912d6167441b859f0de61ebc03087a30cba02f409140ff812e1d8c219825d028204f406e8735077617ec24a813105ea132c36786fd0b66157c29985ce819704f406e876302d21e8c05b897e819304f438d82f5099611d423987b70f5a15ac2994099828204f404b80dd0e6a1d8c09d82e10592046c08b82c3009e1e8c3d381690f661ed41dd8098812f032426a82ff02d604fc0648777027222fc219825d03c204f43d881410eaa04ec3fd813103ca0eec065809701fe095a065c13f0eee05043aa813b0ff6046c08b8098812f04641dd81e506060b9408083950c8e025c08a80ca8233079408e8119130d04e60f080c9027e1ddc09e87b102821d5409d87fb09a20bec09882f50996078c09c825904a2095441a888510fa145c0b488bd009e0eec24c825b0a66134c2cd88570b0622dc23e84310d91096e09f8777027a1ec409d87fb0262157c2b8856f1176215c23c842d1091078606484d505fe17ec0b5c543117904e6064825b03c604e409f8777027a1ec409d87fb02620bd426582e50d1e191c6e581e1106a0eb445d816b0a66215c23e856083c3032412d81e3027205043aa851703c20eec45e425b82761fec09e82c90586013c0b4888483c704f406487b102761fec17a84cb053e0a9443e83b510ad078609f8777027a1ec409d87fb09a204c4172868f0c8e372c0f088b70b3605ac45d8479085a227c18141e18c8e10c4066416b8abe15b442b847d0bad04e60a0875503c2079441a8517117903260a0813b026204f43b3813901b60a6c3a280c9095e12d4258842d084e10c421988111026201440d816b043a013c12d829903c607840f287c9052e206214cc4d10276096412a87c90fbe15c42cd425b89a20bec09d87170e1e17542c184d30abe))) (q (ReplayFast.packedGroup 6 0x287440dc8eb159902662a480989033073446e83eb0c920b2c14a44c98c32132240ac4f90cf1204e235837285c30b8438346fd80161bf23c4c7890c2909fe13f81aa8ccf199c1e84811835e197e32f81aa8a4305f42904805841e05f46a642c9859235123c4c40d0f110b6e16d850a8f13182404087888a6f22a433f86eb0a6e163a373c40d07d2147c37347ed881a08dc3ba8dc10c7234f406280e5103d18f63f6863c9003184c6ad47ff846a356a3fec40d07a21fb611987ec8ff700dc5ad47f9806a00dc53740ef822a03ba3dac2330f691fde219825a8feb295c62c88eb15c51fce01b8b768e2f0fa468f466387d21e5215dc2ed09960bd414a82ba8293198c0a4462f835e070438b44c9830618ba252c4a509911e263c486e48fc300dc08a87e10ee91e7601b81150f3a1dd21a9c6e1081a0d4a3dac0370f691fc64ed88eb154d1fb635a86bd1a4a189c0b287d90fb51b2600586c88fd31b94370806f00051f8631c80c48fbf24e44758a6689330fa424c47dd881a147c40f47d391721f4a3ebc5b90af91efe57e87bf17e51b7e0db86de8fa70abc421818b10c205e40ac81e705a625bc01247d18fa205923e5c96f00391f264e588eb15411f1e47581b713351f0645a81cd04391efe0e286e0834f06bc0d347bd84661bd23c3c78709de13ac67147bb835e22323c9c1830f251ee613982008f6f185438047b58c2a0eda3d9c2330d891ec60db865f10cd1ebe07e80e88e1308cc38447ad8d060c0a3d4cb7109ce2dd23d3cce109ce339a3c9c613109d183e30782008c0711941b94191838e06421dac3b5108d178e10a859c8a7b178c29e43cd841e03f41e680b1018e0302170c90b08ca0b822efc5df0c06112a322c7930c891e8e01a8a6c8323072c0c845758ce205922a3c5750b950d261a482468827104c22c84510a8d1e8601b863a8f3f00dc599479d8be603ba361c1b710ce08cc32fc1a904e61b0a24cc40d046e197c0b844139ace12641b9435b88260d6c1a3479b9b2e0f4a18dc69f01020a86150831a8f2f0e744d588f68e271af4350871306311e5601b86f28f271a7c0408791854221923c6c2331ab51e2607183d48f0f30ec2738c3e8cbb1974058442b885608023c2c2650a4d04ae69c808b035a12ac167812a824f136c093416982d204a42e84781881622523bbc28903591dbe66084f11891187e30f84ed09d2346a3b5c39300f1049e094812702d217423b4c0c501ca08023b3cc4909de340a3afc34f0ad91d563af87548ec731e42738c7a8ebf13ac2778d1a8eab315c2738c548ea733ec2758c488e371c6c6874745979e139c5e846558caa15b239ecd03069e0fa43878bbc8e6f33ec2738d028e6b102c1198065076e1af4304861507aa038c062472f953a13c456040658c320192335c1150cd51c9665584e719591c86255812a8e3f1854322471d981a139c607471b89ce344222bc61508ad1c6601a85b48e2f060c47888628e2b0fa44af470f8ada1ea44af46cb88160fa4365856c8a8b13bc26d8465111a0a4c1b981b50a891c365d3842d885a1c0611983b78ce21a0c1db46ff806a000a37ec0350de51bee2778a9c8de71a6400183770d7a1c941b946d989da2b02367c40b0b691b2601a86148d7f0c0c6a785d68d3b353c0fe460f81de183c341468f88be359a345c40f046e1a42343c393038a091a335c40f0189197606380be8c8b085422b464188ca359a22bc6650d06115a08bc32f114e045a2f2c0370af604542f2463b8c2a18ce0c186650ce218be0a48623876a218a222c4450ce1175e0c185d6885b102c3558081085a15ea30fcccb09ce333221bc233086d186e345867e8c1715ec062807502cd10de06286390c6a1aa435a84368c03180c32045f9833625422fbc34f0ada1aa443c86a31a5e102c18b83770db20dca2fac373069e216a2f2cd6f00ed175e11981648bab031c06145d390be219211fc23f02f5172606080c504a203322dbc0370b6b000c2d9c6ad0d7a10da2d7c40b0fda15b22cfc8b509b2073432481e111a20faa2cec3430c4e115a2cdc6b51abe166631a859781c203122cac3fb06ca0c8a2c9c28f035516461a7883d022d15162a285ce8af7102c19945738816182c4af45719ace0dc42238377115d11be205887506fe0e2c23783728adf1ae44af456d88160cc20dcc1b9102915ae25d84c50835158e0d981aa8ac300946d484d108350a7e298829e8a8f0af403d839706e114c626e8dd28a5f136c141820d05a606b2292cd6706e2126c240846a895f2cac1f48b2489330e6c15e4175848205d214fcb5f093212bc14f451f9aba0f42087c2d300390176087805c8a371ab419845198f7207fa28bcb5507d22d3a0c7c2eb05f2063c428437b8596009215ec37b057914566b387410c65142626e87268323009411f8190894300440bc4191832205e2094c4a1025104be16b812e8a0f04fc09e80ac89af05f4116817489a70b64264429f96d22c545af8b53001a0a7c57a42a185420f4a25bc4b7029512e626d84d90b52169421d84a5083512de0be882903f900be0ca802e84df09bc29344b58f760332258cb6107d22d6a257cb6907d22dd224cc955064e2dda24bc45106e5124e1e88491880a0d42152cd670e820a942f483a888fb100c22080ac88f311fc243837288eb060c23a4477819e00ba23ac23b02ca) (q (ReplayFast.packedGroup 6 0x3c205895f0cb20abc3598377069619840ec8853005914de0c6854909ce13d430e80db0e6a18542b7868307c61f5c107822903fe306c139833902c1128607380e3085f184431383ad83fe030418bc20f018e02ca188c8a7062d0b1e2cb8200831b036c0c682c70816340c1f487150ade1ad435986bd006e18d46928d2f0c4e178c18c834b062234a426e83ad0eba1f221d6c00f18362a6c11985d511210c465918b1109d61d72163c40b006a1dd42b78dc10c720fa463882330dd60eb20c6c4f501b60c2c694818d06220b1c1f487810ade1e541bb8373088e166c1198b0b09d61f7a163c0db09ea0c44185840b085e1f8411982c71282308a217cb170dd229d2188c69502860c2c20582c71b0e16dc14f42c796f21f841198c80831b102c38c40db81b621a40c6800d0016036c163842f0942216418881391871128620682370a0614dc08a80c50c6a1ad41e883e90f0e163a217c1391881063606d886903190f363ce842f079a07fa1bac0190f810c4618588de832713e40ca84a0831b036c06b81f70622103411b87e1031a0dd466d8b4d002a13e40c9437589f20c2c3768374831b103411b87e109f2162c66b8b4d0dce07840c68c388a6f14dc1f486e70fba09cc1f58139161d162e20682370fc20c2c3f6858b07d21f742cc83d08b171ca45aa453789f219e45aa437590322d62188c0db09f20b1c1888ced09ce33641858d8519e10c461638cd907d2036c27c82c70b161e54620864516ad036e16380db0622002c006884b06e91496114849286eb139c1ba8c650a4a124413981ad0a9608dc20681c10dc230f431e866e892308dc2068537103d0dd656686df18810c4606d82c7062213dc18484e71b0a0dd420682370fc2147c597879718e90dd6273830909ee361464184e7061213dc6c28d0d0466139c18484f71b0a1e5c2488374873b1c241d6803712ba2c644758a7686eb1f845bd43118622147c6324311858e33a206dc84b01b503861f483030c4e1e4206dc39d07d207dc163824b01c2003400583cb083e035c18786fd081a08dc3ee83d1113609cc35a8635018a039406d88a10f4a11fc201843d110e06ac1888375111d1bf66208acd0dd313ac3e340e1873a0fa416386e919b210343ee83d10d6a18d463080e10dc91ba637482c7073a1c5c1e5841f07d207dc12580d70dfa103411b87dd0cb209cc1bb837308b220e43f380e181c21fb237ec2c7143a310427586fd10351c5e1f486e70b1633621cec84b03ee0b1c12585030796107c676840d046e1c8c38b8787187e1e64005839c8f331fb401a858e8e2f08dc206800d0fc234a45aa46e990960b1c67783e919b61a5462184eb18d61ff4678469587d2162a322c18d03c11496273879918850e76565819f05450b1e1ce85250c8a0b1c28187530d290b1e2a884f50a061a54273800d02861cdc1f485e30d7a1ba438982c7002e1a0c30a8037053d1a56184893c858f0fa410a856907a20b1c0fe413783c2073409b88ca8c8b0e7466a85258b3a1492150c6bd0d420a822cec013049d1496281852509d616741f487a68b3b1e9c61e858b801a1912292c30b1279124e0cf8dac86830f2c6b383710a4a111c1bb834107a60d2c34a86b2875b002c01a8708873b0eb468384e709d6137427a84931afa13d46778c4307d2003442741df873a14940ef449399d6167435e871709250eb63fa83e9075a162c66d8d0b061202622c5c6e309ea20d21d6c3ad19b6342c1848102875b13d441a84f50c3a1e5c2a48c8116f200dc08a878d038a19c42c583ad00f120d641a8cee83bf0e740ef4837965e0e7463547f589ea20dc20287f510ae0d4466d48598272310a42bc30b0e4d213e0fb80d710320c2c3ca8d7d16b11fd6683830b09ea040c3fa859d0d7a1a841e9844706e60ddc4328c588b3b186431388510f2e1674613878d16351676006859d0ec208545bc4797802e1e5a41bc857106e21a466d483787a21af427a81f70616026441b830b01ae07dc40c884f18b1215e68388570feb050c37e87f490af0c2c1e886bd0c4e040c4288c5907a21af400685d30b3a08543b0837712ce2de2428cc6b18860c0c6774837831a0a8c6be883700162b3a427c3d10d7a00342ce8761042a001c00c8b548e33002c38c4815988e205458847d58d521ab469e86190fa9090e20482428a4321ac692832f0a42058a29cc0e707a9064e45a81cd07d607840d4828903262322296cbcf022f00341a781830c6614e43558116855f00342964065881208d403285b284b30abc45c818b10c206c412c433d819a0cf2189c40b046e186c18988430b5e15b434186a9103e18e4375c0e50189186e20582370fda166c07380e30c36207a2cdc40b0b360f522ccc5990d6914d62b9895f0d6a1bac20582370a691e2660c89c711d62a7a2c7cc3f143223ac565451f8f121c02121c24307a21ad435e8d250c4e147c3ed45358a6a163a3e8c34f030610923aec2330eb9147e10781f90fa1090e204851f1a89074621a85a8826f090c0e8817a826704cc09b80be84b3096401247e98c2218643f441f58a4607d42a1484988120f423ccc2290f3120f64ef883c90871aac040856d0626257a41ec8eb15511e4635086bd0f2120de06b86270ec22d6464b881907d613f4139881f19e120d62a4861c8dff002c37f48298a9216e42bb481d9882) (ReplayFast.packedGroup 6 0x34f43b482330d5a1c3c1f18169183600342508654818305a401780c1001a311a060c12b02d20264205802f188e03045ae80370fc215bc0c681f908ad030630d813719fd01e63bf840b022a01e406085c9071a096c08f850d0bf617820b4c24f00220264205816902560d3c3af870f0b5e1b2c35186a90d5a0c4c2238d2f0c7234f437f8769045e08cc2fa80010ebe1aa431c86a71ad21a8c2f683e5069e0f2c1278d67071601e4007818e80f3102c08a85e500f203040eb825b04ae0eec286418f8fbe13bc257412b813204ac0178c7882d30264205824f02d20d3c3af870f0b5e1a8c35386a90d5a0f8c1f284471a5e35a431c8d3d1ace0dcc3bf838b06ee24dc2c880010ed208bc11982311366003c58581150bca01e42e4842f03ae061e323827505c905a61858099081600bc0958c1f001a16cc3b08d29164d04e60ad880502ad026642580990272053639384e109ba00143e941278c9207841f5813705961b0204cc139024e02640db8867035209cc0e08dbd18c10266093809900162b0a09cc1270132003461c412786160264006800b005e035c0fb83cb000e215c00781df0272107c125814d030e063c119865f024e136426f881d081a12442fe827302d1063e63484990325049e04c800d0016049c24c8c41036e2b32093c1270ca607ca093c3cb083e035c6208c3f081a361409385fc829b0264005800d10ae053209cc0990016003442b818f09b204e20c7c30b0132001c006800b000200bc187800f03b6361c0ef8115042e157c1f484f3031e2a7c43382730f36111c15242178326063e119818f0cbd07ce0db8aca83bf29ac58786c31641061e631818701b5076e04c800b001a05320c9c789183213bc633414d98d6053406dc2330cbd026604c80db0326006427f830903b607cc10b80370ec21fb438983e91a12077c6c2421783260dd45af41f381ae07dc0f98b65006e1fb468641f389fe20620edc193003213fc1848d0712c6076c3b0871307d2077e01b86150d06181433085db022a006427f8767096e06340fc827304ee0eca0edc1931a0e0c244b181d516bd064e0c981db006e1fb43da8c7283b731bc0c983090a3e34c45b141938612341c2a884fb0a621392075c3091a61036e66a809981b61b8c04c80eb006e1fb467440eb96a618ac06d409981b61b8c06d81370326036c07581db06161e541f48ce7013213bc61e41db826e0c2c1e58b0f0de6145c277809881d7036c09b80eb032700dc5a940eb81b604dc27e86f30c1a18142ed877507c6193433086351a7a064c0e08b53022a091c1c58d67088e1e74075827301fa06ac0d78161041e07e432e4193835a06a413981af0402135c423413789fa00540e688b5047e04da06dc84b18ca036c28f81930a3e08cc0f984d90f2e076c3db81df0cbd07ce28f81db03b20e7413981ab0f6e077e01b8035163206dc53b41db8a3e08cc01781d90f6e197c01b81af02922dca0ecc30b1a6105260c1814883271edc01b850516ad036e0c984fb03b61e5c0ec80db184213bc594879507d231ea0edc1d9032613ec18580d70c3a361c2a48c8107d20d043ca883683b3064c06d823309f61e5c3db865f006e00d458a81b714e5064e632823301b61edc32f8035031f30f40db8ac8830f30ec0db8ac6829b310c0db8ace827330f45648a1511d5036e06d8139029a061c06b84d90f2e049c0c780371651063e01784d90f2e2ca408a87950c1a35a40c68273035606b40d781c103ce058403c854103a607e4295891f0fd5063601b87751a7a18e41f181150799061e11984d9005e1e5c3db803716e2175c0c1866f029234f4215413981b633ac63f83cb01ae13640ef87f30f6d036e06d85510272053663287b7006e14145a940db81b61524675813989f6187206dc0db09f61a543cb8c81030e1eda06dc69519dd02ee1e381f2805f036c05d84f903ee065400888410326063c169824904ca098c014802f0792001c2a184ce81b706340a6800d0016000405d84f901b604e40ca8193045a102c42081c103c231340ec8115018a18dc6b4876a83b3004449a8a65057e06420a6c14d01b6186c05d840b031a13e40ca819303c208b43f08b62829b063406d80bb09f2102c2818139032a0044420819303c208b43f0881512922d940c8814d09ce16e40288523078e07cc46a414d9296251c095840b079612c45b0895f0ade08540a686bc83ab00542cf418d86161c9c05d4187806e2de205dc50301b604ac05d8187031a13ac00587f1033e210c11b81590d061bda0c6c00d184a0c4c29a41878176036c281812b0c3631cc185840b0b661d846948b2c8257061c39a40bb81b604ac05d8503030e00340058c1b09d6067c1518aa081770c2c69480db0256002c0068503030e0c2c081818d0e2a1acc2f786b70c9a1ad431a83e909ea160c20581d509d62c2c08a80c5018208bc06381d90ad202ec21984b483b3000410781f90f5e02b20eacd87107a309a0c6caa50dd2308a0c3c00d081608cc42186710d06059c0b2820103fa075413a8253030e19ec33a86471b32085c38a86cb0d6a0d3419e414d8c220d0c313814b029a0b1c0ff81db045e08c413a833e8257036c39a818d0a92139c27a80d70c3a14dc01b803516462a842a484e709ea18744e5800f013a1f1c60d81d907c620a43eb82b3044a192c09541d9813a))))) (q (q (q (ReplayFast.packedGroup 6 0x185435e868307a625d40ff43c9828204f402480410e650f1e50482ed05ea0a5426184cb009e11b40d681c106e20e2c01d897f028204ec09f83c713260f240058247127622c44d589c113ca20cc224834b02fa00c21e4c995122d0f1e17682f5052a130c265804f08da06b40e0803b12fe0dc41c58141027626c44ca892d0016091c4b088b10f7a277a02cc141027a01621b6c04f06da11b21d9c4470739016602c835113350db609d813d01e50d76230839c829b0d2c13d409b828204f417a82ff075e06fa046c4d10996362203ec00505fe0bb46b2807d061214c46b9408b932e24fc3ce897080cf001417f82ed00cd001600284e11a5100161ae800f028204ec45882fb027a135426582ff000a047c42589af011a068c2608d5109e20e22002c09b000a26ac4bb8141027622c409f865113560534007808b038208cc31683c8829b25a44e289cf005e0dec4c740058136050409d88b1000a27540a0800f027e04ec458802b069602340fb808b0382240c1c5849107661c0411981a501021c2c027848d1439026e1ae800f028204ec45884d105f6135417f813f095e026c4d7808d02fa068c015834b06da13c40a6896d078e2702257c005013726ac1e4828f13cd00161ae800f028204ec45884d105f6135417f813f135e00140d18d8709e2026a1d9c1f70766124224cc141027e0d9c015435d86ba0014694449192e612642488624876707dc1d9865e86bb0504007813f06ba00aa002c30b000a0232250c559051e08321d6c3ad13b512664c28969046a25b224ac28f0245124637780b712f1123e4b2840f13591236223897308be20c450743a186160c341bd848c811b130c0a0813b09aa0e84046448d8986132c185830d08d1051e0c1814688cf0a3c0274457923600244db444b8ce6059a224c61302c510ee354865b02e110be006814a885704f409f83f5015d10766c382ba8833256c1e943e786ae16221f2c4d10996100c41642bb89860aea1e6c0030a350f26261813b027a132c02780f308d102de205840f148101ae26184d5074604ec1d8806b112602dc40543c793ca22244fb43b3846608ec4fb43b18726282a1d6c23313ed0e7609d813d01e90e1609d84190fc90dee261813b027a132c07a80f30526119a1bac2f505fe16021a8c35106160dd46b384c309aa001c694801307510dd60d7837700760dd40068141027e181c302834b0cc221540184375861e135426585871379040611d840f02010d6e2058dc086a30c3c1a6c4d509960e121a0c22b0a0d0cfe1148506867b134409e84cb027e141c0578229080502462238273009d005e0458091002e0e8219ac3fb07fe01ea069c0d301650c6e2aa8208862f128c20e4313887e1a92172cdaf1192056a0bac4fd02e905e60bc81e902f50b8621d844107b9021e2758086858f004412242bd891e14ca152c1b1032e055a151c8970ae901764cd807b057a017214ec25f06f5043e12f8593021e359214cc0ad01661224088427789ee1392077c03701dd09d6147883a84cb0a0c6c8425b8ab60f7a117c479045d037e12d80de849b048c126811a84b711ac240837084b31314210408f81161c8404742538ab608220b9c01502e5092613e8206847f123c08842318a9a0f7a117c4350a29089623f8435093601ea0fcc1f91b45085e3a08dbb1acd084646c837d05fa359a0fcc32911b20f7a0f9cd9d01e507861bf832480f300cc400401b80f208cc3d8859d0036002c11983b710862b2203cc01b046601e40efc843076d01e600d824f001a004c61e401b803617dc03c41db87d20a8203cc1d70b3a01e20ecc2290db9075e00d82330b3a197c0d781491879006e216801a83271d0424683888037064c00d807982d208cc32f8bfb0f6e06dc0eb830b19d601e400341d7959200cc5a9419384660edc00d831b07d20764119865f036e1edc18581d700662b7c571819315b9075e5bb8b7116ea064e27b865280370574216801a832313f40c8418f802209620c6c30b1b0d05361858d7282570be414c411f861a21ba071c4fb06b5038627b8350818310343f4874c80f311943208293010a03ea00dc24f0036004c632401b849e004c61e824f0026093c007801b081a3384070802f061601e411987b70cbe00cc0e2878d115219bc1398d3d035a03040f381d302060b5c5ff88e7159901e65aa810316ad006e017823301c2003c03c83e307ce0f94071811f17f22d440198ac7020e14a4057820f003634ac342411f801e047c119878d0cbe19c40d7860901021a1406280c307aa0844095411f86162c045aa811f02061af41ea844716b2359c2a582e08257125422586010199049e22380fa823f08cc308862701cf030c18b81fc81c708cc3d983170d8d03065fe8acb10a2119417b40798f220abc2e986110c4e0ec406181fd04aa0a72017c02f029a01e204cc015000e1384093402f80f205a404c840b005e002c095834f0ebe1b2c2d788430d521a0c31c876904662a8436f8c70805f01e40b48099005e1cd4636834f0d961954638803509de1f2203cc1690132102c060834f0ebe1c3c36585af0d461a9c35486ad07ce0f9418984490bda35a431c8d3d0dfe1da4116822f023e038c000800d00f2063458840e3881616bc38783e30caa038c07383ac831b005419a8648823f026420580c1069e16bc3af86a90c72) (q (ReplayFast.packedGroup 6 0x4ec09f876d086225fc2e482790c7d010e4bf8067022a011c09e814100b20ebc024802309a2130c0278421002e04ec50e892b009610ac05b87e10e86011402188070f9e0dd445988b90759019e4bf8047027a050402c83af0092008c02780171286257420780030cae0e2c34785b3129d01660028949004628c400b804f133a00dc2ed86350ec21ab4505897f028204fc33580dd04760d2c4e580110055013e09f804702821942011c0470856008a024c0050c9d008e0118049009e016403380470aaa048418384d105f613f41208963014a13c404d85270b4a03240d540598046119c024404f8092008c26184cb08d2119a024c023008e0c1c0248a11009e13ec4d884c3099611ac02c8035146a01760238141027a0ebc4964059802e28842ed886b148a25fc2bd838b1ace28d2024c0470856011c51a813d027e12c419080ae80470bec023802309e20bd427683408047011c215802305761544023813d02820ebc17d82ed0092091426884c305ea135417f861d000a048427d83a903a6106c6b381ad035206fc2e285a7067e149a011c2fb05da01241228017008e0c1c4bf84d10986013c15d80051b0e13ec20d8023127224cc4a1894f0e6a24ea027c42b008d0126023830709fa10ac20e40238762130c26a83a712fe04fc1c2806b017a008a00bc017008e00fe1838726804702e43b940178046005c030803f008e04f40a083af132a25fc26884c305f60bd4265813f08560104234804f0092194420d8507015e1004046822b00b20a3c102812119b602dc035404985f60bb412282030a0d0106023842b06f5005e0118047027a05041d784c3099601044cd8005002e06941b640178986050409d84d5002d01060118047027a05041d78948807f04f40a08d510047008c023897f09a2130c17d8141027604f417a813f00820124004842b0ca2126438889b908ae106c007840100ba102c283893500d20454115803f0ef62632024c041008e25fc26884c305f6050409d82f505fe0bb409f842b0ca21264388801106ce202422b841b001e0f8c48a8031081624240be857312be01b41ca4041808e050409f8367033e00c2011c0230082249402488b305f60bb445c8244809304fc09e80af067e011c215897f09a2130c0a08651083601a41e4803f009202e40468770807f050409e87a5007e1d42034c97f028204ec09e813f017a1d9401f84228083008c020807d00d101764bf84d109860cac205841b00b901f6023842b027e011c0a0865109a2130c20d805d009304fc02381410ca200c445c88b30092141a034c047028204fc215865105da0bec17a82ff101225fc26884c30836246c20580688083011c01184f102860c1c4bf82fb05ea0bfc1768139008220b418e849108562024205840d123624ac27d841d066e0dc41bd4041808e010418e882c8093053c02384f112fe012420589cf00fa27aa024c04709e225fc4e3807d13c901060a0813b027a012439880410f1501260a0813b009200fc39f413982d204e402e4169804601a409cc047060e0bec17a82ff05da10ac2b0833b000d01a60a1897f05f604ec17684911172245c122891504661f9a011c04712fe134426182fb028204ec17a82ff05da04fc09c8009124610ac32880591012106c22b834b081615b435186a90bda18e40118743018a1db4128806902fa060c0148011122901a62878511077607942198256804704fc023814102720024328845705da0bec17a82ff08562024491897f00b20d2c2b686ad0c32102c26884c30836008c2e18046804705040118011001e2454484818310c601a43a34139808e25fc0a0813d027e10ac32889b908ae01641a5856d0d5221e4057809187c6257a02ec141027604f43a1803f0f1d01660a0813f0062262c015404780b2011c502835109a2130c26a84cb00ba0e22045c44701e901f6119813880b30d34023c07d008e265448c404782d211c44bf807d00b205a43018997067a24fc08a82fb02760bb402389e3011600244da88b9138a091411983c90fc5022e03e833d127e01640b48603132e25fc1b8838b0121011e03e833d127e01640b48603132e00dc02381af091a022c13988b30bfe11244da433d80fa05a402c897f13560dc41b984c113fa0e2c2238845140105a603e89fe809725fc3ba85f30095011e03e89951232011c03e805912fe0014446893f022a265a03ec07d001605a44ca891c82d30164260807d001600344ca833d122101f602c8a290c0625fc26184d506e60dc400284470076117c1c58349129e24cc0b4893b00fa0ea21a4c97f05f60bd417f82ed0122200c425835b133102461a4879c808f011c257404b822a03a404883e4808f050409d813d008e1e2c021873e808f050409d813d0096011c398405994120e8402c892c8893083c0b043a1946a0e8446084488963130c2658812889314144d88a0908920dcc223897f00161e744b044af828204ec09e87cd0f06011439c448d80121232248c8b31221123645989b4889309cc1d088b3132a0bd417f887687cb04543be860c878f0e2c32b43a1827604f41e389cd14120f1c4bf839d00760f941ae89e70742272c384800b00b224721d0c3a10e4d0f961e38a09073a00ec2238a3b07ca0dec4ca8917001604f409f895b0de50f964ca83e5067e1124005800d1221112609e813f0006) (ReplayFast.packedGroup 6 0x25630f83e1012a212c3d3409587ca1c741f783c50d421ab43aa861f001a136c20982e306961d1404a838b065a359c3f0844704661e743928273042d025600686050cc202541da8246812b176c31487750c7205f408a824700ee057c04a80bf018e00c2209c4dd0e4e1d8a1f7c4dd07de1c7401b8d290f510fbe30f83e189ba0504146871b0e4a1c9c1f08762878b0f141f2c5050f510d0e30c834309b610bc42e8164878b14243b1861f078a1c740a0828d0e4a1c6c1f0c01b0e890f163aa861f001a1d82146c4db0a5e0a321c1c3830645098e206889482f305e410440ef861236ca029c053078901d615b881680e7136c1318269041101c60d68d6704e6111c077406f80de07e406286910c7201cc3ba406f80de1ab4199807500e21bd2037c619000601bc0b343cd872614ea1e4c23d00490f1e11a83b6864f045419343bf88f210f41c7c39f00750b2611a82c8807b0e3c01e40f181e20fac1c5827306010ef6119823718490af615c82bc82db08d40b643bb868613220b6cd4b0da503c66b3816d01e20faa0fac1f50a3905e60bc820c8773120c299436d88c60db20f7c21b03dd07a60da81e88493100412440d38442034a09cc4f102710d7e23080de83cb13a40f242db895a0b6a071c01301c504f61af813c876707ac47a43b1973e08d45eb43ad88ba00ea1d3c2d9059a172a1d1c5cf093e172a1cbc4591acd0a6e240849b0075067e57d8b1d15d200bc58f40a9893a11441cb803a80f70d9c3888493033e02a2035c04f06f20df403d806b1acd043e24a810f084d0a361468585053606aa1d0c329064a0efc0a740a9815200c205bc025016e065e0cb8154873b08a405a421d8aaa08721cac43f04ad0e16146820686431a841a1869b1a4a0594217822d0641015e083805680cf0e6c1cb814f05f6019c194437b83561734245868c86eb130422f83771ace0e2c41f436d861a0a4c383800701f6020c16b84a68093012422c84b286bf12fc266841a86bb24dc44c86cc86230de401d42d190ea07842b283bf062108c61f9823080830e5c020417b8b52169416884a482f305e40bd896f04a10d462748004869b041c056431d89e2086c18e8208869315341a3c4ed00090d1626d82ed869e0bb4366434187320dc218bc347062e0d1219fc4ab011204ba19ec55b00090cee2ab8004866f368c19ac4db07b90c9e20686670dc90c86107897a860b122420142f9843e25ea153c135097108662ac830484230864108413b854e04ea0f4c1b1124200920b5c1e905f20bac04640ab89d2038438880ab02d610d424384a303ca00ea073c6391a7a039a13bc30904ed0c76165815b02b2098403e41d1887e074218ac6b907a10c4605e831d08b20dca182c28f042f082c10b820c829b0f8c0a643018a76190c40f40df87ea355426d837301be368a17fc4ab0ced037e18e80df07b5092618381dd01660084003421784be085c0d641ef8172082412484db0f8e05640f7826d053107be34b815902b607bc01242fd911a18bc38342fb864a368c1de814e85eb03d446680f885df06bc0a442ed880a208c18c42e58d561a7c171c311065d0b8623288fa85770cbc295850e8283136c230814107c10ac65e0841717550aa615880ae8283136c230814107bd080e26d82030a8d0a7624e85a106460ca41df84db07460f7422680468537082c318801c85231564148810f05c5037600880dc852f0fbc19484db07e109e6186830708fa02d212ac3b904a909c615482678512009212ec54d10e5095e1b1858884ab10c412a825684a30a9c1668024848b19042328293012d08e61b8804506e508be1f6844305c2136c6d1422b977e2e3410a8b96844b053c6d1400587ea001210ec7c505c60a342c28219042f06ac169801c84230a340d6801d0da9081611981f982ce26ec06241e5877a0d7c19241bb85e2099c14c41a5869e0c52002c00507b906464568162800b00140fc4169800a1f2a0a7c00506690506002822e827f001410b410f800a043a09ec005044904ee002829c8273001417240df800a084206ec0050321036600284128193001419340bd800a1d3a05cc0050df102de00281ba814700144a2409b800a192a046c0051195022e00288f880fb0014464407b800a0a5a036c00511e501ae002827080d300144804067800a097202ec00511ed0166002821c809f001447e401d800a0072025c005060901260028300808f001417e4045800a0bba021c00501b100ee002807a804b00140124023800a0104011803a80830de41b84023844a359a00bc0a30b82171a002c0050082008c002835d027604f451d808b002d008e02183b30009005e4bf840b0046005c6e040438046005c001804f0d7a011c09e813f08561064507403b89ee354a011c00500760e72002c023000a28d2011c0230086001452f4043809e0014510897f0086005c20780450cae0e2c02380050986359c21580de808b001401a805c808726c4002c023009e005c0238141027a01641d78049000a26642478043078e1a3a021c059004600140278999091e011c09e8141075e012400b85b5133d0016002802309a2130c027842100b2011c09e8141075e01240338043008a25fc00b87610d7a10ac507840d07a20f8c416404592fe045400b840f0096176c32b83cd0fc218d41c58239046e359c223879d0536))) (q (ReplayFast.packedGroup 6 0x3560b58035006e03520b5c00d0006104c0b58b3f005e2bda0b5c00d0d0e2f4a06bc3b30351022e266808a81ab29a40178a62805b212c06b402b805600b406a816b034503b61bf835507f60c8a011c4e907ce019c01140d7861634a41ca80d7037a00340048219031a00040ae8cb906fe0dcc22c849706860c8c1f1844710da21d41d483c100b60ebc0d980fd014e00c40d182e903a606b413983d31b2a03b20c6cabb155a02945658a7f0d7e0c0c563868309d21c44040818d07c620ac56641bd8a0a06f406b8219072a080c0f28239006e2d4459986bf15d9080e10c80a506c6080c3d08b33005e2bb211cc63b0c2a2ebc3d68c8e8407323c0178bae83cb2d543d08ce2837b035c1ca81bd04320794101823919721a54648423986fe13a41a0420386161bb467341e58432079402282031686321401b82150f662e8a101c6950f3e08e20f2c21906161bb41e58c9316aa00dc3b081e50aa2048465d8203054101161bf887506e613a402283248473000c0ed4203805e080a0f2cced0746324a0dec30b01ae1bb41ca8219037a15440908cb919221a5467341bd843208e40de40d781ae07940048ac886c72d0c3d08cb686830d041b141e581ae08e40f280d709be13d41c181bc86c70dcc24b832508b20d8c01d4239806a2b220f2c63b19c106f630a8c91078e33a206bc3950432035a065c0cb0471035e06b800d07b632e4065c4d9037a159443a80cb077d035e28280d719c21e845a940d781ae00341ed8cb909b206f42b2887503ca0efa1edccb90473136411c4339806e0e8a06bc4f501ae32441ed849706e20d5c19c836303790f6e1bf8339997200bc5d84239837a0dfc11c40d781ae21b465c83db006e176c31a8339005e0e8c5da4339992a0ce43ad43db96662bb428f8b56813f027c04d8776876b0e6c1cb4383851e164c6b2807507050e9e01b8800874718541e343958192212c66e431b96d61afc578426b801a331a106c23b0fc105d61208555011b0c6c106839504d60a0c124808d02e90e0e1d385cb0746142a025c55107ea0f746aa84150822113c0258343070507b62a681ec875702f42bb4399801e170a1cac55502f608321c7c20f0a310e260d0802886c3139c186893c84ef10042df424d86960772121c3071ba5046e08f828f02360932013c22903ba009c6d8414d89e21f542788243029a1d620c8c393038a06420f6c4e704ed05de0bb81ed00a10d0e1b28342827f155c1c4838707e60fb409f82ac86bb08d434e81668573168c3c285ac847f0ae411f435985e6074a1abc399071d0cd61fa833506510d1611c8324852f113414b433789e21f1a159c3f5066d04c609883ab05661aba0fac3f507b5022e1ca81f4808f15ac1bf8875008e0dca03ec07d011507d627b835709d207d21a1c3610075011e023813d06450ce65ca8b33022a2fa2198c81703590b4627682d0865b13dc376431186fa0c42054c37101520dca190c557089e0fc218cc4730bbd0c3e2a9800485c70d640ee42d587c6039a142c3e906a5080e5d983e91759048e2a585dd0af1046e2ac82850246046c16a82030e050a6e6008bbd193a00bc67a41c9851a0864235401d8392073c00e82510355027e012809b013d065e0d881968233136c3f081190f39027e007809f011d09260e381ef84fa00920b8c23b081e10ec366414182822ad410c8ae282bf0fa42068314829714245518ac902be052c6ab86710d561a7c0f78171001a0d120b8c1ef02be052c6ab866f0cb619c435581430492157c28184db09e635541fa83dd080a0cc40b8834b15c20c8c208829b06f22b4a0f7c15f0296355c33880810d562b5c0f7833307aa0e2c2238d6715a507be2058a8482bf2a8c56e84e915820c3c56b8ae301922b4a0a5c22d09b6050455a820d02822ad41478ae2829308cc1a7844b0d9a070435486f10359051e408814882830c640a3832d09d22b040068a85028209cc190823306721a220a3ca8509ba2b741ae83210d7e07bc39741418642106433f867d1a4a19840a08343042a003456084e915ba14245518623028d050620c867d0cc20c8426e81410e5e2b0410a84e902962b740c1835c82831064341861508362b5c5698141152a00dc17181ef150a0ed40af823310221a0220dc6270642076c5694419864235041a1432184920c8456f43438e5e0ed40f783198a122a8a0afc3b5042a057a187cad3061e2b2454281ef076a00340a1832115be13643cb81d703b629cc55a8003006e0a3454a430f950a0c8456f83e903de0ed40068573071615c456941ef86862b5c2988ac9069e0c84187850309e60c6419886a90c722b4c282814114e62a545428115018a08b41198ab5030a0a0c0f7431986862b5c2988ac9069e136c20283dd07c61d5c0078a73063200045698a8514e6050454a81151ae10c6618c86a115a61d840a08a94868714c4564834f06422b7c3658a8486430c844258ac886430d0c56b8321080a0972190c34315ae1374190835d8e4e2a8a190c55f02be1bec19087d1156a08cc54243438abe057c37d800d150a0d3c20585af08320d72190c183001a0d0c19086ad068910661bb844706e62b4a124c6d915bd087e10f8248882710242d943ef838a1e34336877887cb045420580c487c3137469443c588ca03ea1dacadd065b13ac54e42e395460754539415f8e6e) (q (ReplayFast.packedGroup 6 0x24020803315fe006c572404180ca18ec3db871f17020c2c608871d127900b6016803988ca0a4c383888d00ea091416c85cc805b00240118013061600e410c8afd0066000c31d8bed09d224f401640398012008c009830b04322f9c57e811700662fb400181db17e2040c016c41317e5008e009804d008200e4038802d001229e401182e315261afc54b402d80e201e453c8233005a197c1778a9280f301c403c8ae5005a08cc0a38b0480f301c4019863b005a1edc5c0402d811600b2038ca8d16020024019830b07461c7c31d8bff17fa040c5fc4041809a010401cc60306fa1194383888d00c600e2020c04d0082004c03880a90012025444b867104321efc071802c80e308645be404180260102026c07101561904232804d01aa2aec5a18079174501360558071001a075c026864108ca0352026c00d15da013453f40ab80e2004c0558aff15162dfc03cc009046601e2055c071002600340eb8b8280e301c405584650c8203541488c84815700343208465015603561cd82930e0e04bc07d40ab815601341488aac809b00cc02640ab85222cca026c60306ee1904232860d0be202ac17a80fd0f760132055c4ab11ad01c6009807104322f9a038c013008201c4054c219151101c60098071012b086457e407180660034009830b0006076c10c863b17e20cb45f6404184322fa201cc0750489004e282801300720104000842d15cd01060098041007101260d681ab03ce074c1738330808300041748b8e802700e40248013000230f4015c0ed01b1004e000815d005608cc03881c1038a159c0098b0e805700040ae8b8b0082005c009c02d06aa02ac009802a805b0ed4016407182ba22a432f8273066206b41738358809300e40008049161a30bc5c4801300e1012601c8049049d01c60e2811507de08141c5840d00ba13ec61a4049800200bc0098b8a8073000410c8c2c805b0c4405440018a0a032406a8095009200b401c800d00e2000409f8b66800300e40008bc704660454135837f10ea0dcc1c584470c4207040d682730c1d01c601c800d008a331a01cc03900e22d9c08b813f968e032c052831a80ef1afc57a40718f4205aa01ccb6900720c2c01b83390c2a1c7c2ed860d0d0618a431a864d027e08cc08a85e70f7a02fc0bf81c1035a01c4139838b03f620cc12a8076827f2f240818bca81ab02540648219194d02562828049005a04fc0a2809501aa08645d3837f10ea032c1b984970716029422384590fde10140c6419186e611641d484cd07820ae402d89210b8a06cc6b1418d86fe0e8426d844702ba16541a1803b06460f041f183af00b60f4c05381af03661acc04080310cc20edc0be81a304de09842d585a9076103560168049027e02540a28045174d025604a81450a59025600680d50d2a045c0a2830b17a6025449e413f84320124016813f032206341bf887506e60e2c223884504322e720c6c219166232245c98183031906460228c8a827f0864016800d022e04fc1018b38827f00b410c800d037a06440168219001a06f41858231127a040c09f8687167908c63438b3e837b104c3b08b3a83230c2c5758ba10ec2040c0ed8b9e828b1cd4119840b0b6618643138165028a07f209fc1db0ec20a7a06ac3a30826102411a83c70c4e0804040853880931414016821901aa04fc0248191037a08e415086bf064a29d4537845f04610c960c181150466175c35f86710cd218242f680c90cd602fc56c87f703ba0d2c28842a181922a0a11ccad50aae08e20dec1bd14e2298c0f2c40b088a175a0dec2e91509064609f8049156629a40c18a7b03ca06362058190827f00d400480490c7604fc0648b6702d71a1c5e2413f809204fc01a80090e6a18ec5e7413f806a0024001863b0b66102c5cd404980920c2c274893d02d629a453b813f037a29ba0b5c049061613a449e816b03ca0a840c68ada854308d41db8609027e19ac54141e5827e2ac20b5c049061613a449e816b037a0e94388837907c6053c543857308b21c120dec3c70d5602040f2416b95721c441f1832714f50126024803500120c2c274893d027e06f401a80090006012418584e9127a104c1928b3e809300d4004830b09d224f4150813f02d60e8c38f80491a2d05ae00480350bb618d418584e9127a05aa09fc45f0aae130409f83de854300d4004800308260a84192c7350e3e09de004830b09d224f45eb8049880209dc0ee8257069601243828832854300d4004800308260c2c274893d195d035606a8b4901aa08641508aab064a2afc22f8d6707160fbc53e432581aa08641508aab005a29f4174c40b022a10da150c21901aa00b415080c9198d0a8601b800900060a8439a8ba6854316cc2058b928477117c412423995aa117c6aa41e590921b443ac418d874a1c4409fc379090e117c09f40d5801a00b406a8219022e06340f286150ce208e45b38ca50f1a2f1211cc11704722ce40178af28473003408b8203005e2f3a101c6871735079622f85570982359c1bb838b0d320f6432b418d806a00dc538414b881e083206ac0c90432140c016830b01aa040c49e814b0ff2003430a8683194e34441818bc682970cac0c6803502950636006800303b6025206ac0d50ff20354006818d037b2db41d18b36831b00342ed863502d60ce43db8bca82d732a45cc823b0cd5) (ReplayFast.packedGroup 6 0x2f0c0028d0119461afc68540bb98561e3460d40a58fc21a4c12340918436109a044c1b701ae354203fc1b7053101e61108dac80e309b40dd405183960922025c48b0261010e284818e804f009c0ec403d86fa0a5a014c3d7027900160a18001000a00a44078cf4805b16f42be4029800a0e64021802d001a01e40148001007a32fa021c005005a00340008042807b2e94119840b0bae19c43378081012100b603c8029000200b44258cb3009602fc600402d811200b40c1834f0c660eec35586d7057500b60448079005200045dd800500c20004119802f0816197c60081af0e0e1a140e08213005a07e401e88a8808703ac6594029800a01c43838293111a34a4014805109c6026c02188db056e0b6c2e54051911a1c1c1498d2909c600a404d801d056e0ad42e7845304f100a600781a1019e0144014836b06d201fc07980fb02160eb2028c1a108ed010e27381cf0b7201440d080430246026a028c08b01760142048c09101cd01c6038880f000901c60008cf5014a00040028399001a00240388abc814b02941cc8004819b0f8c44540bf8e6a2e92052c079000230040448735174a000403c81f707960a6a044c0010112001204ec0030e2502260758cd480f3000410c8c9c80e3003c15f809d013e033c1c4406f871a0e44214831880ab044c093404b85fa32fa009c23300250126149870705ee239c22e812e808f184c370400580020014600815d05261c1c446804903ce074c16b88e6808b0db44104013881601ba002c055008e01142ab800100260034004807900e2001404481150466012c2eb86bf0ce21824062840507ba09741fa8cc2809732fc0258ad081132e940258a80800b01e42ab8005046602246ab86bf0ce218243358cc5068e3422044c10119fd00165dd8bc1174a060c00284ed02da2efa038c071000a13b41218bab19a61afc66b40798aae0d4466040138002011c01b801300f2176c692800110960292009c037008e1dd469e86390002011418680d501c20d8449e8089022a08cc00985e70f7a0c0c09980bf0232101c0c0817f038628b40c380cc81c300dc2ed8d250d0e1ffc5e040d5806e1dd469e81f700021ed45d580e103da0ac411587da814b2eac2eb8cd2808f000402280a50aae011c0068009190e2abc1fa800506a2012c1ee84ed193632842028c9f08ea2e5a023c001008e02943438b96808f01141868047001a00246e98557021e321455683f5000a012c1a883dd09da32546478405192611d45ca40479096011a052c10f0089011e0528045008e1e846474047884e128414780370bb6349402340a580020114052815d01c213dc202841702362e5c1068ca0814b043c6464045800202945ad80e3014a011400080d501de03b203bcb7500ee2dc2077caef081608cc0778b5d03061afc212824d16c103be1b3871103ba0f8c3d58b6081db00345a240d5814a000406a40e3814a000410c8b3481b3128c07740d590962d32052c0d5014a011400080d901c603b46798183177208cc35f85d719ee19c433481dd0c1217b41a5866b0e961fdc28840ed860e13a41b3893d03ba03b207bc1150d1503b667b8cf9042a08d40fe8bb90cfe18d433540e38002212c66840d9801a32f206ac0a50002086464c40a5814a03540008bbd022a102c1198205018a070431a81ad0cfe1ee206ac001014a0cac10c8957172e07143bc8d6f0af5032e0808b9681571ddc01240a98772172a052c001012b212c66a4071909632ca026c4c5062d0116000804d16b60114000804d00f21fec10c8c990eea176c69e8d25059233e42a8871f19ee139c038408b89ea2602026c0450002013410c8b350e6a2bba026c045009a000403cc0370d0e1e4c5dd404d80020114026803700f2327439a80898e3e2efa03cc54b09ce01c442686830ce201e439a82c9178101e6650814b172d01c627a884d0db600dc2ed8393038a0e9c32b8521045a101429f853d0b5901364268671006e156414784a10416011e116820f02ce07040264045800201143fd80710002011a038c7fb0432334464c8309065a1c7c67b40478c7633ca022c00116be0004022884b006e18543198cd2808b000442580370c2a011418384e90d0619c40238c8d127a0b2466c404599660864022405580022d7a023c047074d01360d38160808f08b42504045991a00bc5d54023806e1e8a009c2330fc1000606480010026313a000c023008a032400080131809011623286030c82013401c40238192004c000802302ba0114602402380720004009802301922a44581800900660c2c38f83a30c76301c60481031805008e0008013019208645f540138046004c301864108ca011c026c2930e0e2234044805501ed011e0ae80458c060e0423282930e0e018c2b181d28057180c17080551119004e282801300460134015815d10ea0dfc1b984470716220c1e5832b008e011406580a506fe0dcc22c844710ea0e2c24b834303c2136c0c88845170900ae0158bfa809b004c10c8bef17ea006c5c140238072008c0098be28083102c11985b3076e184430c86ab0c15008e2828039004500b6119840b0c49008e0168023002601040548065153215440908a9303ca29e2020c013005a2a2c054801b14f100b601c802d0046004c020804d00662c1a026c0090c761edc5c080090e3e1edc03282768083)))) (q (q (ReplayFast.packedGroup 6 0x7a401284bd123e014410d8283040d014e029803b9a2a341c62c803b0a0a019c02f837d03ba0d2c27684010aca087c0ae871106ca0d0c09185c3021e116c010838b095602cc07d820f04e601dc1978b7715c6045c67240778d5234f40ff8b7702162b8a01dcd070a0a00ea028c5270b4e157405d403b9a0e00ec1bf887506e6093c24e8051098e02842358107075d014624e8595029e04b41918021015d00ee683805118b205740788123109601dc1b383a50e2200ec1bc83fb08b6005c08784ab010e03ec07a80a70062068403e407781de04ac004811d01ee01da095cab514e60104542411d9682042e08b8caa81ef045c0098bce807713a401d834480a3341c62c815d0a0a212c078812b01ee0474388805107c62ddc5718009027e0714085412b86fe21d41b98345093a0ea426381c8823b304c5bb8ae3006e002431d8d1c822f002444b863282172edc1a98cf0803b00740d440f3850e0d34067802481df325c6728cef0d7e2eda06ec21b01b9039600f829881bb0c7410540bb8a021872052c09d023a0ca41ff8342813b0df41bc83430449021e22d828701f501ee0d681b1050e0092029c3a5010e014c03d408f897a039201fc12b007d00460a1801080f3067403c408d811e00fa045c6ff011501be01f806f1841019e276805f08020f3c10f803f01e2019c1bf810f017501be62c80011891017611983b708161aac30480810af615b41f283d100de0f52028c555024100ee1bc837d029e095c01d403d86be00f201fc0dd007e045a026c35f109600f201fc72b01e6013406e803f04322dba01fc0dd009a00fc10c8bcc807f013401f80dd00a2017410c808d1a31017610c805d04ca01642c2845b038e04bc46d8025047a08441c2405d801a0f3435687611815014602680ef0dc6337a026c0ef16ee03bc06e808d01ba00fc02680ef013a00dc028805d07260cac3f784471ace1d041d484ab063e2e1a04ec04d01ba00fc0778051001a042c02ec40917b50146006805080b3161418f833f1acd01462058393021600dc609840b06561fbc2238d670e820ea4255831e809b03740b0809d028e03bc5bd803f01de037457c8051081a006427f800d00ba0e6c5bc83e904c60abc1bb834b009a016204ec0ef013a037401f80a5176d027606e805101ba00fc07780a5013a04c45c3409d803213fc01f800d013a2f62052c0a50dc633c2052cceb001a02940af40598262204a028c54f09fe00640bc823d00b2014410b415f8262304a052c40d006e1f840af822d014a0be467740a589fe0064052838b00b900fe42b803f19810236120855509fa023209fcd21082604fc0014169827e2dda0b0c24109fa12840ba414b849e341a0a3c0ef16b103ce68380ef8432037606e801100a9022e35086ad05d900460088857007e003466040118022215c5af404980061ab408240118e56004442b8c9c8023215c67a8857002200dc60080331a0e0124569401181ba000c356861510ae00fc6838cc1011603bc681872709c20042045c03f10ae0a6c66040118022041467d80f30116341209ec037027903be10a866501dd051601c86030702190423282bf0526018c2998096827f00cc571413d80662a2206ec84b01ba33aa07cc4650c06064c07c40dd81ba324406e813c813b00dc04e413d8dc63272076c033006e2a3206ec0dd109630f206ec03f027a03744258011049e32cc008824f01da04fc0178c0100922b0a076c011049e334206ec13d109604fc06e8857196503760048011049e2d34668803301da00bc66c8c010e0e0a4c06e413f8022093c5d540dd81ba236c08481f3025d04f606480948267015461c40998006104a047c08f0131049e05a847f04f1023e0e68015024e0fac0d488dd0506023c0f88025047a2382045c19501160da40bb4131803213fc02c82650daa01740e38169067e0e1446d83c8824f07342c2405598b201540648c48824703c405d411988c219dc43f8741075212ec17f835f10f5015602a81178432316202ac055188a0c2c62980010e4e307202ac05518b2312418580010232045c5c7802f17c5046e1b98d670e82249c1d4405580aa046c6148219186d046e62c821900aa31646158307000204663938c1481ef161440b86d481c316c41bd40bb81c2205c0df81ad05d60a5202ac055171e046405d8c3318622c341c9840b06661ab430c878d182e13f43548d3d0c721fbc223832b1ace1d041d484a3095230dc2a881170b5a2f7c11687688177313c1838119171e01540fb811b01ee15ec3568619189a1dbc4b180bb1621046e62c8001007e308208ccb8f00aa0e646198c31081616cc09b86190c4e0b7c60b40f185ce0bcc0e988dc81cb13b42a485bb075501565c780f1188a30c46258055073203da02ac8450d160c04072827300aa300207bc3931621015642280550d1503c65c78c590002045c08c8c51183a2f840788b13072603da08cc1170002102c2d9861110ae0ef46128bdd0cd614145854117805600e2087c3711ace116c188410b8726195a05ec3f907fa02f4080c357072d03ce1c9882e81bf149c47284bd09a500f61fa80df007a0a7422a887506e20aa4117831081df25f444640ed846e10343ba82d5062903ae04d81ac81cf02cc18280ac81c70a8c3ec86c4813b0fa404e40e1835206ac16683590585035600587b6817f) (q (ReplayFast.packedGroup 6 0xa400b8031009a13ac27784dd09b61364003804100ed013617880cf00fe17e2020c053032e0b1c012804d036a0aaa018c22702a60b1200bc4ef09ba001c020819700ce01e40cd80cf0bb2039c266843d00620d3400b407989d613bc26d84d900f2014e16c805280f313ac27784db09b20b1c01281090099019e0cb84ef11d206a40d6804501e6054406785d901ce133421e80170061010627584ef09b61364110822702a601140d5825101fe0102014c0270d2e019c35d815900520a6400f814a8047008c60040298d2e01ac03388ef092605640be802700420a1c02281c105ae0b6416980fb088e254c01485490afe0f8c0b1888b0ce100a601480d1026a1f0c2d340298166039c01483130b4d01b66b383730e82161c25d83a880ab2ddc6838ae30016015403640678452009c3e38b771a0e2b8c005803300ce006c00181db17a101de27588e9035206b40db829505960a9c14c405b805e328a02ac01b03fe1a0c3648b8280a3026c022c07b0351010606f817a804f009c06480270122025464e8041036e036c5de404180a2009c0228c0100f2155c02a80410281015602881430ea501464258051191a0144013884b00aa203c5a68027008a1f1c42580ed158600ec1198baa80a3009c0288055008a1f1c2ab8c01155e016c0208c9a80b70c3403b8941166a032c650405580b6014603c8027064201143e38697022201f408f884b02ba0154028850080fb0fdc1ce40518d2e014202ac027008a30043e3830d00ee2504011807d14da2d8c005823500a901f6682823500762b4a03cc02119810106005808a804f09d40138041194d009e13a884b004d01b609e80678006076c656405b8042321a013c0810a0a02040338041004e32442a284eb09de057403681b701ae016c6568b3b19560ddc1f481a511320412036c049001632b459d866317dd01265598ab7069e1b2c53d40278082019c04087c700da3244010802716762ad4655813d00160122036c067010201b40d887c706160104010807904e207a401381ad038201f42a581d90452194c2e8817d0a26111c0b1857d01070334338407d995a2cec55a807d17dd02060208c9c80cf01040108c8a8083212c020405d80360e8c00181db17ad01563628615041e19c46d6817d104e3412020c04100aa33440208055004232d45d682330f620edc56286c900ce2fda02ac04100aa335400d8bb080ab008465c404180aa01040db80db178d010602e8041069e015467a8ad7178e08cc00582e5076d01060208055004233cc5e282330f620edc56a86c900ce300a02ec0550042331a02ac02100ba152c27786df03b208a434b817d00aa2ef4127801f0532019e14980f880c309c4075405d8082020402e806100ce006c2828af480cf2ef4205814880a30144035406181062eec67e823306de1c5202ec08102ba018402e873d00362f4408283e900ce1a8c0058d2f150a06940db80d706ee016a042c5f900490176020808100ba020e00d8bce80bb2eec5138a2500b90206010870d198101f6005866280d71a5c15288ef004901462a882890bd60142033c3e9069e0b0202ac23302ca19c43378609010234f420580c50186257c1ea82010226031c1f1844704e602c42e780fb047d014e16988e480a302a42e8404d816a02b40e88403026a15ac2d440418a4a13ac34b87c700f2008403b8053004a0a24028804119aa06b40e08027197233a411a8ac902ce19c430c8cdd0016076c44b86c91611010603c84eb0d2e014c0128051051201dc02a81ad03820104033823502ce19bc69e804c80cf344c00d8bd2808300840208065198d01060108b4b199201045d4405580f213ac34b81f700a60094028807702ba05bc20f824b1a0a08d45af8cf508120e4c4494051851215444a085eb0ba21c0c2e582bd024d013637b84928077002c071402788ca180c3208741075212ac25d887a80430084013833b09e208ec002c84b000a04ca013c021000a00ec03783071a620084002803b0002009c61c403b90960084278806b19aa009e010800500aa009c010804d00a200ec278804f06fa027425e8100804f0084278802700fa013c033809c80fb00840268c9d0042001402a830700a201f4003802109e2021414987070d2e0704041809b01f608842238daf02fa09b40b180b30ce20f8c04083d319e902162788307000e119430186410e820df41c5839f010a0d5c17d814f01f60d2c069827305160e3c09c407d8042001402a8051004213c434b88ef013d01de34b807900a6026c05540518042001403784f100a201ae477806b0976116434b82a500c60092035c4f10149019e2a884bb08b217a4156405180a20084002806f009a00ea028c021000a01bc27888ef004e008434b82a5004a0a2427885510bd617442e5858d0a6501362ac80dc807b070416e403b99ea32740a68d048043008419b83990076008427883f504f61cb41e1830f009a212c028803c809b013401d403d85660cd41e1803c80bf0bc4154811104d202d2028c4b304b20e1a01ec3350e7607d2010c3071a5200ec1fa805104b6203424d833d051a212c01e846d090a120405783230042170a028cc59060e34a401d884b007a0d2405f803b07ea1c4201dc03b004e0e640288d0680a706c40cc815680a3057401d8053009e01a40d8806b09e21a5c477884b013a) (ReplayFast.packedGroup 5 0xdfc1be806301c2025c485868d00ea003c0e940098c820a4c383833f0789000e0018009026e0042004cc5d109631bc0018c7f0aa20c2c00481030242032463d8c5f0d2a31da004cc6518f2004c62f823b18ee005c0048b9108de2a8a00bcc6518f2004c62f823b18ee050c00b814517ca2e4436780370a0a2ca200bc23b18ee3194168803915462f9401a86cf1721004e006837518ee17dc5c840038006050c0468c6e8007050c0468c5d028602340018c7f019231da001c84b028602340018c650026317c43a837f07160dcc223888318f9004e63f802b17ca00bc5c840039096050c046814318fe00e45f28c651546002401a8003082631f2007c069036a06c4027837d06f2005c0258013011e00940078310802f1524027837909de02f400b82230059003e0078357024a026c0494017854a005c00ec1b500c1005e00e815a8027066c3a440078026001c0c2821b04a60b2c05c8197009a07ba003c007002d008e0108cce800f009c6588013061a009c0ae8d29004606dc0038029020e0222011c013061a34a40138ae317aa05a406a401f9096046200bc021004e333a009c0270042333c00980271a29004e42580130436005c35d81b70372136c0aa847b0412098405b40178026086c05c801709b6082c141827d053201cc0cb8024802f004c10d80b90d2e056c0ac8023053206c401282830416007c6cf4013802e004c01385051786016c6004023844201c40ac401780260f84009869711de0142009c027004613740098017036e001c014c2c5044e043400f8154802f004c01184eb09de005c013802919b62f0c0198031194100ce0178c008053010401e80491a42002c5a0813d0131004e01d8013036e015c0d4847b03d60212009c0270066336c0198029004613bc00b80270042019c0e08013178634841428c9e80272d945e1823303be004a019c027006601065db801b192100ce0148023002e009c0108067038200f40958b411a42002c0198047173900f600d806517b500ee0da827e8053009c1108227008a070468380210236111c0144031993605c464f40238f8e00c401e80271946009c5b28023178608cc017803b151d00f60188697049e1f1c01e80e502b100f6114820f004e1a5c01882c50f8e01ac48f8921004201b402a8447025209cc01e80288063009c683869711de01ac1438021049e01140d5806d0f8e0704223802902b205f400f8163010602ca014c017004e083c1148031005233a2018cae316ee002c019835b00ba2e72014c35d1921005e00b8d29001e138426e84e300d623bc0e781a9035a07a416582cf0b4a16b4049843901b1005e013802102ba))) (q (q (ReplayFast.packedGroup 3 0x324178811b08a2017c110840308820a62005c24f0009000e0f18012800300140008003001e09cc1448293051e032463b800b09e201aa005cc5f17ca0c2c2ce8d2918ca067c5c8840b0b66045401b800b0c2e03a455180fd0111003e0008867019231dc55181ab043200245c88be50016317c278804f001e116404e400b806a002c017859d0d9e316a001c005043200040018c208003001c0004005800a001c0088c6e8027005c0514011800a004400940178502099a009c50900861f1c01f4011800a00440f181d5039a0fac0d4801d11c204ec4764011800a001c6374005800a023410c80031835003e0d681e71ace) (ReplayFast.packedGroup 2 0x36046800b800231fa001c08d000231fc00180050016000400f8c12801700140018021001200045bb8d15199e304c5ea801b1962087402c8d21088e0302004c00500de00040068022800b1414001cd070003000404680050002000c0c481b712a100160008003129a0014000800b0012000c35880150032)) (q (ReplayFast.packedGroup 1 0xc000c0010015000e046818b0a12010c0ac803f04be07340b94001800e003c4258003001a002400080050d0e33aa002c00500022dda007c00117a9) (ReplayFast.packedGroup 0 0x30002023428487c68007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22847 : (runProg 6 (evenMask 217) (s22847,get4 s22847 0) p22847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h55 h57 h68 h69 h73 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u54 := (R u55 (R u53 (R u49 Z2682 49) 53) 55)
  have u61 := (R u55 (R u53 (R u49 Z2692 49) 53) 55)
  have u37 := (R u55 (R u53 (R u49 Z2693 49) 53) 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s22847 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5266,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6542,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2182 74),(R (R (R Z7463 u37 37) u54 54) u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z336,Z5649,Z336,Z336⟩,⟨(R u85 Z1501 85),(R (R Z6924 u37 37) u75 75),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2376 112),(R Z7631 u61 61),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3559⟩,⟨⟨Z680,Z5871,Z680,Z680⟩,⟨(R u96 Z1656 96),Z7073,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2626 u119 119),(R (R Z7807 u37 37) u61 61),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3866⟩,⟨⟨Z991,(R (R (R Z6276 u54 54) u75 75) u118 118),Z991,Z991⟩,⟨Z1959,(R Z7301 u75 75),Z1959,Z1959⟩,Z2998,Z5053⟩⟩,⟨⟨⟨(R u68 Z176 68),Z5309,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u74 Z1347 74),(R Z6598 u61 61),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2240 u75 75),(R (R Z7496 u54 54) u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3337⟩,⟨⟨(R u68 Z392 68),Z5693,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1532 32),(R Z6963 u37 37),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2431 112),(R Z7710 u37 37),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3641⟩,⟨⟨Z748,Z6076,Z748,Z748⟩,⟨Z1755,Z7098,Z1755,Z1755⟩,⟨Z2677,(R (R (R Z7848 u54 54) u61 61) u118 118),Z2677,Z2677⟩,Z4236⟩,⟨⟨(R u68 Z1035 68),Z6324,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z2024 u119 119),(R Z7351 u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3045,Z5122⟩⟩,⟨⟨⟨Z260,Z5393,Z260,Z260⟩,⟨Z1401,Z6646,Z1401,Z1401⟩,⟨(R u112 Z2281 112),Z7537,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3433⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5745,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),(R (R Z6996 u54 54) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2475 112),(R (R (R Z7743 u37 37) u54 54) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6132,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1812,(R Z7127 u61 61),Z1812,Z1812⟩,(R Z2866 u54 54),Z4776⟩,⟨⟨Z1148,Z6406,Z1148,Z1148⟩,⟨(R u112 Z2065 112),(R (R Z7375 u37 37) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3103,Z5185⟩⟩,⟨⟨⟨Z300,Z5547,Z300,Z300⟩,⟨(R u96 Z1444 96),(R Z6712 u61 61),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2339,(R Z7597 u37 37),Z2339,Z2339⟩,Z3488⟩,⟨⟨Z632,Z5816,Z632,Z632⟩,⟨(R u32 Z1629 32),(R (R Z7029 u54 54) u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2513 113),(R (R Z7782 u54 54) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3828⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6166 u61 61),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u68 Z1857 68),(R Z7149 u37 37),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2958,Z4909⟩,⟨⟨(R u32 Z1218 32),(R Z6448 u61 61),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2135 u73 73),Z7404,(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R Z3210 u118 118),Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5284,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1304 u73 73) u81 81),(R Z6566 u61 61),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2203,Z7472,Z2203,Z2203⟩,Z3319⟩,⟨⟨Z346,Z5668,Z346,Z346⟩,⟨(R u85 Z1507 85),Z6935,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2387 112),Z7691,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3589⟩,⟨⟨(R u74 Z703 74),Z6030,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7079,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z7815 u37 37),Z2647,Z2647⟩,Z3875⟩,⟨⟨Z1017,(R (R Z6290 u61 61) u75 75),Z1017,Z1017⟩,⟨(R Z1976 u118 118),(R Z7310 u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3009,Z5062⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z5337,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u74 Z1353 74),(R (R (R Z6610 u37 37) u54 54) u118 118),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2253 48),Z7512,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3384⟩,⟨⟨(R u74 Z501 74),Z5701,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1547 96),(R Z6970 u61 61),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2435 112),Z7716,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3647⟩,⟨⟨(R Z772 u75 75),Z6090,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R Z1763 u66 66),(R (R Z7102 u54 54) u118 118),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u55 (R u53 Z2789 53) 55),Z4692⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z6338,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2028 u119 119),(R Z7360 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3049,Z5135⟩⟩,⟨⟨⟨Z265,Z5407,Z265,Z265⟩,⟨(R Z1409 u75 75),(R (R Z6654 u54 54) u118 118),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2308,(R (R (R Z7541 u37 37) u54 54) u118 118),Z2308,Z2308⟩,Z3439⟩,⟨⟨(R Z588 u10 10),Z5764,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1582 32),(R (R Z7004 u54 54) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2479 112),Z7752,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3758⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6138 u37 37),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1817,(R (R Z7132 u54 54) u118 118),Z1817,Z1817⟩,(R u113 Z2921 113),Z4822⟩,⟨⟨(R u85 Z1177 85),Z6416,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2074 112),(R Z7380 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3152 u117 117),Z5203⟩⟩,⟨⟨⟨Z308,Z5563,Z308,Z308⟩,⟨(R u96 Z1451 96),Z6890,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2343,Z7603,Z2343,Z2343⟩,Z3498⟩,⟨⟨(R Z639 u9 9),Z5832,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1644 96),(R Z7055 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2551 113),(R (R Z7789 u54 54) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3849⟩,⟨⟨Z967,(R Z6242 u75 75),Z967,Z967⟩,⟨(R u68 Z1863 68),(R (R Z7153 u54 54) u118 118),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R Z2970 u50 50) u57 57),Z4926⟩,⟨⟨(R u96 Z1232 96),(R Z6504 u37 37),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2144,Z7435,Z2144,Z2144⟩,Z3249,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5293,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1309,Z6576,Z1309,Z1309⟩,⟨Z2218,(R (R Z7481 u54 54) u118 118),Z2218,Z2218⟩,Z3324⟩,⟨⟨(R Z350 u69 69),Z5679,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1511,Z6939,Z1511,Z1511⟩,⟨(R u48 Z2402 48),(R (R Z7700 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3616⟩,⟨⟨Z721,Z6046,Z721,Z721⟩,⟨Z1725,(R Z7087 u37 37),Z1725,Z1725⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7824 u54 54) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3880⟩,⟨⟨(R u68 Z1023 68),Z6300,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1995,(R (R (R Z7327 u54 54) u75 75) u118 118),Z1995,Z1995⟩,Z3026,Z5068⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z5360,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1372,(R Z6622 u37 37),Z1372,Z1372⟩,⟨(R u48 Z2260 48),(R Z7523 u37 37),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3395⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5705,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1557 96),Z6985,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z7726 u54 54) u61 61) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3680⟩,⟨⟨Z777,(R Z6108 u75 75),Z777,Z777⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7118,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u55 Z2796 55),Z4751⟩,⟨⟨(R u85 Z1122 85),(R Z6346 u61 61),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2041 48),(R (R (R Z7365 u54 54) u75 75) u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3054,Z5143⟩⟩,⟨⟨⟨Z288,Z5480,Z288,Z288⟩,⟨(R u32 Z1419 32),(R (R Z6680 u54 54) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2329,Z7550,Z2329,Z2329⟩,Z3447⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z5776,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R u96 Z1602 96),(R Z7010 u37 37),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2483 112),(R Z7769 u37 37),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3763⟩,⟨⟨Z922,Z6144,Z922,Z922⟩,⟨(R Z1843 u4 4),Z7139,(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R u113 Z2930 113),Z4843⟩,⟨⟨Z1191,Z6424,Z1191,Z1191⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7389 u54 54) u75 75) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3157 u117 117),Z5217⟩⟩,⟨⟨⟨Z315,Z5576,Z315,Z315⟩,⟨(R u96 Z1458 96),Z6895,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2347,(R Z7609 u37 37),Z2347,Z2347⟩,Z3505⟩,⟨⟨Z660,Z5837,Z660,Z660⟩,⟨(R u96 Z1648 96),(R Z7061 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2558 113),(R Z7796 u61 61),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3856⟩,⟨⟨Z980,(R Z6254 u75 75),Z980,Z980⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7158 u54 54) u118 118),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2988,Z4993⟩,⟨⟨(R u96 Z1241 96),(R (R Z6514 u54 54) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2169 74),Z7441,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3262 u119 119),Z5258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5303,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u74 Z1336 74),Z6590,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2236,Z7492,Z2236,Z2236⟩,Z3328⟩,⟨⟨(R Z378 u4 4),Z5686,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1521 32),Z6944,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2411 48),(R Z7705 u37 37),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3632⟩,⟨⟨Z737,Z6062,Z737,Z737⟩,⟨(R (R Z1736 u33 33) u50 50),Z7093,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2673,(R Z7832 u61 61),Z2673,Z2673⟩,Z4124⟩,⟨⟨Z1028,Z6314,Z1028,Z1028⟩,⟨Z2007,(R Z7346 u75 75),Z2007,Z2007⟩,Z3037,Z5072⟩⟩,⟨⟨⟨Z247,Z5376,Z247,Z247⟩,⟨Z1379,Z6632,Z1379,Z1379⟩,⟨(R u112 Z2274 112),(R Z7531 u37 37),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3427⟩,⟨⟨Z519,Z5724,Z519,Z519⟩,⟨(R u96 Z1561 96),Z6990,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2471 48),(R (R Z7736 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3703⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6118,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1799,Z7122,Z1799,Z1799⟩,(R u55 (R u53 Z2803 53) 55),Z4769⟩,⟨⟨(R u85 Z1129 85),Z6374,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2048 48),(R (R Z7370 u37 37) u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3080,Z5147⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5526,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1430 32),(R (R (R Z6688 u54 54) u61 61) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2335,(R (R (R Z7560 u54 54) u61 61) u118 118),Z2335,Z2335⟩,Z3454⟩,⟨⟨Z620,Z5801,Z620,Z620⟩,⟨(R u96 Z1607 96),Z7019,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2506 113),(R Z7774 u37 37),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3823⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6158,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u68 Z1848 68),(R Z7144 u61 61),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u113 Z2937 113),Z4877⟩,⟨⟨(R u32 Z1210 32),Z6440,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2130,(R (R Z7396 u61 61) u75 75),Z2130,Z2130⟩,(R (R Z3182 u54 54) u61 61),Z5231⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5586,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1488 u21 21) u61 61),(R Z6917 u75 75),(R (R Z1488 u21 21) u61 61),(R (R Z1488 u21 21) u61 61)⟩,⟨(R u48 Z2361 48),(R (R Z7618 u54 54) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3512⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5860,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),(R (R Z7067 u61 61) u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2605 113),(R Z7801 u37 37),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3861⟩,⟨⟨(R Z986 u81 81),(R Z6266 u75 75),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1951,(R Z7171 u61 61),Z1951,Z1951⟩,Z2994,Z5028⟩,⟨⟨Z1255,Z6528,Z1255,Z1255⟩,⟨Z2176,Z7455,Z2176,Z2176⟩,(R u48 (R u32 Z3283 32) 48),Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z5267,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1281,Z6544,Z1281,Z1281⟩,⟨Z2183,Z7468,Z2183,Z2183⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z343,Z5651,Z343,Z343⟩,⟨(R u85 Z1503 85),(R Z6925 u75 75),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2377 112),(R Z7632 u61 61),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3560⟩,⟨⟨(R Z694 u10 10),Z5872,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1657 96),Z7075,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2628,(R (R (R Z7809 u37 37) u54 54) u118 118),Z2628,Z2628⟩,Z3868⟩,⟨⟨Z993,(R Z6284 u75 75),Z993,Z993⟩,⟨Z1963,(R (R (R Z7302 u54 54) u75 75) u118 118),Z1963,Z1963⟩,Z2999,Z5058⟩⟩,⟨⟨⟨(R u68 Z177 68),Z5330,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1348,(R Z6600 u61 61),Z1348,Z1348⟩,⟨(R Z2241 u75 75),Z7498,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3339⟩,⟨⟨Z403,Z5694,Z403,Z403⟩,⟨(R u32 Z1534 32),(R (R Z6966 u54 54) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2432 112),(R (R Z7711 u37 37) u61 61),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3642⟩,⟨⟨Z749,Z6078,Z749,Z749⟩,⟨(R Z1760 u66 66),(R Z7099 u37 37),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2678,Z4492⟩,⟨⟨Z1037,Z6328,Z1037,Z1037⟩,⟨Z2025,(R Z7353 u75 75),Z2025,Z2025⟩,Z3046,Z5127⟩⟩,⟨⟨⟨Z261,Z5394,Z261,Z261⟩,⟨Z1404,Z6648,Z1404,Z1404⟩,⟨(R u112 Z2286 112),(R Z7538 u61 61),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3434⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5746,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R Z7001 u37 37),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2476 112),(R Z7745 u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3733⟩,⟨⟨Z883,Z6134,Z883,Z883⟩,⟨Z1813,Z7128,Z1813,Z1813⟩,(R (R Z2888 u118 118) u119 119),Z4778⟩,⟨⟨Z1165,Z6408,Z1165,Z1165⟩,⟨(R u112 Z2067 112),(R (R (R Z7376 u37 37) u61 61) u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3104,Z5186⟩⟩,⟨⟨⟨Z302,Z5548,Z302,Z302⟩,⟨(R u96 Z1445 96),(R Z6885 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2340,Z7599,Z2340,Z2340⟩,Z3489⟩,⟨⟨Z633,Z5824,Z633,Z633⟩,⟨(R u32 Z1633 32),(R (R (R Z7030 u54 54) u61 61) u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2518 113),Z7784,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3830⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6168 u61 61),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1858,(R Z7150 u37 37),Z1858,Z1858⟩,Z2959,Z4910⟩,⟨⟨(R u32 Z1219 32),Z6494,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,(R (R Z7406 u54 54) u118 118),Z2136,Z2136⟩,Z3211,Z5249⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5286,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z6570 u37 37),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2204,(R Z7473 u61 61),Z2204,Z2204⟩,Z3320⟩,⟨⟨(R Z347 u69 69),Z5669,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1508,Z6936,Z1508,Z1508⟩,⟨(R u112 Z2388 112),(R (R Z7692 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3595⟩,⟨⟨(R u74 Z704 74),Z6032,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7082,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2648,(R (R Z7816 u37 37) u61 61),Z2648,Z2648⟩,Z3876⟩,⟨⟨(R u68 Z1018 68),(R (R Z6292 u61 61) u75 75),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1977,(R Z7311 u75 75),Z1977,Z1977⟩,Z3018,Z5064⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z5339,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨Z1355,(R (R (R Z6612 u37 37) u54 54) u118 118),Z1355,Z1355⟩,⟨(R u48 Z2254 48),(R Z7514 u37 37),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3385⟩,⟨⟨(R u74 Z504 74),Z5702,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1548 96),Z6982,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2436 112),(R (R Z7718 u54 54) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3649⟩,⟨⟨(R Z773 u75 75),Z6094,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1765,Z7104,Z1765,Z1765⟩,(R u55 (R u53 Z2790 53) 55),Z4720⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z6340,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2029 u119 119),(R (R Z7362 u37 37) u75 75),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3050,Z5137⟩⟩,⟨⟨⟨Z267,Z5414,Z267,Z267⟩,⟨(R Z1410 u75 75),(R (R Z6656 u54 54) u118 118),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z7544 u37 37),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,Z3443⟩,⟨⟨(R Z590 u4 4),Z5765,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1599 96),Z7006,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2480 112),(R (R Z7754 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3759⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6139 u37 37),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1818,Z7135,Z1818,Z1818⟩,(R u113 Z2924 113),Z4840⟩,⟨⟨(R u85 Z1185 85),(R Z6418 u37 37),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2083,(R Z7381 u75 75),Z2083,Z2083⟩,(R Z3153 u117 117),Z5211⟩⟩,⟨⟨⟨Z309,Z5564,Z309,Z309⟩,⟨(R u96 Z1452 96),Z6892,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2344,(R Z7604 u61 61),Z2344,Z2344⟩,Z3500⟩,⟨⟨(R Z640 u9 9),Z5833,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1645 96),(R Z7057 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2552 113),(R (R (R Z7790 u54 54) u61 61) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3852⟩,⟨⟨Z969,(R Z6244 u75 75),Z969,Z969⟩,⟨(R u68 Z1864 68),Z7155,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2978,Z4929⟩,⟨⟨(R u96 Z1235 96),Z6506,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2159 u10 10),Z7437,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3250,Z5254⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5298,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1312,Z6580,Z1312,Z1312⟩,⟨Z2223,(R (R (R Z7482 u54 54) u61 61) u118 118),Z2223,Z2223⟩,Z3325⟩,⟨⟨(R Z352 u69 69),Z5681,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1512 85),Z6940,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2404 48),Z7702,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3618⟩,⟨⟨Z724,Z6048,Z724,Z724⟩,⟨Z1727,Z7088,Z1727,Z1727⟩,⟨Z2663,(R (R Z7825 u54 54) u118 118),Z2663,Z2663⟩,Z3881⟩,⟨⟨Z1024,Z6306,Z1024,Z1024⟩,⟨(R u55 Z1996 55),(R Z7343 u75 75),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3031,Z5069⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5362,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1374,(R Z6624 u37 37),Z1374,Z1374⟩,⟨(R u48 Z2261 48),Z7524,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3397⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5706,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1558 96),Z6986,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2462 48),(R Z7733 u37 37),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3697⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6110,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7119,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u55 Z2797 55),Z4756⟩,⟨⟨(R u85 Z1124 85),Z6351,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2044 48),(R Z7367 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3075,Z5144⟩⟩,⟨⟨⟨Z289,Z5505,Z289,Z289⟩,⟨(R u32 Z1424 32),(R (R Z6682 u54 54) u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2331,(R Z7551 u61 61),Z2331,Z2331⟩,Z3449⟩,⟨⟨(R u74 Z607 74),Z5778,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1603 96),(R (R (R Z7011 u37 37) u54 54) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2484 112),(R Z7770 u37 37),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3764⟩,⟨⟨Z927,Z6148,Z927,Z927⟩,⟨Z1845,(R (R Z7140 u54 54) u118 118),Z1845,Z1845⟩,(R u113 Z2933 113),Z4848⟩,⟨⟨(R Z1199 u119 119),Z6428,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7390 u54 54) u75 75) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3158,Z5224⟩⟩,⟨⟨⟨Z316,Z5581,Z316,Z316⟩,⟨Z1466,(R (R Z6896 u54 54) u118 118),Z1466,Z1466⟩,⟨(R u48 Z2349 48),(R Z7610 u37 37),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3506⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5849,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),(R Z7062 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2574 u118 118),(R Z7797 u37 37),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3858⟩,⟨⟨(R Z983 u81 81),(R Z6258 u75 75),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7161,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z2989,Z4994⟩,⟨⟨(R u96 Z1242 96),(R (R Z6516 u54 54) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2170,Z7442,Z2170,Z2170⟩,Z3264,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z5304,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u74 Z1341 74),Z6592,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2237 u75 75),(R Z7493 u37 37),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3331⟩,⟨⟨(R Z379 u4 4),Z5687,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1522 32),(R Z6951 u37 37),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2428 112),(R Z7706 u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3633⟩,⟨⟨Z738,Z6066,Z738,Z738⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7094 u61 61),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2674,(R (R Z7834 u54 54) u118 118),Z2674,Z2674⟩,Z4148⟩,⟨⟨(R u68 Z1029 68),Z6316,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2014,(R Z7347 u75 75),Z2014,Z2014⟩,Z3041,Z5083⟩⟩,⟨⟨⟨Z249,Z5381,Z249,Z249⟩,⟨Z1380,(R (R Z6634 u54 54) u118 118),Z1380,Z1380⟩,⟨(R u112 Z2275 112),Z7533,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3428⟩,⟨⟨Z522,Z5733,Z522,Z522⟩,⟨(R u32 Z1573 32),Z6992,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2472 112),Z7738,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3704⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6126,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1800,(R (R Z7123 u54 54) u118 118),Z1800,Z1800⟩,(R u55 Z2807 55),Z4772⟩,⟨⟨Z1133,Z6376,Z1133,Z1133⟩,⟨(R u48 Z2050 48),(R (R Z7371 u37 37) u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3081,Z5164⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5529,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z6704,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2336,Z7579,Z2336,Z2336⟩,Z3456⟩,⟨⟨Z621,Z5806,Z621,Z621⟩,⟨(R u96 Z1608 96),Z7020,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2508 113),(R (R Z7775 u37 37) u61 61),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3824⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6160,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u68 Z1853 68),(R Z7145 u37 37),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u113 Z2939 113),Z4900⟩,⟨⟨(R u32 Z1212 32),Z6442,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2131 u73 73),(R (R Z7397 u61 61) u75 75),(R Z2131 u73 73),(R Z2131 u73 73)⟩,(R Z3184 u54 54),Z5234⟩⟩,⟨⟨⟨Z332,Z5597,Z332,Z332⟩,⟨(R (R Z1490 u21 21) u61 61),(R Z6921 u75 75),(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u48 Z2362 48),(R (R Z7624 u54 54) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3514⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5861,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),Z7069,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2615 113),(R (R (R Z7803 u37 37) u54 54) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3862⟩,⟨⟨(R Z988 u81 81),(R Z6268 u75 75),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1954,(R Z7172 u61 61),Z1954,Z1954⟩,Z2995,Z5030⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z6532 u61 61),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u74 Z2177 74),(R (R Z7456 u54 54) u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u48 (R u32 Z3284 32) 48),Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5272,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1287,(R (R Z6550 u54 54) u118 118),Z1287,Z1287⟩,⟨Z2189,(R (R Z7469 u54 54) u118 118),Z2189,Z2189⟩,Z3317⟩,⟨⟨Z344,Z5658,Z344,Z344⟩,⟨Z1505,(R (R (R Z6927 u54 54) u75 75) u118 118),Z1505,Z1505⟩,⟨(R u112 Z2378 112),Z7688,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3561⟩,⟨⟨(R Z697 u10 10),Z5930,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1658 96),Z7076,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,(R (R (R Z7810 u37 37) u54 54) u118 118),Z2645,Z2645⟩,Z3873⟩,⟨⟨(R Z1014 u4 4),(R Z6286 u75 75),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1971 u118 118),(R Z7305 u75 75),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3005,Z5060⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5332,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u74 Z1349 74),(R Z6605 u37 37),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2248 48),Z7499,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3341⟩,⟨⟨(R u74 Z497 74),Z5697,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1535 32),Z6968,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2433 112),Z7712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3644⟩,⟨⟨Z770,(R (R Z6082 u54 54) u118 118),Z770,Z770⟩,⟨(R Z1761 u66 66),Z7100,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2679,Z4512⟩,⟨⟨(R u85 Z1070 85),(R (R Z6330 u54 54) u118 118),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2026 u119 119),(R (R Z7354 u37 37) u75 75),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3047,Z5132⟩⟩,⟨⟨⟨Z262,Z5404,Z262,Z262⟩,⟨(R Z1407 u75 75),(R Z6650 u61 61),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2287 112),(R Z7539 u37 37),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3436⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5749,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z7002,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2477 112),(R Z7746 u37 37),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3735⟩,⟨⟨Z897,Z6136,Z897,Z897⟩,⟨Z1814,(R Z7129 u37 37),Z1814,Z1814⟩,(R (R Z2890 u118 118) u119 119),Z4779⟩,⟨⟨(R u55 Z1167 55),Z6410,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2071 112),(R Z7377 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3147,Z5189⟩⟩,⟨⟨⟨Z303,Z5560,Z303,Z303⟩,⟨(R u96 Z1446 96),Z6887,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2341,(R (R Z7600 u54 54) u118 118),Z2341,Z2341⟩,Z3495⟩,⟨⟨Z634,Z5825,Z634,Z634⟩,⟨(R u32 Z1642 32),(R Z7053 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z7786 u61 61),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3831⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6234 u75 75),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1859 68),(R (R Z7151 u37 37) u61 61),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2962,Z4915⟩,⟨⟨(R u32 Z1221 32),Z6498,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2138,(R (R Z7418 u54 54) u118 118),Z2138,Z2138⟩,(R u55 Z3228 55),Z5250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5288,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z6572 u37 37),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2205,(R (R Z7474 u54 54) u118 118),Z2205,Z2205⟩,Z3321⟩,⟨⟨(R Z348 u69 69),Z5671,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1509 85),Z6937,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u112 Z2389 112),(R Z7697 u37 37),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3613⟩,⟨⟨(R u74 Z714 74),(R Z6038 u75 75),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7085,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7817 u37 37) u61 61),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3878⟩,⟨⟨Z1019,Z6294,Z1019,Z1019⟩,⟨Z1984,(R (R Z7312 u37 37) u75 75),Z1984,Z1984⟩,(R (R Z3023 u51 51) u57 57),Z5066⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z5353,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨Z1360,(R Z6619 u37 37),Z1360,Z1360⟩,⟨(R u48 Z2255 48),(R (R Z7517 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3388⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5703,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1549 96),Z6983,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2437 112),(R (R Z7724 u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3651⟩,⟨⟨Z774,(R Z6098 u61 61),Z774,Z774⟩,⟨Z1770,Z7105,Z1770,Z1770⟩,(R u55 (R u53 Z2791 53) 55),Z4734⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z6342,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2038 48),(R Z7363 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3051,Z5141⟩⟩,⟨⟨⟨Z272,Z5416,Z272,Z272⟩,⟨(R Z1411 u75 75),Z6668,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2326,(R (R Z7545 u37 37) u61 61),Z2326,Z2326⟩,Z3445⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5767,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1600 96),Z7007,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),(R (R Z7760 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3760⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6140 u37 37),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1820,(R Z7137 u37 37),Z1820,Z1820⟩,(R u113 Z2927 113),Z4841⟩,⟨⟨(R u85 Z1186 85),(R Z6420 u37 37),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2084,(R (R Z7382 u61 61) u75 75),Z2084,Z2084⟩,(R Z3155 u117 117),Z5213⟩⟩,⟨⟨⟨Z310,Z5573,Z310,Z310⟩,⟨(R u96 Z1456 96),(R Z6893 u37 37),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2345,(R Z7606 u37 37),Z2345,Z2345⟩,Z3501⟩,⟨⟨(R Z643 u9 9),Z5834,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1646 96),(R Z7059 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2556 113),Z7794,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3854⟩,⟨⟨Z972,(R Z6250 u75 75),Z972,Z972⟩,⟨Z1865,Z7156,Z1865,Z1865⟩,Z2984,Z4931⟩,⟨⟨(R u96 Z1236 96),Z6508,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2164,Z7438,Z2164,Z2164⟩,Z3260,Z5255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5299,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1316,(R (R Z6582 u54 54) u118 118),Z1316,Z1316⟩,⟨Z2227,Z7490,Z2227,Z2227⟩,Z3326⟩,⟨⟨Z353,Z5683,Z353,Z353⟩,⟨Z1515,(R (R Z6941 u54 54) u118 118),Z1515,Z1515⟩,⟨(R u48 Z2405 48),Z7703,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3619⟩,⟨⟨Z735,Z6050,Z735,Z735⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7090 u54 54) u118 118),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2671,(R (R (R Z7826 u54 54) u61 61) u118 118),Z2671,Z2671⟩,Z3885⟩,⟨⟨(R u68 Z1025 68),Z6308,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1999 u37 37),(R Z7344 u75 75),(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z3032,Z5070⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5368,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1375,(R (R Z6626 u37 37) u61 61),Z1375,Z1375⟩,⟨(R u112 Z2269 112),Z7529,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3424⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5707,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),(R (R Z6987 u54 54) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2466 48),Z7734,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3699⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6114,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,(R Z7120 u37 37),Z1797,Z1797⟩,(R u55 (R u53 Z2801 53) 55),Z4757⟩,⟨⟨(R u85 Z1126 85),Z6362,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2045 48),(R Z7368 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3077,Z5145⟩⟩,⟨⟨⟨Z293,Z5507,Z293,Z293⟩,⟨(R u32 Z1425 32),(R (R Z6684 u54 54) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2332,(R (R Z7552 u54 54) u118 118),Z2332,Z2332⟩,Z3451⟩,⟨⟨(R u68 Z611 68),Z5785,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1605 96),Z7016,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7771 u37 37) u54 54) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3793⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6150 u54 54) u118 118),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1846,Z7142,Z1846,Z1846⟩,(R u113 Z2934 113),Z4854⟩,⟨⟨(R u32 Z1206 32),(R (R Z6430 u54 54) u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R (R Z7391 u54 54) u61 61) u75 75) u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3180 u54 54) u61 61),Z5227⟩⟩,⟨⟨⟨Z320,Z5582,Z320,Z320⟩,⟨Z1472,Z6898,Z1472,Z1472⟩,⟨(R u48 Z2351 48),(R (R Z7611 u37 37) u61 61),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3509⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5857,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1650 96),(R (R (R Z7063 u54 54) u75 75) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2603 113),(R (R (R Z7798 u37 37) u54 54) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3859⟩,⟨⟨(R Z984 u81 81),(R Z6260 u75 75),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7164 u54 54) u118 118),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z2990,Z5001⟩,⟨⟨(R u96 Z1245 96),Z6524,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2171 74),(R (R Z7448 u54 54) u118 118),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u48 (R u32 Z3274 32) 48),Z5260⟩⟩⟩,⟨⟨⟨⟨(R u68 Z174 68),Z5305,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1342,Z6594,Z1342,Z1342⟩,⟨(R Z2238 u75 75),Z7494,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3333⟩,⟨⟨(R u68 Z380 68),Z5690,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1523 32),(R (R Z6954 u54 54) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7707 u37 37) u54 54) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3637⟩,⟨⟨Z740,(R Z6070 u37 37),Z740,Z740⟩,⟨Z1749,Z7096,Z1749,Z1749⟩,⟨Z2675,(R (R (R Z7836 u54 54) u61 61) u118 118),Z2675,Z2675⟩,Z4172⟩,⟨⟨Z1030,(R Z6318 u37 37),Z1030,Z1030⟩,⟨Z2016,(R (R (R Z7348 u54 54) u75 75) u118 118),Z2016,Z2016⟩,Z3042,Z5097⟩⟩,⟨⟨⟨Z256,Z5389,Z256,Z256⟩,⟨Z1388,(R (R Z6636 u54 54) u118 118),Z1388,Z1388⟩,⟨(R u112 Z2279 112),(R (R Z7534 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3430⟩,⟨⟨Z531,Z5743,Z531,Z531⟩,⟨(R u32 Z1574 32),(R Z6993 u37 37),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2473 112),(R Z7741 u37 37),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3706⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6128,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1808,Z7125,Z1808,Z1808⟩,(R u55 (R Z2812 u51 51) 55),Z4773⟩,⟨⟨Z1138,(R (R Z6382 u54 54) u118 118),Z1138,Z1138⟩,⟨(R u112 Z2058 112),(R (R (R (R Z7372 u37 37) u54 54) u75 75) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3082,Z5183⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5531,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1432 32),(R Z6708 u61 61),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2337,(R (R Z7583 u54 54) u118 118),Z2337,Z2337⟩,Z3460⟩,⟨⟨Z622,Z5813,Z622,Z622⟩,⟨Z1624,(R (R Z7022 u54 54) u118 118),Z1624,Z1624⟩,⟨(R u113 Z2509 113),(R (R Z7777 u54 54) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3826⟩,⟨⟨Z936,Z6162,Z936,Z936⟩,⟨(R u68 Z1854 68),(R Z7146 u37 37),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2942,Z4902⟩,⟨⟨(R u32 Z1215 32),Z6444,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2133 u73 73),Z7398,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3191,Z5236⟩⟩,⟨⟨⟨Z333,Z5603,Z333,Z333⟩,⟨(R u85 Z1497 85),(R Z6922 u75 75),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2364 48),(R (R Z7625 u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3553⟩,⟨⟨Z671,Z5865,Z671,Z671⟩,⟨(R u96 Z1654 96),Z7071,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2616 113),(R Z7805 u37 37),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3863⟩,⟨⟨Z989,(R Z6272 u75 75),Z989,Z989⟩,⟨Z1955,(R Z7296 u75 75),Z1955,Z1955⟩,Z2996,Z5043⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6534,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2179,Z7458,Z2179,Z2179⟩,(R u112 (R u96 Z3300 96) 112),Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z5279,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R (R Z1301 u73 73) u81 81),(R (R Z6552 u54 54) u118 118),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2198,Z7471,Z2198,Z2198⟩,Z3318⟩,⟨⟨Z345,Z5666,Z345,Z345⟩,⟨(R u85 Z1506 85),(R Z6930 u75 75),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2385 112),(R Z7689 u37 37),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3564⟩,⟨⟨(R u74 Z702 74),(R (R Z5934 u54 54) u118 118),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7077 u54 54) u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2646,(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),Z2646,Z2646⟩,Z3874⟩,⟨⟨(R Z1015 u4 4),(R Z6288 u75 75),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1974 u118 118),(R (R Z7306 u61 61) u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3006,Z5061⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5336,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u74 Z1350 74),(R Z6607 u37 37),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2249 48),(R Z7500 u61 61),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3375⟩,⟨⟨(R u74 Z498 74),Z5699,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1546 96),Z6969,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2434 112),(R (R Z7713 u54 54) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3645⟩,⟨⟨(R Z771 u75 75),(R (R Z6084 u54 54) u118 118),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R Z1762 u66 66),Z7101,(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2680,Z4620⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z6332 u54 54) u118 118),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z2027 u119 119),(R (R (R Z7357 u54 54) u75 75) u118 118),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3048,Z5133⟩⟩,⟨⟨⟨Z263,Z5405,Z263,Z263⟩,⟨Z1408,(R Z6652 u61 61),Z1408,Z1408⟩,⟨Z2295,(R Z7540 u37 37),Z2295,Z2295⟩,Z3437⟩,⟨⟨Z565,Z5760,Z565,Z565⟩,⟨(R u32 Z1580 32),Z7003,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2478 112),(R (R Z7749 u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3756⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6137 u37 37),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1815,Z7130,Z1815,Z1815⟩,(R Z2892 u118 118),Z4793⟩,⟨⟨(R u85 Z1175 85),Z6414,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2073 112),(R (R (R Z7378 u54 54) u75 75) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3150,Z5197⟩⟩,⟨⟨⟨Z304,Z5562,Z304,Z304⟩,⟨(R u96 Z1450 96),Z6888,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2342,Z7602,Z2342,Z2342⟩,Z3496⟩,⟨⟨Z638,Z5827,Z638,Z638⟩,⟨(R u96 Z1643 96),(R Z7054 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2550 113),(R (R Z7788 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3842⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6236 u75 75),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1860 68),Z7152,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2965,Z4916⟩,⟨⟨(R u96 Z1229 96),(R Z6502 u37 37),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2141,Z7434,Z2141,Z2141⟩,(R Z3234 u61 61),Z5252⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5291,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1307,Z6574,Z1307,Z1307⟩,⟨Z2209,(R (R Z7480 u54 54) u118 118),Z2209,Z2209⟩,Z3323⟩,⟨⟨(R Z349 u69 69),Z5674,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1510 85),(R Z6938 u37 37),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2390 112),Z7699,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3615⟩,⟨⟨(R u74 Z715 74),Z6042,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1712,Z7086,Z1712,Z1712⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7818 u54 54) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3879⟩,⟨⟨Z1022,Z6298,Z1022,Z1022⟩,⟨(R u55 Z1994 55),(R (R (R Z7315 u54 54) u75 75) u118 118),(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R (R Z3025 u51 51) u57 57),Z5067⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z5359,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1363,(R Z6620 u37 37),Z1363,Z1363⟩,⟨(R u48 Z2259 48),Z7522,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3394⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5704,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1556 96),(R Z6984 u37 37),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2457 48),(R (R Z7725 u54 54) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3660⟩,⟨⟨(R Z775 u75 75),(R Z6106 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7106 u61 61),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u55 Z2795 55),Z4745⟩,⟨⟨Z1095,Z6344,Z1095,Z1095⟩,⟨(R u48 Z2039 48),(R Z7364 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3052,Z5142⟩⟩,⟨⟨⟨Z287,Z5453,Z287,Z287⟩,⟨(R Z1412 u75 75),(R Z6672 u61 61),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2327,(R (R Z7547 u54 54) u118 118),Z2327,Z2327⟩,Z3446⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z5775,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u96 Z1601 96),(R Z7008 u61 61),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7762 u54 54) u61 61) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3762⟩,⟨⟨Z920,Z6142,Z920,Z920⟩,⟨Z1821,Z7138,Z1821,Z1821⟩,(R u113 Z2928 113),Z4842⟩,⟨⟨(R u85 Z1188 85),Z6422,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z7383 u54 54) u75 75) u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3156 u117 117),Z5216⟩⟩,⟨⟨⟨Z314,Z5574,Z314,Z314⟩,⟨(R u96 Z1457 96),Z6894,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2346,(R (R (R Z7607 u37 37) u54 54) u118 118),Z2346,Z2346⟩,Z3503⟩,⟨⟨(R Z644 u9 9),Z5836,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1647 96),(R (R Z7060 u37 37) u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2557 113),(R Z7795 u61 61),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3855⟩,⟨⟨Z979,(R Z6252 u75 75),Z979,Z979⟩,⟨Z1899,(R Z7157 u61 61),Z1899,Z1899⟩,Z2985,Z4932⟩,⟨⟨(R u96 Z1238 96),Z6510,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2167,(R (R Z7439 u54 54) u118 118),Z2167,Z2167⟩,(R Z3261 u119 119),Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5302,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1333 u10 10),(R (R Z6584 u54 54) u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2229,Z7491,Z2229,Z2229⟩,Z3327⟩,⟨⟨Z377,Z5684,Z377,Z377⟩,⟨(R u32 Z1520 32),Z6943,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),(R Z7704 u61 61),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3620⟩,⟨⟨Z736,Z6058,Z736,Z736⟩,⟨(R (R Z1735 u33 33) u50 50),Z7092,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2672,Z7830,Z2672,Z2672⟩,Z3886⟩,⟨⟨(R u68 Z1027 68),Z6310,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z2004,(R (R Z7345 u37 37) u75 75),Z2004,Z2004⟩,Z3035,Z5071⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5374,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1376,(R (R Z6628 u37 37) u61 61),Z1376,Z1376⟩,⟨(R u112 Z2273 112),(R Z7530 u61 61),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3425⟩,⟨⟨Z518,Z5712,Z518,Z518⟩,⟨(R u96 Z1560 96),Z6989,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2467 48),Z7735,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3701⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6116,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1798,Z7121,Z1798,Z1798⟩,(R u55 (R u53 Z2802 53) 55),Z4763⟩,⟨⟨(R u85 Z1127 85),Z6366,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2047 48),(R (R Z7369 u61 61) u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3078,Z5146⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5513,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),(R (R (R Z6686 u54 54) u61 61) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2333,(R (R Z7558 u54 54) u118 118),Z2333,Z2333⟩,Z3452⟩,⟨⟨Z618,Z5787,Z618,Z618⟩,⟨(R u96 Z1606 96),(R (R Z7017 u54 54) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2487 112),(R Z7773 u37 37),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3800⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z6152 u54 54) u118 118),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1847,Z7143,Z1847,Z1847⟩,(R u113 Z2936 113),Z4875⟩,⟨⟨(R u32 Z1209 32),(R (R Z6432 u54 54) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R Z7395 u75 75),Z2110,Z2110⟩,(R Z3181 u61 61),Z5230⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5585,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1487 u21 21),Z6899,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2352 48),(R (R Z7613 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3510⟩,⟨⟨(R Z668 u69 69),Z5859,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1651 96),(R Z7066 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2604 113),(R Z7800 u37 37),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3860⟩,⟨⟨(R Z985 u81 81),(R (R Z6262 u37 37) u75 75),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1924,(R (R (R Z7166 u54 54) u61 61) u118 118),Z1924,Z1924⟩,Z2993,Z5007⟩,⟨⟨Z1254,Z6526,Z1254,Z1254⟩,⟨(R u74 Z2172 74),Z7454,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R u48 (R u32 Z3280 32) 48),Z5261⟩⟩⟩,⟨⟨⟨⟨(R u68 Z175 68),Z5306,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u74 Z1343 74),Z6596,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2239 u75 75),Z7495,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3335⟩,⟨⟨(R u68 Z385 68),Z5692,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1531 32),Z6962,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2430 112),(R Z7709 u37 37),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3639⟩,⟨⟨Z741,Z6074,Z741,Z741⟩,⟨Z1750,Z7097,Z1750,Z1750⟩,⟨Z2676,(R (R (R Z7847 u54 54) u61 61) u118 118),Z2676,Z2676⟩,Z4212⟩,⟨⟨(R u68 Z1031 68),Z6322,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2018,(R Z7350 u75 75),Z2018,Z2018⟩,Z3043,Z5104⟩⟩,⟨⟨⟨Z258,Z5391,Z258,Z258⟩,⟨Z1395,Z6644,Z1395,Z1395⟩,⟨(R u112 Z2280 112),Z7536,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3432⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5744,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z6994,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2474 112),(R Z7742 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6130,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1809,Z7126,Z1809,Z1809⟩,Z2840,Z4775⟩,⟨⟨(R Z1147 u118 118),(R (R Z6384 u54 54) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2061 112),(R (R Z7374 u37 37) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3101,Z5184⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5543,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),(R Z6710 u61 61),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2338,(R (R Z7592 u54 54) u118 118),Z2338,Z2338⟩,Z3465⟩,⟨⟨Z628,Z5815,Z628,Z628⟩,⟨(R u32 Z1628 32),(R (R Z7028 u54 54) u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2512 113),(R Z7781 u61 61),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3827⟩,⟨⟨Z941,Z6164,Z941,Z941⟩,⟨Z1856,(R (R (R Z7147 u37 37) u54 54) u118 118),Z1856,Z1856⟩,Z2946,Z4904⟩,⟨⟨(R u32 Z1216 32),(R Z6446 u61 61),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2134 u73 73),Z7401,(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R Z3208 u118 118),Z5242⟩⟩,⟨⟨⟨Z334,Z5624,Z334,Z334⟩,⟨(R u85 Z1500 85),(R Z6923 u75 75),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2375 112),(R (R (R Z7626 u54 54) u61 61) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3555⟩,⟨⟨Z679,Z5870,Z679,Z679⟩,⟨(R u96 Z1655 96),Z7072,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2617 113),(R Z7806 u37 37),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3864⟩,⟨⟨Z990,(R (R (R Z6274 u54 54) u75 75) u118 118),Z990,Z990⟩,⟨Z1957,(R Z7297 u75 75),Z1957,Z1957⟩,Z2997,Z5046⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6538 u37 37),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2180 74),Z7459,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u112 (R u96 Z3306 96) 112),Z5265⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22847 ok22847)
