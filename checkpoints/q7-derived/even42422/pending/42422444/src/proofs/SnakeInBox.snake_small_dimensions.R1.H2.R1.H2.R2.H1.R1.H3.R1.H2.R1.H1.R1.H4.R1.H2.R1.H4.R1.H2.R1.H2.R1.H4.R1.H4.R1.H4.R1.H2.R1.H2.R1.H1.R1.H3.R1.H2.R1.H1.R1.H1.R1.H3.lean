import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s19265 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 108860778528776) (lf 1138823) (lf 1138823)) (lf 16174686383) (lf 122610245001371) (lf 3285391)) (node (node (lf 1216014783430656015) (lf 9932963860) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 16980091053) (lf 66528037642281) (lf 9372026940224896368670)) (node (node (lf 7969822190145161560200) (lf 1125984577426128922) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 114912455598217) (lf 68727732068443) (lf 8855419052257054507084)) (node (lf 1324114368627277863) (lf 14027432137) (lf 3178789) (lf 1056790))) (node (node (node (lf 84122371432583) (lf 90169349013516) (lf 84122371432583) (lf 84122371432583)) (lf 846777897163456660) (lf 16980353229) (lf 3473785)) (node (node (lf 1187857) (lf 891802890870751254) (lf 1187857) (lf 1187857)) (lf 1564833) (lf 13429788193594314407980) (lf 9371864816135868874792)) (node (node (lf 51131384569877) (lf 9224281854147646013476) (lf 51131384569877) (lf 51131384569877)) (lf 120410282221707) (lf 114852675792886373586534460) (lf 9298276025712291807322)) (node (lf 92919941079177) (lf 102762974726248130400518164) (lf 3350935) (lf 1125990077601628196))) (node (node (node (lf 10403029131) (lf 84671925010446) (lf 10403029131) (lf 10403029131)) (lf 8120639543) (lf 729169) (lf 9372026932528314974224)) (node (node (lf 5704491029) (lf 1126008766681628694) (lf 5704491029) (lf 5704491029)) (lf 178126521466949) (lf 8255348851) (lf 9372026947921477763116)) (node (node (lf 34636696870927) (lf 13154189380) (lf 34636696870927) (lf 34636696870927)) (lf 114912724033677) (lf 2105585) (lf 1157559253780561928)) (node (lf 1417261) (lf 14564384967) (lf 3457353) (lf 17248993398))) (node (node (node (lf 95118293049483) (lf 747678904554274836) (lf 95118293049483) (lf 95118293049483)) (lf 16845889723) (lf 876647) (lf 7600770212876601507868)) (node (node (lf 5838675991) (lf 10335649818) (lf 5838675991) (lf 5838675991)) (lf 117661570236615) (lf 140204310192311) (lf 9150666024534118629430)) (node (node (lf 1319071) (lf 884840) (lf 1319071) (lf 1319071)) (lf 13893198023) (lf 3408145) (lf 141296773808142)) (node (lf 12819226791) (lf 16711885013) (lf 3473761) (lf 141304022384748)))) (node (node (node (node (lf 13355786375) (lf 134149546344456) (lf 13355786375) (lf 13355786375)) (lf 16174686377) (lf 138003407790235) (lf 3482023)) (node (node (lf 113809185431687) (lf 137448886583316) (lf 113809185431687) (lf 113809185431687)) (lf 12819325103) (lf 13282196222757367775272) (lf 7822230227550390878248)) (node (node (lf 6107160603) (lf 747687705076613156) (lf 6107160603) (lf 6107160603)) (lf 936859236700815496) (lf 114248139091603013227069530) (lf 9372026965513663807564)) (node (lf 96218610196615) (lf 14027399313) (lf 3162407) (lf 141303619682326))) (node (node (node (lf 110511187370119) (lf 107761535320076) (lf 110511187370119) (lf 110511187370119)) (lf 1098981675319459988) (lf 6375989279) (lf 3244411)) (node (node (lf 82209907429036952849055752) (lf 91266713174038) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2105533) (lf 17047617742) (lf 9298239969427482083368)) (node (node (lf 85837127663781805736230924) (lf 111061815083046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 119860593516682) (lf 2089087) (lf 9372081028500401651824)) (node (lf 828759099802173604) (lf 14832804037) (lf 3547567) (lf 141298385125414))) (node (node (node (lf 1171595) (lf 91268994875406) (lf 1171595) (lf 1171595)) (lf 12416639157) (lf 1827025) (lf 6641584554839210524696)) (node (node (lf 46732801155093) (lf 1126034055449444374) (lf 46732801155093) (lf 46732801155093)) (lf 14295867589) (lf 68727597867061) (lf 9371765743541136310324)) (node (node (lf 52231030431767) (lf 137452107808836) (lf 52231030431767) (lf 52231030431767)) (lf 990906280989769868) (lf 3350935) (lf 1157509776025010188)) (node (lf 90673421238059478307602444) (lf 16577650887) (lf 3195211) (lf 1157559257807093828))) (node (node (node (lf 112711552868493) (lf 84672327663636) (lf 112711552868493) (lf 112711552868493)) (lf 4094074925) (lf 2007237) (lf 8043699236229295472668)) (node (node (lf 3691241495) (lf 7305793443383040573466) (lf 3691241495) (lf 3691241495)) (lf 1646665) (lf 139654554370230) (lf 7527172404258653405242)) (node (node (lf 1351717) (lf 16375513196) (lf 1351717) (lf 1351717)) (lf 13893165199) (lf 3522833) (lf 141296774479886)) (node (lf 1564847) (lf 1794139) (lf 3195235) (lf 6124949611188743929864)))) (node (node (node (node (lf 891803995215036551) (lf 909801898767892488) (lf 891803995215036551) (lf 891803995215036551)) (lf 64324987297813) (lf 6241755165) (lf 3277173)) (node (node (lf 96217938911367) (lf 9224470996535902896148) (lf 96217938911367) (lf 96217938911367)) (lf 12819226783) (lf 68726792478797) (lf 9371765736944066543656)) (node (node (lf 120409073885339) (lf 111061680865316) (lf 120409073885339) (lf 120409073885339)) (lf 1663051) (lf 140204578660539) (lf 9372026966613175435342)) (node (lf 100067236438150) (lf 1753300) (lf 3326247) (lf 17248239642))) (node (node (node (lf 110512261177481) (lf 9396125708) (lf 110512261177481) (lf 110512261177481)) (lf 135802505322663) (lf 14967070879) (lf 3441021)) (node (node (lf 7674638256168252850316) (lf 13556596758) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 2105521) (lf 17047339182) (lf 9372080988917983051816)) (node (node (lf 103914386137229) (lf 135251071254566) (lf 103914386137229) (lf 103914386137229)) (lf 59928551710733) (lf 17114783935) (lf 1157502079175065608)) (node (lf 828759099802157192) (lf 14295802005) (lf 3293509) (lf 13154656324))) (node (node (node (lf 1663115) (lf 108861181181966) (lf 1663115) (lf 1663115)) (lf 12416622761) (lf 1810641) (lf 7527091320773662916632)) (node (node (lf 117110136316053) (lf 91269800181786) (lf 117110136316053) (lf 117110136316053)) (lf 1468220762757857351) (lf 13724936101522781667380) (lf 8855337975369133785142)) (node (node (lf 999887088878043278) (lf 134153707094086) (lf 999887088878043278) (lf 999887088878043278)) (lf 44535523139599) (lf 3514795) (lf 10805673996)) (node (lf 11611185293) (lf 8120901717) (lf 3391821) (lf 141300801011786))) (node (node (node (lf 918828891648401546) (lf 90169885884436) (lf 918828891648401546) (lf 918828891648401546)) (lf 8389107741) (lf 7986815079) (lf 7379454321087469649950)) (node (node (lf 84628054252200188107210772) (lf 891797395594592282) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 57729259986953) (lf 113643749955258445145505848) (lf 9298276008120105762874)) (node (node (lf 160532187643941) (lf 137455329034356) (lf 160532187643941) (lf 160532187643941)) (lf 5436448785) (lf 3424537) (lf 17248190484)) (node (lf 7583703087) (lf 14832853195) (lf 3342691) (lf 81372987424776)))) (node (node (node (node (lf 40134926016521) (lf 9224038646573628030988) (lf 40134926016521) (lf 40134926016521)) (lf 93091568025198314593222676) (lf 14832853149) (lf 3277175)) (node (node (lf 7600842263877932630150) (lf 882790193923571734) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 96718788214909369626001440) (lf 68727060930605) (lf 7527172394363048755240)) (node (node (lf 981886983818403978) (lf 135250937036836) (lf 981886983818403978) (lf 981886983818403978)) (lf 1486246157188956235) (lf 138555311210682) (lf 9372026971011221946454)) (node (lf 57727112224777) (lf 51132995510293) (lf 3506477) (lf 1157559254988521498))) (node (node (node (lf 900812294115631238) (lf 81373390077966) (lf 900812294115631238) (lf 900812294115631238)) (lf 135252279746726) (lf 17114587343) (lf 7526983229984559317008)) (node (node (lf 221205) (lf 16509747222) (lf 221205) (lf 221205)) (lf 46734412161093) (lf 111225898279994892218925104) (lf 9150503889449974857772)) (node (node (lf 8117414157133615939732) (lf 91266713714726) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 114912724082829) (lf 1056881) (lf 1157532865501102088)) (node (lf 12483674284) (lf 9003002018649834291348) (lf 3227975) (lf 17248632906))) (node (node (node (lf 42334217707533) (lf 134149948997646) (lf 42334217707533) (lf 42334217707533)) (lf 1531963) (lf 2105561) (lf 9372062965723380514840)) (node (node (lf 116560313385109) (lf 107762474844186) (lf 116560313385109) (lf 116560313385109)) (lf 118211393167559) (lf 2023543) (lf 9371864823832450269238)) (node (node (lf 270367) (lf 13556875338) (lf 270367) (lf 270367)) (lf 114912858300559) (lf 3326221) (lf 141296640294924)) (node (lf 1433647) (lf 14564384969) (lf 3359063) (lf 141303619682408))) (node (node (node (lf 25840603766799) (lf 9076545763175022510100) (lf 25840603766799) (lf 25840603766799)) (lf 16980091067) (lf 7986798631) (lf 9371765731446508404766)) (node (node (lf 119307280490633) (lf 1098962979259219994) (lf 119307280490633) (lf 119307280490633)) (lf 114912455614661) (lf 2056315) (lf 9372026963314640552008)) (node (node (lf 12148088997) (lf 9224480030123436720196) (lf 12148088997) (lf 12148088997)) (lf 14027448525) (lf 3440925) (lf 1157560354097512468)) (node (lf 7583703081) (lf 14967070923) (lf 3342697) (lf 693629116385280008))))) (node (node (node (node (node (lf 1130630) (lf 111059801817096) (lf 1130630) (lf 1130630)) (lf 11879686313) (lf 16846119115) (lf 3408241)) (node (node (lf 1216014783430770703) (lf 9932996628) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 16980091037) (lf 62129453998121) (lf 9372080983420424912926)) (node (node (lf 1269787) (lf 9224470999834437779482) (lf 1269787) (lf 1269787)) (lf 119310502109321) (lf 68727731871803) (lf 9150566957436944203852)) (node (lf 1324114369164148775) (lf 16174948557) (lf 3195173) (lf 2105366))) (node (node (node (lf 92918464454791) (lf 738667311950757900) (lf 92918464454791) (lf 92918464454791)) (lf 1098981675520925860) (lf 14832738461) (lf 3506553)) (node (node (lf 9346855575561) (lf 90167201529878) (lf 9346855575561) (lf 9346855575561)) (lf 2105535) (lf 13429734148749316948012) (lf 7822347321140702724136)) (node (node (lf 85835946946058649289785356) (lf 1125990074984267812) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 119860593524939) (lf 1153060609606975676) (lf 9372063002007264231514)) (node (lf 101716168335497) (lf 14564368581) (lf 3408193) (lf 1157562554194542628))) (node (node (node (lf 1155211) (lf 7231817309306648477710) (lf 1155211) (lf 1155211)) (lf 8120639541) (lf 106390194915959185433296928) (lf 9372080975723843518480)) (node (node (lf 5704687637) (lf 135247849914390) (lf 5704687637) (lf 5704687637)) (lf 117111747322053) (lf 8255365235) (lf 9298276000423524368428)) (node (node (lf 52228882915343) (lf 13154222148) (lf 52228882915343) (lf 52228882915343)) (lf 990906280989769924) (lf 3187075) (lf 1157503178955145228)) (node (lf 59926672416781) (lf 16577667287) (lf 3490121) (lf 17249026170))) (node (node (node (lf 112710479093899) (lf 9932292116) (lf 112710479093899) (lf 112710479093899)) (lf 16845856923) (lf 942183) (lf 6641584557038233780252)) (node (node (lf 30238650343447) (lf 134150754304026) (lf 30238650343447) (lf 30238650343447)) (lf 113263121064070) (lf 139654621749462) (lf 9372026953419035902006)) (node (node (lf 1319069) (lf 16375513192) (lf 1319069) (lf 1319069)) (lf 14966972619) (lf 3440913) (lf 1157509776159227918)) (node (lf 11745419407) (lf 14564368537) (lf 3514795) (lf 1157560360539963508)))) (node (node (node (node (lf 11208351879) (lf 135249057988616) (lf 11208351879) (lf 11208351879)) (lf 16174686353) (lf 9224371956933029609626) (lf 3506545)) (node (node (lf 96217938927759) (lf 81371109064724) (lf 96217938927759) (lf 96217938927759)) (lf 12819325087) (lf 8255283307) (lf 7379517376979811090472)) (node (node (lf 6107389979) (lf 747687705345048612) (lf 6107389979) (lf 6107389979)) (lf 972888033719779464) (lf 114248139091603013227069498) (lf 9298276018015710412876)) (node (lf 100067236446375) (lf 16174948497) (lf 3211559) (lf 141303753916438))) (node (node (node (lf 110512261111943) (lf 108861046964236) (lf 110512261111943) (lf 110512261111943)) (lf 9002857885867424645268) (lf 14967070935) (lf 3277179)) (node (node (lf 79724190736521) (lf 1125991174495322134) (lf 79724190736521) (lf 79724190736521)) (lf 1515697) (lf 17047617710) (lf 9372026945722454507560)) (node (node (lf 86322065875085) (lf 11140923430) (lf 86322065875085) (lf 86322065875085)) (lf 1679437) (lf 17114816759) (lf 9372081032898448162936)) (node (lf 792726454291169416) (lf 16443482325) (lf 3178821) (lf 1157559255793827878))) (node (node (node (lf 13624270987) (lf 747675610448707598) (lf 13624270987) (lf 13624270987)) (lf 12416639145) (lf 2105567) (lf 7379454317788934766616)) (node (node (lf 46732801187861) (lf 1126035154961088534) (lf 46732801187861) (lf 46732801187861)) (lf 116561924391109) (lf 66528305913909) (lf 9371864822732938641460)) (node (node (lf 86441664369572614550798350) (lf 111063962566726) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 990904631520952460) (lf 3416479) (lf 738678858970333196)) (node (lf 11879686309) (lf 1108007568621101254) (lf 3244363) (lf 1157560357318737988))) (node (node (node (lf 112711552966797) (lf 7231817312605183361044) (lf 112711552966797) (lf 112711552966797)) (lf 8389107765) (lf 2007205) (lf 9371864809538799108124)) (node (node (lf 5838725143) (lf 882790196339834906) (lf 5838725143) (lf 5838725143)) (lf 48933166964805) (lf 2039929) (lf 8855419042361449857082)) (node (node (lf 29140078370853) (lf 16509747308) (lf 29140078370853) (lf 29140078370853)) (lf 8191291231262545068174) (lf 3522835) (lf 141296774512654)) (node (lf 1433743) (lf 67626206978123) (lf 3228003) (lf 76974940848136)))) (node (node (node (node (lf 1122313) (lf 78074720927756) (lf 1122313) (lf 1122313)) (lf 11363464596172608667668) (lf 8389369885) (lf 3342709)) (node (node (lf 113810124955783) (lf 9224480003735157653524) (lf 113810124955783) (lf 113810124955783)) (lf 17114325167) (lf 68726792478765) (lf 8043618178033072422952)) (node (node (lf 120409073901723) (lf 11006705700) (lf 120409073901723) (lf 120409073901723)) (lf 58829174317131) (lf 139654890217690) (lf 9372081009808703979598)) (node (lf 22542605918217) (lf 1786068) (lf 3457321) (lf 1157536165243994138))) (node (node (node (lf 110512261243017) (lf 134149814779916) (lf 110512261243017) (lf 110512261243017)) (lf 104465954168998) (lf 14967038159) (lf 3506557)) (node (node (lf 7674638256168252850312) (lf 851990) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 2105505) (lf 1974385) (lf 9371765739143089799212)) (node (node (lf 121506572181645) (lf 137450094542886) (lf 121506572181645) (lf 121506572181645)) (lf 59928551661581) (lf 9445881521099733975230) (lf 1157503178686709768)) (node (lf 12550791341) (lf 16443416725) (lf 3342661) (lf 13288128545))) (node (node (node (lf 1155085) (lf 111060204470286) (lf 1155085) (lf 1155085)) (lf 12416622745) (lf 2105565) (lf 9371765728147973521432)) (node (node (lf 117110136348821) (lf 747682207518474266) (lf 117110136348821) (lf 117110136348821)) (lf 1468229558850879559) (lf 16712114389) (lf 9150485880549023481910)) (node (node (lf 999903581619609754) (lf 135253218738246) (lf 999903581619609754) (lf 999903581619609754)) (lf 43435743043599) (lf 3547567) (lf 882794047046451212)) (node (lf 12684992653) (lf 8120901705) (lf 3490125) (lf 1157559258209747018))) (node (node (node (lf 918828892453707914) (lf 738671709997269012) (lf 918828892453707914) (lf 918828892453707914)) (lf 12685107381) (lf 7047274567) (lf 7527046288075924013086)) (node (node (lf 84628054252200188107210760) (lf 891797395863027738) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 57729259970569) (lf 113643749955257345633878072) (lf 9372062984415078187066)) (node (node (lf 160532187676709) (lf 137455463252086) (lf 160532187676709) (lf 160532187676709)) (lf 7583965257) (lf 3473689) (lf 141297177133076)) (node (lf 3288702993) (lf 16846135515) (lf 3178857) (lf 9126985736)))) (node (node (node (node (lf 40134926082057) (lf 9395421196) (lf 40134926082057) (lf 40134926082057)) (lf 101716973625493) (lf 14832804045) (lf 3408249)) (node (node (lf 7600842271574581174410) (lf 84669374873622) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1564861) (lf 62129722466349) (lf 7600959370658021179432)) (node (node (lf 981886983952621706) (lf 137449960325156) (lf 981886983952621706) (lf 981886983952621706)) (lf 1486246157188972619) (lf 139654822838458) (lf 9372081014206750490710)) (node (lf 89464347826477860678565896) (lf 64327672045589) (lf 3391797) (lf 1157562553523453978))) (node (node (node (lf 900812294652502150) (lf 666610817424326670) (lf 900812294652502150) (lf 900812294652502150)) (lf 1107989974287311014) (lf 14966972575) (lf 9371765723749927010320)) (node (node (lf 221207) (lf 16778215446) (lf 221207) (lf 221207)) (lf 1459212463857270853) (lf 16174948529) (lf 9298077842039919706156)) (node (node (lf 8117414157133615939724) (lf 1107976775717945382) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 121509793849541) (lf 2105599) (lf 1157533965012746248)) (node (lf 11678351498) (lf 1761367) (lf 3293511) (lf 2105448))) (node (node (node (lf 42334217805837) (lf 135249460641806) (lf 42334217805837) (lf 42334217805837)) (lf 12685107355) (lf 2105553) (lf 9372080980121890029592)) (node (node (lf 116560313417877) (lf 108861986488346) (lf 116560313417877) (lf 116560313417877)) (lf 113812943986823) (lf 66528440148023) (lf 9371873831031705026614)) (node (node (lf 270365) (lf 134153975529546) (lf 270365) (lf 270365)) (lf 14027448519) (lf 3211535) (lf 1157559254048997388)) (node (lf 11879702695) (lf 16711885015) (lf 3318163) (lf 141303753916520))) (node (node (node (lf 43432789811215) (lf 107762072190996) (lf 43432789811215) (lf 43432789811215)) (lf 12685058221) (lf 6912794663) (lf 7600977379558972555294)) (node (node (lf 972865490711117960) (lf 1125984577426096154) (lf 972865490711117960) (lf 972865490711117960)) (lf 119310502125765) (lf 69827377979507) (lf 9372062992111659581512)) (node (node (lf 12148121765) (lf 909835983359918150) (lf 12148121765) (lf 12148121765)) (lf 14027448521) (lf 3473693) (lf 141298250317846)) (node (lf 7583703057) (lf 16846151899) (lf 3178861) (lf 90169080578056))))) (node (node (node (node (node (lf 9597689991) (lf 9127657480) (lf 9597689991) (lf 9597689991)) (lf 11879686289) (lf 14698504347) (lf 3441009)) (node (node (lf 87420906365063) (lf 134150351650836) (lf 87420906365063) (lf 87420906365063)) (lf 4228341815) (lf 66527500509225) (lf 7527046293573482151976)) (node (node (lf 50029859676187) (lf 9224480007033692536858) (lf 50029859676187) (lf 50029859676187)) (lf 972891882211819716) (lf 69827243696219) (lf 9298140910026889052236)) (node (lf 1324114369164197927) (lf 14027432081) (lf 3309861) (lf 17247830038))) (node (node (node (lf 110510650499207) (lf 91268860657676) (lf 110510650499207) (lf 110510650499207)) (lf 1098981675520925844) (lf 16980353181) (lf 3187075)) (node (node (lf 82209907429036952849072140) (lf 11140382742) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1548473) (lf 13429788191944845393964) (lf 9298140890235679752232)) (node (node (lf 85837127663781805736280084) (lf 107763280150566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 113263389532298) (lf 1153060609606779068) (lf 9298276037806919712880)) (node (lf 101716168319113) (lf 16443449557) (lf 3473729) (lf 17248337958))) (node (node (node (lf 13624254603) (lf 693632414920163342) (lf 13624254603) (lf 13624254603)) (lf 8120639529) (lf 1827037) (lf 7526974227183351070744)) (node (node (lf 29139004497941) (lf 137447141638166) (lf 29139004497941) (lf 29139004497941)) (lf 13758963909) (lf 2007157) (lf 9372080991117006307372)) (node (node (lf 34636696838159) (lf 134153572876356) (lf 34636696838159) (lf 34636696838159)) (lf 8117504253868195217548) (lf 3252619) (lf 1157506477490077708)) (node (lf 59926403915789) (lf 14967038151) (lf 3539273) (lf 141300398358596))) (node (node (node (lf 95118293082253) (lf 882786895388655636) (lf 95118293082253) (lf 95118293082253)) (lf 1126004373065261210) (lf 942187) (lf 7527046286976412385308)) (node (node (lf 47830836387863) (lf 135250265948186) (lf 47830836387863) (lf 47830836387863)) (lf 117661167575174) (lf 139654621749430) (lf 9372062982216054931510)) (node (node (lf 1319065) (lf 16509747304) (lf 1319065) (lf 1319065)) (lf 13893197967) (lf 3457297) (lf 1157515273717448718)) (node (lf 1433767) (lf 14564270233) (lf 3539297) (lf 1157562559563251828)))) (node (node (node (node (lf 13355835527) (lf 137448081276936) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 6241820701) (lf 3539313)) (node (node (lf 113811198713999) (lf 1125981278891212820) (lf 113811198713999) (lf 113811198713999)) (lf 17114325179) (lf 7315742795) (lf 8855256902879259574312)) (node (node (lf 87421711769739) (lf 107763145932836) (lf 87421711769739) (lf 87421711769739)) (lf 972891882211819656) (lf 114248065300118170422165562) (lf 9372062994310682837068)) (node (lf 95668787273862) (lf 14698602709) (lf 3260711) (lf 1157515274522755098))) (node (node (node (lf 92919001391241) (lf 111060070252556) (lf 92919001391241) (lf 92919001391241)) (lf 65424633159703) (lf 14967070927) (lf 3391869)) (node (node (lf 114908697059469) (lf 13153894422) (lf 114908697059469) (lf 114908697059469)) (lf 1515681) (lf 16107815086) (lf 9298275998224501112872)) (node (node (lf 103914386186389) (lf 11140956198) (lf 103914386186389) (lf 103914386186389)) (lf 59928551710789) (lf 17114816735) (lf 17247830049)) (node (lf 828755251310133384) (lf 14832803989) (lf 3227973) (lf 1157560355305472038))) (node (node (node (lf 1269899) (lf 9076545759876487626766) (lf 1269899) (lf 1269899)) (lf 12416639129) (lf 1826977) (lf 7527046284777389129752)) (node (node (lf 99516339658901) (lf 90170288537626) (lf 99516339658901) (lf 99516339658901)) (lf 1630279) (lf 13724936103172250681428) (lf 9372026952319524274228)) (node (node (lf 122606218076303) (lf 13288407110) (lf 122606218076303) (lf 122606218076303)) (lf 990906280989720716) (lf 3449251) (lf 1157515273583230988)) (node (lf 11879686285) (lf 8120901719) (lf 3293515) (lf 1157562556342026308))) (node (node (node (lf 774704907479523466) (lf 693635713723482132) (lf 774704907479523466) (lf 774704907479523466)) (lf 4094009373) (lf 1613989) (lf 9372026939125384740892)) (node (node (lf 1253401) (lf 882790196608270362) (lf 1253401) (lf 1253401)) (lf 57729259987013) (lf 66528440393833) (lf 9150566947541339553850)) (node (node (lf 1315079681447624741) (lf 16778215532) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 5436465169) (lf 3375385) (lf 1157559254183215118)) (node (lf 12819226791) (lf 67626341195851) (lf 3260771) (lf 630578721870413832)))) (node (node (node (node (lf 22541666230281) (lf 81373255860236) (lf 22541666230281) (lf 22541666230281)) (lf 11363716799950966136868) (lf 14832853205) (lf 3211639)) (node (node (lf 113811198697607) (lf 747682203089190934) (lf 113811198697607) (lf 113811198697607)) (lf 17114325151) (lf 59930564993069) (lf 9297996775047603634216)) (node (node (lf 837756402579759242) (lf 11006738468) (lf 837756402579759242) (lf 837756402579759242)) (lf 1486237360290627659) (lf 139654890217658) (lf 9372026969911710318676)) (node (lf 57727112241189) (lf 1786070) (lf 3522857) (lf 141297579786266))) (node (node (node (lf 756688309946753158) (lf 135249326424076) (lf 756688309946753158) (lf 756688309946753158)) (lf 1107989974287311014) (lf 17114587351) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 884758) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9445588753034933305504) (lf 13577380161132188794928) (lf 8043699245025388494892)) (node (node (lf 121508719730837) (lf 891803992664358950) (lf 121508719730837) (lf 121508719730837)) (lf 100344827939109294114897932) (lf 2105473) (lf 1157506477221642248)) (node (lf 11745468555) (lf 119311307415701) (lf 3162439) (lf 13288611910))) (node (node (node (lf 24740957921293) (lf 9530310670) (lf 24740957921293) (lf 24740957921293)) (lf 12416524441) (lf 1810593) (lf 9371864807339775852568)) (node (node (lf 98966516727957) (lf 747682207786909722) (lf 98966516727957) (lf 98966516727957)) (lf 1468229559387750471) (lf 16443416757) (lf 9371846809433940754486)) (node (node (lf 8191210140627843104910) (lf 137452242026566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 114912858300615) (lf 3178761) (lf 1157532865769537548)) (node (lf 103915460010125) (lf 8120901657) (lf 3391829) (lf 1157562556744679498))) (node (node (node (lf 918828892453732493) (lf 91269397528596) (lf 918828892453732493) (lf 918828892453732493)) (lf 12685107373) (lf 7047274535) (lf 7527055295275178770462)) (node (node (lf 84628054252200188107194376) (lf 9224263834251578359834) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 99135754527527676485877768) (lf 1153058410315055288) (lf 9371864833728054919240)) (node (node (lf 99517413531813) (lf 9076897070334237114436) (lf 99517413531813) (lf 99517413531813)) (lf 5436416017) (lf 3490073) (lf 141297177165844)) (node (lf 7583703085) (lf 14832853147) (lf 3211625) (lf 84671522357256)))) (node (node (node (node (lf 1188989886728896521) (lf 84671790792716) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 103915996881045) (lf 16980353237) (lf 3424633)) (node (node (lf 7600842271574581174406) (lf 1125984577425457174) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1564857) (lf 68726792233005) (lf 9371846801737359360040)) (node (node (lf 1286173) (lf 7453376408669798318116) (lf 1286173) (lf 1286173)) (lf 120410416455883) (lf 68727732084845) (lf 9298239996915272777818)) (node (lf 97318121824421) (lf 64327135043605) (lf 3424565) (lf 141298250874916))) (node (node (node (lf 900812294652559497) (lf 9224038647673139658766) (lf 900812294652559497) (lf 900812294652559497)) (lf 135252682399910) (lf 17114587295) (lf 8043699229632225706000)) (node (node (lf 150634838016020) (lf 107759387836438) (lf 150634838016020) (lf 150634838016020)) (lf 178125984563269) (lf 140753663295664) (lf 9371864818334892130348)) (node (node (lf 8117414157133615890572) (lf 108864805060676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 112713566560397) (lf 2105597) (lf 141296371826696)) (node (lf 12483657866) (lf 65426780905495) (lf 3342663) (lf 2105452))) (node (node (node (lf 1207006484530069517) (lf 137448483930126) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 16845873339) (lf 1712289) (lf 6862900449926877265948)) (node (node (lf 2080579607) (lf 111061009776666) (lf 2080579607) (lf 2080579607)) (lf 118210990497927) (lf 113038991888536552793096246) (lf 9371900852629469298742)) (node (node (lf 270361) (lf 135253487173706) (lf 270361) (lf 270361)) (lf 14027448463) (lf 3326223) (lf 1157562552583929868)) (node (lf 11879702671) (lf 14564384921) (lf 3408225) (lf 141304022384744))) (node (node (node (lf 43433863553039) (lf 108861583835156) (lf 43433863553039) (lf 43433863553039)) (lf 12685058205) (lf 66528037642343) (lf 7896125284738862252062)) (node (node (lf 972878685320454292) (lf 1098962979259252762) (lf 972878685320454292) (lf 972878685320454292)) (lf 110514274869385) (lf 69827377979483) (lf 9372081006510169096264)) (node (node (lf 98967590600869) (lf 1107994367903989830) (lf 98967590600869) (lf 98967590600869)) (lf 16174948559) (lf 3490077) (lf 270358)) (node (lf 11879702701) (lf 14967070875) (lf 3244397) (lf 91268592222216))))) (node (node (node (node (node (lf 11208302727) (lf 9127690248) (lf 11208302727) (lf 11208302727)) (lf 16174686381) (lf 16846119067) (lf 3457393)) (node (node (lf 96216999387271) (lf 135249863294996) (lf 96216999387271) (lf 96216999387271)) (lf 12819325111) (lf 13282160193960348811304) (lf 9297933724652820332584)) (node (node (lf 6107144219) (lf 91270471270436) (lf 6107144219) (lf 6107144219)) (lf 7969930299079227113608) (lf 69827243499579) (lf 9298239989218691383372)) (node (lf 100617059377319) (lf 16174948553) (lf 3326245) (lf 17247862806))) (node (node (node (lf 92919001325703) (lf 747674510937079820) (lf 92919001325703) (lf 92919001325703)) (lf 1098979476296204436) (lf 6376054815) (lf 3219847)) (node (node (lf 82209907429036952849072136) (lf 91266444738582) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1548465) (lf 16174932143) (lf 9371927866530652176424)) (node (node (lf 85837127663781805736280076) (lf 108862791794726) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 119860459298954) (lf 1153060609204125884) (lf 9372063014101892137072)) (node (lf 6789194545579406164104) (lf 14564368533) (lf 3506497) (lf 141298385092646))) (node (node (node (lf 10403045515) (lf 90169483231246) (lf 10403045515) (lf 10403045515)) (lf 8120639513) (lf 1827033) (lf 7526983234382605828120)) (node (node (lf 46731190542357) (lf 1108019656671526934) (lf 46731190542357) (lf 46731190542357)) (lf 14295834821) (lf 68727597867093) (lf 9372080992216517935150)) (node (node (lf 52228882882575) (lf 135253084520516) (lf 52228882882575) (lf 52228882882575)) (lf 936861435992506508) (lf 3318163) (lf 141296639590412)) (node (lf 11068316686594672459788) (lf 16577716439) (lf 3162443) (lf 141300398391364))) (node (node (node (lf 112710479126669) (lf 6125012668180596998164) (lf 112710479126669) (lf 112710479126669)) (lf 4094124085) (lf 194621209395302) (lf 9371765730346996776988)) (node (node (lf 47832447000599) (lf 137449289236506) (lf 47832447000599) (lf 47832447000599)) (lf 117661570228358) (lf 1144050661371592886) (lf 9372080996614564446262)) (node (node (lf 1319057) (lf 16778215528) (lf 1319057) (lf 1319057)) (lf 14966972615) (lf 3490065) (lf 10805690382)) (node (lf 12819226767) (lf 16711884953) (lf 3162467) (lf 1157562559697469558)))) (node (node (node (node (lf 13356032135) (lf 882780301003620360) (lf 13356032135) (lf 13356032135)) (lf 64325524299813) (lf 8389369933) (lf 3178869)) (node (node (lf 113811198697611) (lf 9076897043945958047764) (lf 113811198697611) (lf 113811198697611)) (lf 17114325175) (lf 8255266891) (lf 9150404808059149271080)) (node (node (lf 120407060603019) (lf 108862657576996) (lf 120407060603019) (lf 120407060603019)) (lf 972891882211803272) (lf 114248139087094465260372026) (lf 9372081008709192351820)) (node (lf 100066833784966) (lf 14631485652) (lf 3309863) (lf 10805788698))) (node (node (node (lf 110511187435657) (lf 9396092940) (lf 110511187435657) (lf 110511187435657)) (lf 135802102669479) (lf 17114587355) (lf 3416479)) (node (node (lf 114908697043081) (lf 13288128534) (lf 114908697043081) (lf 114908697043081)) (lf 2105529) (lf 139654084542638) (lf 9372062974519473537064)) (node (node (lf 121506572230805) (lf 134151559610406) (lf 121506572230805) (lf 121506572230805)) (lf 42336231399437) (lf 17114783967) (lf 17247862817)) (node (lf 828759099802173576) (lf 16443416773) (lf 3260741) (lf 1157562554328760358))) (node (node (node (lf 13624369291) (lf 107761669537806) (lf 13624369291) (lf 13624369291)) (lf 16711622839) (lf 1810649) (lf 7527055291976643887128)) (node (node (lf 117108525703317) (lf 7305649328194964455450) (lf 117108525703317) (lf 117108525703317)) (lf 12027736550504854519879) (lf 13724936103172250681396) (lf 9372080995515052818484)) (node (node (lf 855771900802187406) (lf 13288439878) (lf 855771900802187406) (lf 855771900802187406)) (lf 1695823) (lf 3482023) (lf 1157516373094875148)) (node (lf 12684992677) (lf 5973385289) (lf 3342667) (lf 141300532576326))) (node (node (node (lf 918820095555379338) (lf 9224065672569438814228) (lf 918820095555379338) (lf 918820095555379338)) (lf 8389107757) (lf 16376168612) (lf 9372080982320913285148)) (node (node (lf 13745439023113) (lf 9224254827052323602458) (lf 13745439023113) (lf 13745439023113)) (lf 40136939708425) (lf 113643749955258445950812216) (lf 9298239979323086733370)) (node (node (lf 160531650773029) (lf 135256305746036) (lf 160531650773029) (lf 160531650773029)) (lf 7583965261) (lf 3408153) (lf 10805739540)) (node (lf 11745419407) (lf 67626072629275) (lf 3309923) (lf 78074452492296)))) (node (node (node (node (lf 40133852274697) (lf 666609717912698892) (lf 40133852274697) (lf 40133852274697)) (lf 11363716799950966136852) (lf 14832853197) (lf 3252619)) (node (node (lf 6420178585566483398790) (lf 10334978070) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 516157) (lf 68727060930637) (lf 9371783751342576058408)) (node (node (lf 981871590655615114) (lf 134151425392676) (lf 981871590655615114) (lf 981871590655615114)) (lf 1486246156383649867) (lf 1144052860663316666) (lf 9372081013107238862932)) (node (lf 57727112241161) (lf 1744981) (lf 3391789) (lf 141297579819034))) (node (node (node (lf 900803498022609030) (lf 137448349712396) (lf 900803498022609030) (lf 900803498022609030)) (lf 135252682408119) (lf 14967038111) (lf 7526956208386795044880)) (node (node (lf 188437) (lf 16375513110) (lf 188437) (lf 188437)) (lf 1613893) (lf 13577380161131920359472) (lf 8855355984270085161004)) (node (node (lf 8117288054694580748428) (lf 9076689888258703278118) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 114912724082885) (lf 1056893) (lf 1157516372826439688)) (node (lf 102266259734666) (lf 134704470204565) (lf 3211591) (lf 13557309514))) (node (node (node (lf 42333143965709) (lf 9530343438) (lf 42333143965709) (lf 42333143965709)) (lf 16711622809) (lf 1777873) (lf 9372026936926361485336)) (node (node (lf 116558702772373) (lf 9224119719063502241818) (lf 116558702772373) (lf 116558702772373)) (lf 1468229559387799623) (lf 1135043461982617780) (lf 9298077847537477845046)) (node (node (lf 999903581619609742) (lf 13556842570) (lf 999903581619609742) (lf 999903581619609742)) (lf 14027448523) (lf 3293449) (lf 141296640262156)) (node (lf 846773498580074636) (lf 14564384981) (lf 3424597) (lf 17247862888))) (node (node (node (lf 1171471) (lf 747678908983590932) (lf 1171471) (lf 1171471)) (lf 12685107357) (lf 7986798663) (lf 7527091324072197799966)) (node (node (lf 101715094446217) (lf 84669643948058) (lf 101715094446217) (lf 101715094446217)) (lf 99135754527527676485861384) (lf 1153058410180837560) (lf 9298239987019668127816)) (node (node (lf 11611218085) (lf 9224471022924181962820) (lf 11611218085) (lf 11611218085)) (lf 7583965201) (lf 3391773) (lf 1157559254585868308)) (node (lf 3288670225) (lf 138003542139083) (lf 3309929) (lf 7305604282303086018568)))) (node (node (node (node (lf 1188989886728962057) (lf 693631315408535564) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 134702322458773) (lf 14832803997) (lf 3449251)) (node (node (lf 7600842271574514024582) (lf 11006148630) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1564849) (lf 13429788193594314408012) (lf 9298077839840896450600)) (node (node (lf 15944730714125) (lf 909817291930681380) (lf 15944730714125) (lf 15944730714125)) (lf 113813212455051) (lf 114852675792889672658288700) (lf 9372026973210245202010)) (node (lf 101716168335525) (lf 12544308438262711230484) (lf 3473717) (lf 141298250907684))) (node (node (node (lf 9597722763) (lf 9529638926) (lf 9597722763) (lf 9597722763)) (lf 3825655861) (lf 761937) (lf 9371864802941729341456)) (node (node (lf 1220629) (lf 1126007667169984534) (lf 1220629) (lf 1220629)) (lf 178126521434181) (lf 7986913395) (lf 9298239971626505338924)) (node (node (lf 17044242358287) (lf 111063828348996) (lf 17044242358287) (lf 17044242358287)) (lf 121509793849485) (lf 2105593) (lf 141296371859464)) (node (lf 12483674250) (lf 103367511432038939215052822) (lf 3424585) (lf 17248977012))) (node (node (node (lf 1207006484530167821) (lf 1107963581578412046) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 12819325083) (lf 9445732885817342951584) (lf 7526983236581629083676)) (node (node (lf 3691192343) (lf 10335617050) (lf 3691192343) (lf 3691192343)) (lf 118211393151111) (lf 140204444672215) (lf 9371909859828724056118)) (node (node (lf 270353) (lf 137452510462026) (lf 270353) (lf 270353)) (lf 122609439695047) (lf 3375377) (lf 1157506477624295438)) (node (lf 1450159) (lf 14564368585) (lf 3440993) (lf 141303619682412))) (node (node (node (lf 1216014782356914191) (lf 111060607123476) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 12684992669) (lf 66528037642313) (lf 9371864810638310735902)) (node (node (lf 972878685320454280) (lf 1107970178648211482) (lf 972878685320454280) (lf 972878685320454280)) (lf 114912455614601) (lf 69827377979451) (lf 9371900864724097204300)) (node (lf 1368103) (lf 14027448465) (lf 3359007) (lf 1318934)) (node (lf 11879702697) (lf 138003676356811) (lf 3260781) (lf 107761266884616))))))
set_option maxRecDepth 524288 in
private def p19265 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac415782a903ae04f43338a0f02d214ec2a086e30a7e1b9404586d508fe0f4c29a8247018a13cc364862102ea153c348859303f2006c0cd43358a761504371853f0dca022c36a847f0a7a1b9c36e84c7066a11a43ec43358a761b74229845b0a7614f437385410dc6022c36a83350db20d340298343008a14fc372847f05620abc3eb84990d6601a4035863b0cce2874122824704861a4432986c902ea06c40138002866b125c15c87c681172844009845b08b2022c18642dd88b60acc15880b30113021c04484ae81171b7c15b853b0a821b8c29e86e7145e1b6424b872f06de103c50880130a7e1b9429a82b1055e0b743eb84810d2206bc0c88a2900a619e419a83cd0ba2152c2ee86030886022c31d81fb0969022e29d845b05660ac4059808d01161b6a514c53b145e1b64508801308b60acc1588a288dbf14ec51786d91422004c22d845905660ac418382dd0dbe28a605a8a290c751b7e36f86798a761504371853d0dce28bc36c84970566010401f89ed0f2e1dac33c813f0f0d1b7e508801308b2116c183800305bb14ec2a086e30a7a1b9c51786d9092e2844009844b05660ac415782a90546003416e815713ca1e1c36f867901ca194a517ca110026116c22c82c5061d28b60778786879b14ec29f86e5079a1b7c16e8002828714f429d86e704e2104c2a086e306ee07ec0af853f0dca14d41598142943b14f429d86e704e2104c2a086e306ee07ec0af853f0dca14d415984c707a2050e279861b0c3a152c2a685770ac6177c09380a50886040c0a1807713da19e250bc1e50321284629d853f0dca1504371845b08b20ac41578a1109021a4450b830f08da06c250bc53b0a821b8c29f86e514221204348853d0dce14d450e8033005600c4329863b02ba0ddc50b86d9092e28a402980a90ace154430584b4945314ec2a086e30a7a1b9c24b845305660aa43ac80570cce287e4fd813a942f14ec2a086e30a7e1b9450884810d2200c431d80330ca600ac50f8a1d08b6114c50b8a28945704ec0278002943705d40eb4a178a76150437183770a7e1b941ea815d00a602a42b085630aca152c2a6854f0aee15c42d285e101e6052433380630005052629e853b0dce14d422582b30546104c1388443024e0a640a4810302a619e2508c53b0a7e1b942a086e30a7a1b9c22d845908a60acc15787d70932125c35986d9145a28ac50d834d00a601a4035863b0cce057c0fd841304e228542b0854b0aee049c09480bf1422285a516c53b0a7e1b9422c82af048e287c4e9865294571cf429d853f0dca1b741e8853d0dce131c29a84f30c3a15342b185410dc61f5c24b86d909321acc22d8453143a2854514c2c50699285602980690c76057c50a4a2788f6289616a8a23857e28864ca85b4943f091412386910066194a50ec1f903f61a44018863a943714ec2a086e30a7a1b9c1618a198db2125c3eb4a17820614ec29f86e50a821b8c29e86e70a6a116c22c845305660aa405f83b90272131433384f31426047c30e8499092e153435986d90ac60d34034863b03f628561bb80a8942709c420984f30a42186c317862c94230f54507c0fd0ca5283622d82b3056201a405a4a0b937a05ca2d8c9c50305161e2c285498bb616c20b6c79d0f8a05b42c385490581282601580028ef31de427687728db71b6c2148678940f104c0944a05857a280e23385ab140318942f349ff88b20acc15780fc93fb012400149fb809a000a4fcc0410005268e19789a28d0b120434245558c4a15524fbc513080e1e424fac047000527ce108817293e3150429d84a893df14ec25549ed8546112c0aa49eb8b3608623aac16304ee0a1c15a44bd8a820e1c25e47538ea61d5415a47a38a8212f218ec31d06d5174e16d80028b3301040364187830e08ca142c54d0c39084e1428212888f058c211806b0275099e223836a847f103c24e81c9066a16642f185d28427099c11f82990f46084a4f4c62f0b35279e0d7800f06191e8e2cd862f0b451d36227830e8e97080c13d81750e9a1d2c15a47a18f421e8c15a49e582ca274c22c82b493c704a410c85790c3e16724f0c17513bf09ec11149dd88da0d0a4edc4210a4d276606a80db07c6274a4ebc41b077127560b283e501fd274e0b280fe829f0584145814e8b17119c2c581808a6f09c429b49d18a5613a229bc53708260a6409485a30c5e15da4e3c9c70b8d273e1d88392939b18bc30149cb8c2e18a24e4c04303a201b22fdc6250bf5271e2a185fb094916ee2ed85ba938b26c42c445498a9216ca4e1c99d05a516462a485908ab7189c2ad49bf86a626fa4e0c5bb0bb6163a370c5410a7e120c24286e0937f12344d3c9a708cd172e30b85ca937b15242c349bb80b21d624dcc4670b17162c31385e88f231e444dbc0bb0f0526d629f853b13670abc151823309c926c63128580935f0ec406d49ad891a26ae2a38318930b26142e549a9804a02ca4d3c5ef0b9a0c6a4d2c32d13470c644d0c997057917362ed85cc8a8f173423385470bdd267e16b899d8b6e17224cdc32d13330c6416089978b8e265631285aa932714fc29d83c909c526461168182931f00fc4c6c0050005262e19682c09313119c16b89878bd216de31385b68a8b15142f5c5eb08cd261630b85ea9307189c2c549818a8214ec0f284aa92ff0ac415781870351) (ReplayFast.packedGroup 6 0x14f429d85410e52116c15982b1055202d40eb86430d8a016424d87588c0b0ac415782a905460ecc06b80db043e2794000816d05620aa4010806f03ae1ef42eec5410a7617720a4c47f02921f1417787ce8c0714fc22c845b060e14ec37d86590d5e006c0a445e18a8214fc29d87270cae1aac37c848500361cf22eec497093a1b020a0c1410a7614f438785410e120ac415481d70d7a12643de45d1809226322d1c2330115072600a873c82db14fc29d870d0a821c240e4814102da0cd415882af036206a425cc007000509ae09f876882db050429d853f0e1a14f438785410e12114c15982b1055e0aa435e84990fae11fc24086f50d4218140d880310c7e05b43358a1f042b010c03841f5930e119a0a0c53f0a761c342a087090282072635084810f7505062e8805302d214ec29f870d0a7a1c3c2a087090a6a050437a83d306e611fc0e486bd02ea1b2c264826b048613cc10a861a839307d424c826f039212e44e685968283174402981690a7614f438785410e12050400980310c7e057c0fd8377015215842a585970b461b2c0ba86bd093209bc0e445a38a7605040198655006218fc29f870d0a7a1c3c26485dc8283174429d853f0e1a14f438785410e12116415982af0282132426386cb0dfe05d435e84990e7e169406985a28b4b116c15982b100ea01cc01f80b28283174402981690a7e14ec386853d0e1e116c22c82b305620abc0a0863f016600fc2f0866b00e6104c13881750d96090c30180bf018a1692301c15b13c517862e8853b0a7a1c3c2a0870900ca17822d1c1010eea28b432a41418ba214ec29e870f0a821c2422982b3055202840a081750d7a01d4038849900821f7c10f81388283150429d870906ee07ec0af85d100a605a429f870d0a7a1c3c29a845905660abc365826b0486177432a8101017e08642cd859d0a9615342b085a30af2029414c8141140e19aa0a0c0770a7e14f429d82b30256033c4f684d70cfe05043cc45dd8a76174422982b30552177405f80c50cd604e40208602842b152c2cd82148c07181400145dd8a7e14ec38683d5048614f4387826b0a821c241bb81fb02be174402981690a6a112c15982a30432166c2a585610ade168c05280f1053201dc0a281570cfd17460b4853f0a761c3429e870f0a821c2422982b305620abc15487bb08fe120437a86a10ba218fc2ee815f0c0605d4365826b0ca604f4335863b0486004c019865507aa031407a821913d215ba329c53f0a761c34121853d0e1e09ac2a0870909021a8423f86f5017e08642cd854b0ade194c00980330caa199e1ea80f48ca70ac4157863b930206ba302c45b08b20ac4157802b13cd180e2ee853b0a821c2429e870f0bc31af424c846b0fbd177629d853f0e1a150438487bb08fe1bd424086a10ba218fc29e870f08a60acc15484c9098e1b2c37f81750d7a05b433580d30279174622d82b3056200c405a45a5820219522c3c467130a0c5a2a9c2bd0a9f161c0b7440f8aee18bc2b743b78a9e181a19ac2b10552010c0eb416d823a070424c805500ea1d620a4c73b0e720bb439e414385620abc4c681ae8117150429f853d0a7614d422c84530dce1b8c372808b0daa0dcc1e9847f066a05b40a1865302ba091c1db86b303ea126425c86050a9a15c42df814901ea103c17b41498292014c29d81430ca6022c36a845b05660ac40098017016a18ea0a4c53b0a821b8c04586d506e614fc372847f0a7a1b9c1db86b3093214d40fa84b90c0e153c2f085a50c0a15342b886030a96165c2bb816d0fbe1324364826f0286194c123815d066a0f4c15782a9039205a411580bf01a603c40a48666876f14ec2a086e30a7e1b9404586d508fe14f437383b71431103e15b80bf07710ede29d853f0dca050c329824702ba022c36a83d30a821b8c1b9840f076e014c03580690cce18ec0fd8a150ac2158c2b2854b0a9a153c2bb85710b4a17840a480f2876f103c29d853f0dca14f437383b709921b240a18653048e1504371808b0daa11fc1e9837308b6114c15882a9069a075c15b816902ea0bdc34885c503f2066c2a98594876f14ec29f86e50286194c123816d0a821b8c04586d508fe0f4c1b9853d0dce14d422d84530fbe13cc24b86210db2153c2e0840f05ee0edc15b834c881f14ec0a1865301161b540098017141a18ea0a1c3350a761504371853f0dca022c36a847f07a614f4373853505620aa420785d113fe02fc06880cf0d92199c135824309e6050c30d81d70a9605a44f545d1866a14ec29f86e50a7a1b9c26483cd0d91103e29d85410dc614fc372808b0daa11fc29e86e70d6612643eb43cd81a227fa1dbc0530a761504371853f0dca022c36a847f07a60dcc29a824709e618742a6814302ba158c33380650c7607ec054414380a614ec2a086e30a7e1b9404586d508fe0f4c29e86e70a6a284c0a184970c7601a436c416d898a0cd41cb853b0a821b8c29f86e501161b5423f83d30a7a1b9c22d84530fae126424b86b30db20edc1a6805300d201ac31d86670286091412186910d9205d40b643b78a761504371853d0dce14fc372808b0daa11fc3eb84970db2126435984c5066a0f4c22c82b3055e0edc1e6805300d201ac31d86670286091c50743cd8a761504371853f0dca022c36a847f0ee614f437387d709321acc22c84530566)) (q (ReplayFast.packedGroup 6 0x14f429d85410e52104c044853f0e4e116c22c845305660abc094834d056e0b0c38a84c707a20e8410fc0bf018e03f432b41298252050c0b680890e8e009604485410a76116c15982b100ae1904058802513f9050e0f9854b0c5a14f429d85410e5209c420980890a7e1c9c29a845b08a61be40a18715098e1484236834d02da0ae417587c909ae05d410f423f86920bac0b641438a7615040a180bf043e05e436680c513fe195a10fc5410a7614fc39381490f09050e094816903e6152c2cd85770a7a14ec2a0872904e2104c0ad80890a7e1c9c22d82b30562196410c86cd043e19040588005047e06840248142847f00ec0a480d10ee5087e2a0853b0142015410f86c0843313241218218843f05d41e6803c8253150429d81f30a96087c38a8577064208fc29d854105660abc22c80bf0202195c06286cd08b60ac404480b50c821be42f0812902ea015436043218a76150422d82b10566022405a86410a7a1ca4209815b08a6196402b8141069a0b0c37c83b10a76150422d82b10566022405a864108b20abc0808735002e195a10fc53b0a82116c15882b3011202d432085d50aee14f4394841302b614fc3938453098e0f4419086590742015c15b821e8643150429d845905660abc05f80c7064104a629d854108b60ac41598089016a190429e872904e2104c0ad8459055e04a439880bf002e0c860808656847f14ec2a0845b05620acc04480b50c8207cc2a585770a7a1ca4138841302b608fc161816d00ae26dc093423f8a76150422d82b10566022405a864108a61d1c02b821f869a05020f9c53d0a761504394827102b6022429f872708b6116415982b10ade0dd4366821f0cae0f5412380f301e2004c06380b50e2a190400a80170d561be4190816902ea1b0402a830f03e60adc161816d06e208fa190c2b1055e06c210fc53b0a820dd4366861b0a7e1c9c22c82b305620abc15482a301fa279432980d10f121c5410f805907a214dc12286ab004e000c23483208a6f0acc157845901fa194c044874705620a8c15489e50a7614fc2a087270a6a13cc29b864100aa075c3604537805a00bc0a443758a7614fc2a087270ade0dd432b853713fd022e38c84db011514de29e853b0a821ca429f8727099208343c483b309ad0dd6121815b07aa0314078436d8ef21dda137c5730c12164a0fbc15d0c75023622d82b30562023405941c7856600fc30140898112062600180410f21022629d85410a6e195c0c480890a7614fc2a0872708b6112c15982b1055e0a8c0598007004a008c0ab81490d02168c3c241898a8214ec0c480070562190400981f700561be41ba82af035205a429d85410a6e195c0ae80530a7a1ca40e886c104de07cc0e380a90b2e18bc2b0418983ee150415882af035e06244f741f78a76150432085370cae1aac0fb85e1002a116c22c830d0002150429d844b05660a8c2e9800d0e221ccc0ab807b0d0107de29d85410c821aac0fb85370cae005429f8727048e0f540ae805308960acc15782a3000a0024003803d02ae1a041b680a90ac615342b885a301e50db629d854108b61164225837106da05b4388836b067a0c1234ec15d01ea02a42b8861f0ac5168e07185a28d231c5406986cc8cff116c229805908d20d0a329c53d0a761504394853f0e4e131c264871501a21b3229bc2b1055e0aa415189e500a6150429d853d0e5214fc393845905660abc07e80bf0086000c01380290ca6008400286ab02921a0432082450e5a1e143b481f7028a04fc29b8795025619b233cc9d30cad0c8622d8453063e01141a1431f8a8214ec22d845305660ac415483450642012c027831f0e3e02c409d89ed0e221904336868100f604143b1466b848e13bc07a86230bc615d200cc4830031196613881288c7f0eec1c841498a8214ec31f847f029118fe2a0853b0c7e1be20e4c4810391195622982b3055228ac06b465388b2112c15982af0546274c00281568bbb014400140598f7a0ecc29e853f09ae087c02c85dd02d918ee07a840f0251185631386148c0701044f645dd85d6125e19a800285d7150429e853b0bba18ec39442dd808a000a0a4c4850d5501660b6853b08b6116415882af08d2016416e82eb061e033c0a4800f035e178424b87d70f8e1cfc3d4819705e61a720a4c46905ba016406782eb02da0ac4157814908d606c20a4c45b08b20c3c29d85e10c06125c0a487d70c7f120434e40cf8a7e14f406780cd09ad006600c873c85d714f429d845b08b20acc15882af05d6003405989d30c86196c302c53d0a7614fc39585410e52116c22c830f0dfa11fc208c0170e790bae29e853b0a7e1cac2a0872908b6116418381490df90b760b6853f0a76116422582af0546001c00482330116139416e87c107960a1216ec7bd0a8214fc29d82dd092e1c9a16ec009000e150429f853b08b2112c15782a304661ef404584e5092e1f041e584db0e310a1629f853d0a761cac26d871a80b311a4262816d0a8214fc29e853b0c0a1ca4395866f06de056c20880590012001416e86b1048a120429e853b08960a8c15981570d0614fc395853508b6116418287690f8a1f3c3c286fd028e0bac22184f3050a177a31dc49b0d890b7602c846b000e0ac415781a880b318141578059043e276202cc00102da0b74037805885bb14ec2a082dc80b3) (ReplayFast.packedGroup 6 0x116c22c82b1055e02cc32180ff0822196a015c7d106d60d4c389402993e20b6c09389f105b6009429d853d0246190c1bb81fb02be14fc39585350566116422582a3002600ac01481570d62196c3418481048a0f5425b86070c1218842b984f101e61364035412788b6116418641258a76150425741238566116c15889a881fb055c0a3868280d70394032c3cb0e35016e32181c90d61016629e853b038e010401f868304d61e52016c0590a7a14ec234846b00b6048c26a86cf005a1b1419a80650cde125c29e853b0a7e1cac012845b08b227fc32d80c50ee611fc24086fd0d6200ac18740658a7a14ec15984530552019403581390c86000c0938089880a0c9a016c53b0a7a048c26a86cf08d6016c23480590a7e1cac159845b08b2114c15882af055203f401681390082000c0048007060a06a404440fd8a7a14ec29f872b08b6116415882af03620c3c044c6b1029203f2016c05b08d60704234845b08a602241a1804500da14f429d866f0246135436780590a7e1cac01281250dfa11fc3ce877302d60314358802d0cb50496235853d0a7614fc39580250062048c35884d509021b3c07ec16b0f3902260e0853d0a7614fc39580250e1e169403a849b0fae11fc24086fd00621ac202dc46900b214f429d82b308a60aa404480fd027a1b14387811f00b619ba091c53d05520164157846b0a7e088426b408b93f204e202cc45b08a60164091846901160b741a141238a7a14ec159845b056211ac091800d001202cc0928642824714f429d853f0e56009422d845908d20c1437e847f0f75033e37384e7019d02960af807b085202942af85650c6a18242bf857b02960a5c09141278a7a14ec29f872b004a0acc22d844b05620abc1518125024e001c00281a906d6055c35887130d06120403d87688283178c30584b6825301ec3414127804a14f429d845b08b20ac415781b1061a006635880190df9049629e853b0a7e1cac01282b308b20ac4157800f001206a407f86b10392196a08fc12502d90476012853d0a76126402a866e81fb116c229834c819f14f429d82850e36039c3c5408b88b6114c190408985620aa423581d6808f1d5c3ca811f0ee500e617e8038806f009429f853b0de6120434b40258a8214ec22d845305660ac41548089004a19b409e813b01fa04740678059011600240018047063e02c417e803681170aa40448453056614ec2a080250cda04f408e80590276116c0458003009e0d22045c53b0a7e150439382a90112114c15980250cda04f405f8127023a033c32b815d01fa004c29a83d50cd6136422c844b055e0a8c003823b0796022a07ec11d0112114c07e845b0641047609387be81fb14ec2a0845b05620acc04480b50c82049c22982a9004a19b409e8459055e01643a080fd0d56005433c40fd81120acc29d854108b60ac405a8641023a03f2093c2a90112114c159853b0a820094336813d0a7a1ca429f8727098e1324348411d81120aa4158817703ad03f60b680890a8214ec36082eb13750096044853d0a761504394853f0e4e116c15982b1055e0aa41518129004a02d44f286410cae03f40b680570e6203bc00a87450d5601643ad84c90d9a0474092c2eb0eb1047615882a9143503f622d8089023a114c1a44025823a14ec2a0808908b6114c009821f0e2a03f40128141075e0d12012c15b0a7a14ec2a08729082609c4009821f0e2a07cc01281270112116c15982b100ae19042e880b081fb14f429d85410e52104c1388013043e1c540f980fd0cae14fc39383d5048e049405f80c50d9a0abc1548224804b14ec2a08013043e1c5407e86570a7a1ca4209827103e614fc39383d5048e049406286cd017e0abc1548025098a0892012c57d0aa218cc2bb854b0c3614ec2a08013043e1c5407e86570a7a1ca4209827103e614fc39383d5048e049406286cd023a022429a845b08a60ac415782a9054613cc277851f0a4211c4261848b08ce0d242f3816d0a860bac2d581d702ea1aac0a48485057e00943ad83af0ea50096044811d08a6116c1a4802502d908663c983310e9104960ad82b881fb07cc08e853d0a76150439482710826056c044853f0e4e14d422d845908a60acc15882af055203f432980d1017e1b3409285790afa15342a8859d0c660864290816903ae08fa0f9c11d0112150429d845b08b2114c22582b3055e0a8c08181530d02041438f81f30cae03f4329867f07621d6c3e487d3068a0cbc0b6421f823a14f429d85410e5209c4209853f0e4e14d422c845308960acc15782a3098e0f441b8810302a61a04082871f081613e428f86310a9a175c10f839e86e314ec29f85410e4e0f4429e8729098e0474138841302b6022429a845b08b2114c15982af06e2195c07e80bf024a15e42be854d0aa2175c31983a10a420adc1a2816d00b20ccc3ad437187a2056c12380c7057303d42078124828701ec3b5411d8a7615040a1811d080a1c7a08ec3e90286013c08e844b05660a8c194811702ae024c00141438a761504044845b08b2114c15982af02860ae432b80fd0ca61e6402c832188d20d3215cc1290a761504151844b0566054c06e868083e714ec2a082a3089604a415981530d0203941c68718828702ec094c0890e8e1e1c29d854101120aa4158812903ae1b040e2877a8253050c0f9854b0baa))) (q (q (ReplayFast.packedGroup 6 0xac41518243041e000c0ab878500b21a0c0a280b1053207ec3214019805a1f643ce853d0a760abc1548148802f14f429d86fd0566116c22c82b1055e004c0598643002e03fc32d401580a614ec29e845b05620acc02380b30c86057c00c80bf00560b3422c844b055e0a8c07f81570cb61a0c00b80150dfa1ac402b82d90e26049403d876101c6061c37340578a7a14ec29f872b07aa091c016871b01ca109c3c480f10ada18d42ec83bf09da1e12029c0470a7a14ec29f872b0566116415780ff0cb60f5412380250a7614f422d82b10566011c059864306ee07ec00c80bf005214fc39580ed0d3a014c23f84810c0a1bf408e86b080a71cf4023c019017e05a429e853b0a7e1cac0128013008e048c0298031005e1ac432d8481048a01840ae83d504de03d2029c04700560bf403381230026006405f80290a7a14ec29f872b004a190c03184810d6200cc32d824707aa1a74029853d0a76116c229810d069a19bc02b870e80c714ec29e864302be011c01582fd00ce048c0098019017e05a429f872b004a14d425b86070c1a18242d485730b2a018435880330cb6091c3334061848a066a023c01300560b3429e853b0a7e1cac01285350dfa0dcc23f83d305ea170c2f1860b008e190c0fd84b6808f0acc22d82b10162009429e853b0a7e1cac37e847f0052000c02c8784803300ac016853d0a7614fc39580250566116c15880190c8602cc02386fd08fe1f642368062808f00b429e853b0a7e1cac01282fd0062018c35884810fb10066015802d0a7a14ec29f872b004a0acc22c845305520064030813d0cde011c17e83b900c61c5c3ec87770eb6032c24080550d9e1ac40ba86c4808f14f429d82a908a60acc00c8061027a19bc01280290a7e1cac37e847f13f6011a030c013004a0ddc0fd815f00560b3429e853b0a7e1cac02980a90ad215942d486090bca17142b980610dfa11fc1e982f480c3004c015802d0a7a14ec29f872b004a14d4159845908a6112c15182fd07721c5c1e8806100c61db43ec87c909020e6435884430066196c12380fd01e5018e29e853b0a7e1cac016806100d61f1427689930f9501864c9836c803300a40c4853b0a7a0acc15784590202196c0b4802d004a114c154813d00c619bc06380c50e2e1b3c1dc806100aa015c362870f02ea0b0c00c4061856e14f429d853f0e56009415782a30e62022c00a86fd0d620b0c3a5811e8057116c0158459061a018429d853d08b60ac4159802b0166190c29f872b004a1bf423f87690e7a028c3ab40638e8a1cd4051875e80c300a429e853b0566112c151806100c61a0a030c02905ba01d405f853d0a7601843378053004a116c15882b3005602cc321837703f6112c1b58713136e029203ac53d0a760184337805308b60ac4159802b0166190c29f872b004a116415781010cb601d415b808b061a1bf2045c3d506ee07ec0af847f002e02a417b85690b52171203ac53b0a7a0acc15784590202196c016845b08a60c1c1dc86fd0e2e005c063873480c300a429e853b00ea1a0c030800280eb00a4159844b0546018e4fc815480c314ec29e845b05620acc01580b30c860094225804500c2018c1b586c50e1e1c4c24d8142805700a429e853b0a7e1cac01282b308b6116422982a9002600ac23f84810dfa1ac40918305006600c432d864302ba091c1ea8377014e02a434e85670ad2159405f85e30b5218242d385e50ae603cc090808b017e00b429e853b055e0aa433780c7018a1c5c36782c3045605d403a41218a7a14ec22582a30566055c34180bf0a6a114c1548743027a05140a3866f0532048422140a78a7614f4012853f0e5600ac23f86fd09021ac401886430066196c22d8459060a048c00980290566114c1548053014e047405f813d0cde015406286c502ea1b3a08ec053004a0ddc29e853b0a7e1cac32d83d5048e0574016853501ea15d42f1860b096a0434337811d00ae1b14387817505861b3c06c871709961dda086c2b308a60aa450f40a780a6009429d853d0a7e1cac015847f0dfa120435880310c860ddc019865b07aa091c0ae845b08b20c14091801300520acc229844b0552049c07a85710c3e158c05387710296000c06b865502760dac08681290e25052e029853d0a760acc22982a905861c3c02b8a1f0cdd049e016853d0a760acc22982af055202fc09e822b0cde03143674067802600b429e853b0a7e1cac01282b308b6116422982b1088210fc1bb836f0c861c3c0588031005e01a403380530d62196c362866f048a09b40fb80c7024d05263b9822b04221b3a091c0250a7a14ec0fc81fb0d6200c4321406b805a14f429d845908a60adc1ce812280cb1d94014853d0a76000c24b86c50ed607140218742805714f429d844b05460acc0ab86830052116c3b487cf0f0a04fc3ca8003009e00aa014c02d0a7a14ec29f872b004a14d4159845908960a8c01486fd06e611fc1e9806b002600240ab86830fb21da43e78785028e052432d8021004e190c35881fb048a12dc30386090c420194278414982b214f429d853f0e560f4c012847f06e600b429a845908a6112c12380e50e360f2c26c84f10c3a1884311861f0c12178c2ef85c10aea110c17b80f507360adc093c0bf02470ee438b406589b20ef4032406b804a14f429d853f0e5600a437e847f0566) (ReplayFast.packedGroup 6 0x150429f853d01ea01d427e86ef0de2120434a40f58a7a03d429a84810d4a13fc34945358a7e14f439084ff0dd9029e26080a68a6727e4205413f88e211d44c087ac814f130c0534083827e020a293c5410a760d842544123897e048a292c00905c9148e3f284bf13261f9a290ca03057d147e0268263037d069e00781a68a0b270c18b45018342147a00ac5010a0a005228fc0070319143e176813c8a0f2884169413d827a0b4a281c5030e7a065439b4503832606643d344f7826e04ec13e80d887c70f8c1ee839089eb107c279c277027513c620a840a89df0f7c1eb82e089cf08ec2f544dd848a173a26ac3bb09930e5c1c844c7877612de1cb838e896b101c1ca44a386fa1e8a1eac32d07a9126613d81fd0569125e27684ce890b0e0c3d1446786620cb4414411f823e163222cc84f05de1fba223c353062d110e17787f888830df4171443f85e6056a030c38500c110a61ce898a830b08b40c242bb865a0aea213c8cf01762282209c35b06e1104628d851304f207e21d5c31b07d20e4a11ec3ab072508e611e829d0471103e196840d8bd6087c2e5854907ab0c641f4839307a70e5c16042bb866a087c1a7854905750f462038392879b0eb41c943bf87620e441c982cb07820be41d042b38a92173415e82b3062d0e661cc815c86eb0eec1ba43a187e60fec22f439f88ee11c449a439b845a05721ccc22d107d0e261d4839286ef0ebc1c8437587d20e521b9c2450b650dc617c82e286db064c0b7418588f206121a2c1f505a90cd619685868643280c0ad431f932e0c5a18ec2f105a90c361968317069e0b8c174815a86170bcc3fb430986a6267c18b4307849608da182c38501650bde0cf823685eb0cc402ec0a300b90bae1be82090f45061e0c384a2858706640b742bb85c60ba415e42b9850207e2159c2e9069e0b8a14cc1d9096612b214bc32d050b268418b427189da022c30a84dc84df0104095811884db0cc418b426b86a60b5a123c12b01b5057623a815c8243013c09040318a7200c205ec5a9017909162d085588487176c2ab423f8c02184211dc6170bf908ae31385f4844b189430742218c4a17ca10fc5ef08cd08662f28442817b15ac05e4053885a014a02bc53d00ad01860b380608067059c019420f8a7a276a0fdc25113c102d60b380b48167059c059413982c604e2058c167016104de0b181368277058c09d415782c2055a0a9c16102a503ee0b280fa83f314f429341f78a7e13da0f9c53f09e905460b0815082ab05840aa41f18a7614ca0e4c53d0a49071e29e8522833709fc223418980a20ca20c3c4b3069e12b20afc369001a0b9a0aec1950305056e19682bc82b30b4c0a5c5b70b0505262f38466805b012401641478a8e0c6c1f48395077626220a2c99d0635050e0f1800b0321050651182d2827b288415e409f8092027a054c981136a1e4422d853b0a8212a422584ab03d60dac20280a882530bb415d41278b421572092c2630a29048e27684dc82431014194411f8c02186208ec6010c550436004800282030cb44d640ff82e603f62338a010b01009629f853b004a1c8c24086a681eb150429e80250e3a13fc37540f384c61e42078ca030581039624783ef0635038e28780cb8a8a18a2064c0c901961e92067c405072903362f684668193150429f80c90dc21b4424086d281971f0411687828193150429f868d0d1e11fc34540c59372060a054c45908960f2c1ca40a78fc611a43e540a58be2119a045c5e908cd01ee2a0853f0a7a127424d87250d52121437b40758a0e140c00a40678622019c1f7806480d70bb415e406784321e5a032c75d06621f82031c7050e02126435a4061840a02c202dc0f701b1016618484570615015e141852480a70de418e40478702105c22f4033871202c2018c1f1096900be0b1813c80570f64219837b08bd006e1d98392802b14f429d853f0e56009422d8459005600bc018802f0056000c00a853d0a760acc22d845905620abc002800b0e7a0c340d780ff0dfa1ac400d865a806311fc24086fd0d622824186402f80920052016c1e3037d00ae00a8017801a27f200ac017002a0192014c54f057d00660218002802f005c00a802b005a14f429d853f0e56009422c845305620abc15480290456006436784810d6206c417e80330ee20ee432d80c90e2d00a600b8015005614f429d853f0e560094159844b05620abc151802909021ac40d880310066190c32d81570d0601e403d86c70e2625fc16c80ce805302fc00b853d0a760acc22c82af0052196c01780fe805314f429d853f0e560f54014402f802e00ac29e853b0566112c151802f0c86055c3c28683027e01ec3ca8713009a174a014c02b008e004c17e80670051011e00a853d0a7614fc39580250566116c15882af016606c402d40298a7a14ec29f872b048e1cb401285350e7a03d409181410ae9005e00a802b059a14f429d853f0e56009437e837308fe0f4c00b82f50b8218242b9872d003202fc014865b048e03d2014c53b0a7a00a43678015004a14fc39586fd08fe005c00c872d06e60f4c01582cd05ea16fc30f85df0a6a0acc22582a301a203340ab87850e2e19bc3418147081a110a014c017004a14f429d853f0e561bf423f80150e5a00b43ec879d06e60f4c01582cd05ea170c2f185a7005214d4159845b0896)) (q (ReplayFast.packedGroup 6 0x10e621c828f03e113fe2548201896208043d1445b8856116a27ec0090ff913ee0ec81ba863f0cbc18f82c0805f108c01744f9823a17fa272c39507260f5c1e544e18146007226dc94d05de250209fc21d027d114600782e6869701441924347869611441a343db89ca13a41ed81f687cf0bbc15e41e3885a10cc1ca402d8092078c00583e7005912660df827503751206028804d072213c41ca447d83b60824103845f831a00040dd445b87b2011a229c1e50a3d112e12e81bc87cf06340dd82870496080a1dfc1bf040606ea1d0c43702ad0c5e14581568407080c13a809485d70e7415f40978016025a16fc16702c2025e0f18096856b11dc16a42b188e60bb424382d30b7617da157c3d7055310cc05342a38a56138a114c4ab09620bac0c6422788060c9a089c28b0862044c0a94215930616dc16a84db0305082e13f813883e70f6c0f941a9886a0a3c27081f0834f0a040e4416d841602d203ac197091201d40c1413f82620352099c3e703ed031e3248689018e198a092c4030725041602181bb051206f207ac41708360e4a079c44f02660eb406d80d704a6274a00ac0150931032600a83be816300541d04047802a011a015c015005502a600a8754814f005422f4095802a0ad2047c229054a089a046c32b01030d3c192407b89a2282c3094067869e0b4a032c407022d018e13181bc806f065c0c040258986087a00ac5270f7200dc012853b0a7a14543ee80250fc212342a0853b095626043d7801505620abc15482a30f4202a40ec84a9069e149c23a819505b6162c2c785230b9a11a40318316807311d42f54037802a00942a0853b0956260405481d90a4e116c22982b1055e0aa4151807b068611a407987af0fc2148c3ee87a108ea0654246858a802b0054021852708b6114c01b4025802a010c293845b08a6009401bc9dd03a201ec0de4025891e150429d80a909520d3c29f8067006e019416f81a700f6138c01287d70f8a03d43ed84c3066900de00a8043015214ec2a084a90a7e00dc27182df000500de033807b13020ac415781a9056e123c2a0853b095607ac05481d909520d3c05380250f4e1da43ce80f5014a162c0938503010200240508038804b13e44c080a9002a14ec2a084a9004a032401b407b802a010c05485410a7612ac25481b3042a043404640678a8214ec05484a90a4e116c22983430592019416f839080cb006400a40638a721f8201bc52708a6112c29940158a76005429e89f6802b149c22d84530692150429f844b006e102c032806708d600543cb87e10fbe1f5c24783ef09821c0c380847d1355005603284530896149c01b840b08b60d24246807b0f86018c033846b08da149c22d8453069201940b6844b006e102c29d854109520d3c29f853d0abe005427e87070e1611f42c3407b80ce11ac23684530896149c01b840b08b60d242a0853b095605dc0d987c3004a157a033c06508a6112c293803708160aa409d845b0692150429d84ab05620abc15181d700ce018c03d87a10f361d740e281eb0cca0554082867280f70aa415881d702da14f41f784fd0f1a1aec0e2874880c7150429e806280cf0aa415881d700ca114c2258527006e102c09d845b0692150429d84ab0eb21e5c3f083ef0d6a19a402a81eb016218f2032c0370a761504254834f00ca019c04a848f063611b4234808f06621e7c3eb87df098201ea047c7570eb613042404037811e0494032809508d200dc3ef83310eb500de24784c1006e1e7c3eb807b8a8214ec25581d913021ea40ca84750b1500de15482b103ae14fc29e82af0a3a0cc43ab80370d8604fc27f403785620abc0548981009a00dc0d4807a8903172c2f5847513021d3a092c52708b6114c1a4816d05520ac404781d70a8214ec254834f0a7a04943ee848f0fae1e743ab81c5062e1aec2e584fb0a6a17aa092c2a90562023c0eb852708b6114c1a485410a7e0abc1518481024a1f843d0875d038a260435b86b903521a12240c2b1055e120409fc98103510496247852708b6114c1a4816d09f614ec2a084a9069e14fc4c08587136604fa047c52708b6114c1a485410a7612a41a7846d08d602540b6808f024a1f7c3ec87e5091a120427d89810ac61eaa092c55d011e149c22d8453069211b404a848102da11ac29d854109520d3c0548981024a15943f087af091a158a2b2c53b0a8212a41a7848f0a3a1ea42b1c4750b0d157623680950a761504254834f0fae1f7424684c10b0e14d629a80a8811f2604047409585620abc15482a30aba0cc43a9832d0ab9023e2a0853b095612a42b18095011e000a2b1c2b1055e06bc293845b0a8214ec254844b06d61586026810c8abf14f43eb87d90f8a1e5428e832d07de1c122aec7c7065e1d622acc549057d12062a0853f0a7a1c1c34f84810e15155e020812b00e5069e15882af0012069a2a8c47305a5153e02883268113013c04445278a4e02a22a6c0510379152e02881be8a8f011419e83248a8b0d34193450586a61412167c3bb059d150e1d883908077001c0d0803a8a731f5419687cc8a6f00144fa4535932603d2092c53d0a7613ec092852285b706540c04235842205c207ac7db08f226043d340c9855e0a8c11a82db019101d62c885f8804b03d401240378ba627c2012c03700ea009227fc5410a7a1a1c24086be81eb) (q (ReplayFast.packedGroup 6 0xee025803a80fb02dc3bf40558482015424487b680ab0904026805502ce058c037875080ab090402682b10f620ab40b3816102c60a840b2832f01d2037c11b807d0c8a191c31b80550c9a06cc11980790c9d01f63bf80dd02ce058419780e9012e013418882b10efe11340b1845d0c72197c02a8673036619d4119807d06d603841e4867c8467059c0b080970ecd037e3d8832f01bd03a615682a10466037e3bf816102ca037c33b80dd0ca1037e3bf816102ca03a406f864689970e5c4cc449b83ca06ea244c16102c61014027811684db1234136407d80f201f433d445582c605941d880d6884b090c00e427188e209c21dbc4bf13590dbe0078002856305840b1811484d3117422a8342827b0bbc23d813c84831dfc05d878e8273107c09c4217865e26620c1c3bb071d043e0878002818710940fc407589da0bcc03a4031832a11d4176850f0562126c169814106de16d42de89b1044216440b884890306060413482410996030c10b859f076e00c224dc50f09360ac2076c2430a92007c15f80ed072e03620f4c0d501b2107c09d41df83d2077a154c57f0551083e026820f0229076e0ce81da88bf109409d41db8396076c22f43d7854607dc4e842a987ae0aa2305c47305a913460c9836d09a206022f6c12b00d9143e239850e80c701440314033855600ca2d5c0430b55125e021849689cb013c2f643e587ca13922c6c12b0229088e1298222888301142c64421884212aa104c209088118260d4822885bf0d84173402d80160b7c0164607809206f22f4c2ed0bce16ec2a485e88a1b122c28646058b220a2a073c0e7003d180e19982bc861b12342d985cf0619180626189668bcb2174260885889d724cc2618930860b12344cd428b832a1792039c07307fe0fdc1824073865201cc193424f89d614a427141f7849e07da0a9c28b02a505161a9814504d5128e10384a28bff11cc13f45fd904211b441445f9922a11b44a145ef928211b448944a5832a12940d54409838a27ca13fc5ef0291083e13f81bc80c711ac204806304c60c9c0e7820e83df07bc11440cb819614322fac2070f4517ce199806a8be306bc0be45ef932a01aa03dc39d042201ea24ec39d0422130424e45ed88120ca2283c2ef0a0d0206195808105a517a6169808d00d5179e0ca85850b1e17960b784d1035506360c8824b031906960d2821b02f9141e28383e68bc706340c8824b036117864898197120d177e0ca82348923066424845db85de0b4a2a9c2f30332154a1dac3b50bb30c0c165431d88e60c721eec3dd01f5175e23d84731211083e1078518840314ac10085388ae715cc25845d585da26c44ca822102de01ac24d84868ba710b427845c58b8a11e423a885e8b8b212c238884c86bf04ac06b4305808a0ce40538355064909ee13d822280e70d7c19c406d80da0c1403945c3844609f406b45c184a60f744e9433f9406129a13dc27d04f60cfc153827d04f602cc03643b987ae0ee22dfc27b04e615322d7c3850685143628e850c83bf077c04a45ab8262074c036433f80e60e14036433986720cfa183c307031904e613b81388b530f0425e83908643123417783208b4f0fbc4d542a9865214f415445a58a56144a2d1c15704ae0a44258449d891612722d0c29102ad167620d8417071d16562ca88588b3720fc05d88408897010c225459783ca12622cac2111071164e0f2818c8b1b0d84194845b0649160617782be8aff105420d83268247065408fc479045a060c08f81228afb0f041c8457b85da0e7a2bcc04506ae0ce4192457785de289a268c1c109f5089e2018227055e0ca224ac415014d124e1e48390892305c4265848887ab15242e682c1891a0f520b9c1c10aad01ee24e807b058216cc2d789bd047e124c0b9407b892a124403d449d819a0294078823f137a134424e8172881f12342074575891a0cb4078457383b206aa2b8c47305da14822b7c21f0b7618fc16b456d83b206fa2b5c83d091620ea225c1d308950cfe19f80a68a6b274c4ea84e587ba0b8224bc1cd03be06ea1a2c47306890cd600684e485b7123419a4033834200ca03ac47500e906b625f8496835711d416d412388e2048a0a1c1ad055606aa016c02d02850b7e02482de812f012404b443d83ca12c21cfc47b05a90e2e23c839e852b0a5421e4257852a14d2099c257026505b61c5816c80c701340314523851a148a02bc42500ad085610a8488894f0bcc15f418f831e06440cf819d094d15a602283268acf14ac28d455d809215722b2c3c90729158e1b28328875f0ebc1c9409d891602720fec1fd03ad082e20c820a868b0bb41a2455f883204ea05ac205016915760f581be88b70b9c22d82e28a830b941bd82e68927124c268453f94460b4229ec32706f20ca21a4c4170691149617e8524887b10f40f842af86f203d41ca82af07250c4e23082bd06260b4a29dc1c502dd14e629584a889cf079425644a5938a05ba04ec51d0982139c252409b8136000404e4535887a055a25ec3df07ae0b92220c4bd08821e8a01dc365064900ce0038033049a063a01ac04303a206f2019c035006600ea0aac295087a0552299c3810e9a0d32293c1bd037e073c0e584a783c20252210c37d094e06ec0e587a2834f10840d34523885e14440f841c985260a342a541a7834e0724281c2790379) (ReplayFast.packedGroup 6 0x8f2154c36105c601cc12784690a66193a120c0a7069a10ac191407386c20b8c16f83d900e6058c16284ff064614b4154407386c20b8c16f83d900e604944eb864e80e70d8432785a700e507760cb8475090d04ee45280bb11a101ce0f38072826b094c29a4073826a01cc1b084e505be04ec2e0844309ed04d61b0800905be04ec092407386c201cc15281dd01b2036c1f28277050604d41ff89d300120b8c12083810cce145a1ffc36107ca0c94191800107fe0b8c05382ff13a507761b081e703b901ce03981e78002089a039c07306c2077616f864f02770b8c1e283de80e70d8427280d901b60f94039813b0abe108c191419d833a067c04a401583ba079c00a85090c0d092e007824a896f152425b4439801218ba0c2c3f907e212241c8414b83b20612070c4df02960c7200fc0e1003d0b9e40d80bb103906a60d4843905cd013e02782268d070ddc1d7868187760fa40a2458f8b0a163c268467f8b660b021b2c3410595074e1c2866280d3074c02181bc80c301a403040b580a2058401d83650aba07ac08981bb016a026a33ec04303a2126a2c6c0410b19138617984e08cf711f43d1467987620ecc237420780a206ec24c82070bea15e40eb420188d2080422b83d685cb0bec1e082e48cef0cf401d45e386c6029a0c8c191031a178c14f823681870a0c0614605937a18120c7c22f031d19d615582a503ae18f614081bc892b125406d45d587e2029a2d8c0df097b065c17980ec842b0bc40cb84770456085220ac1930b61092e20a84bd049504a6176812909aa182a26fc19902e109c625f82708237101c08d445186c218f2220c48d134907fe0e781fe82b311cc0ac44178882114218fc4730ba9092e007831e82cf092c0b34293882e0a4a1efc3df09bd00de23a803686db07141b64673817622d2337c0bb114919b605d883e8cd70df425846498c92218a334c14b02dd199e29680a68ccb02c41ca4663882e10ac053465b81722262170c3c905c11966320865787fa029a32ac42b0796113c205465385de0e7a117c231045e025224ac4950721194643980b7114513ce20c84f28c9f100c191408185da11cc040451f817222521d0c26101290a4623c899084c704ac2cc411b809a098c28f80030236024414842f5838a0bd2148c2910741193645980bb11bd192610888b68c8f267c18a4645866e029a175c2ed05d5009623b802482c70d540b1464385da0ad215fc12b01a90ad615f8a21056919061ca83930c7f0f141d480a6841701bc10580708c7b0b7c00082e109be0c9231dc463144915ee1768a230af518e611680c4896f0bb430c857a86b30d64192431385de0c4c168831b07760fa425b82be8c6f10142e94317886e0c5a1b3c48d02890d6e1b3835a8c6b106c05340df8982037a319c3ef02010a3e215840a83db07b4114828f032118c60cf822f0315185e246861684cf115c133462f87920592216c2e70a8210b420a84bd014d01ce0228072852710b41bc80a683ff072c04a828d052606fa0fdc1ff05560a7c0fd45a7808a089a169c35305a5032e24584c1019514e61c9839107e20f0c053402f880a0cf419b833b009e0ec41d180a7005e033e21b80ce805f046c08b8277005d0f9e19983e68977123c2d344858a5614e427f84bb090905661788159058518b61a784e68c570cbc14244438846035a185c30b05da110a185c30b11e118a619980f08c4f014411345c38b8603622d8c5b102e10cfe23a833e8c4b0e541c883e9072e0c12311c117062e0462310c4ad0b3e12a216ac2d5043d187e1a981468c3b11d44be461b88ea103a16ac5bb0a920b5430cc3bb09920afa265c39107d2132a2ffc48d065a17fa30bc32d0a0902362dd854905a6023415e4081811617fc2db80808543101415083948c2b02b4037407d88e60d4c03e461387ea0f32308c3e9072e0472249c3b1092505960b283948c1f0ec41e8437b85da0dec03544f789ee035a304c1e50c12285a306c21f05e216ec30542a1880a013c15045e185da17cc1bdca210c15014e216805305960dec1b5839107e200aa2e9c39505430a841c9450386620272144c52b09550a0613282890375071e0e382810a05167e14981f082cf0a1c0b3456388ca118c184452787660e4226fc41b0702029a05ac385016907ce26f81f28a1b0f1c1ca450984e60a2404a44db809a0dba24ac5c101ad12261d180a688bb02e4438445b8bc2064c0cc892a88ab06543fd44518ffe0bb4400444d89b6110617882f3127910d6219843509610efe1be80a686b70d6c053433992860cbc4ac431f88a2150421680a6841f096c10741f988d207e2167c3910ba60e52158c2a504a207a2157c473137d0ab61bd83870a710aa61fb80a683bf0b3c1c8405580aa077a150c055055101ce02a8072844f0154113426980aa0ce2127c0550881090602a845a831f01540c7423380aa149a101c055055d07ee02a83be82cf0154101401580aa0052064c055019102c602a80b0808f0154023402b80aa00aa053c055014d025602a809482cb0154173842d0a820e442d48494823b122c28e84c1019a08fc08e84cd049e14220b1c2f9066e0c9400082e282c3012c2b140b580d202d2074c465063d01f6246858680ab01f402a84550edd037e245821e81bb1304286405580aa1224120405584d2015204bc1fb0079))))) (q (q (q (ReplayFast.packedGroup 6 0xd961dd85c7072226541e9436187760d9a018c19506a611ec17680310cd20b4a18fc62708850c26196830907761892187c1ef00120c3c11442e380120b8a187c23d05c716a40b283c505c5080623483d704ce0802185c48d01490aee29d804310590a0e24682ba82ab040c1f4810b0212041c28d851902aa0a0c32e43078176227a180c19709c10bee177808c856b16ec2c742af832a14ea156c0a305e20072151c0bb0fe50a1e23d85e884f311e430e4229817202ec43141ef817622ba0d8c2c907520bea0c8c04903d606ea0a0c043097104de30280a482530cbc094407d832207bc0a0813711ba0aa4016846900f906660f280070c1208a425c852f090101f6277807c832304dc0c880070331064609b81ef03ca06440008499037e099414e829f050e06c40c541ef826e07bc104c52b03ca10f4144837d0cf501f646d884111be2384239848d00fa0cc4045881d0b6e010c16984b905e21fd20f7c14108d2057446e813703de2384016848d1082236c47284770c3d07be0a0813703de04dc007819983ca285c0f68306803f090c2dd82f10332007c18e41f9816209aa0f7c00f0a81057627488e4828323640ae8137028223740f781f908c6237c17688e10c2e00b442041ef859e236a0aec14111b204dc10488dd04f214ac0f7815d11c107be00581ee84f30aa446d420991ba04dc15488db03f323842ff88de82bb0cb431288410776158a0a0c8e503f204dc46e84df02ba23bc47584c308e2087c2dd820911d2050444c4209835204da0aec1f90412057446e84df0a6a0e5c13c82a3098615d42b888f2841304dc0fc81a9801e164c50b81e5041206a4255427991f6123c13c42a3913a23d41de864284f3057444d88f111f60ef415a84c3004a0c2c20685bb103e09ac187423d87e60f320fcc13711ba00b40fc88d911c2237c42084cb11b507e6237823d001e16a40b283c5001e0794171819082bb11dc23888f0828311dc1de826b005a210a054c0a913b104de04788d081e70a8c1c840c38aa205042dc83970b960eaa047c31f02ba023c26984690ae5023e278831f11ba15fc04784df0186233446d85390026237426f819511c62384216814913620d8429d89cf09fe0fa415740c391ba137c46688df0186236a063c3b1139e0e4424a83c709c5030e47187f5085a022c0a485b713620c741b080b18776150a047c15d063e023c058855f10d102c61d889cf07220fec1f983c306020b2c1498484811f0c7c0ae857f0286233446f808f07520f841c685670b4a09e40fc408f832a0e441c983c307e602c429582ad01860d9404783dd026e21a421180c681870e441e183c707261254061851501e613ca2bfc469063d13c618f815d0afe10be23483c90aca0e441d1842f09e115061e482e50a8202c42b2457f863e057423483c90af910be21781f68a73237447d88f9098214e22bec3e1072115ce1e4856507220e8c0fb842f07c213c22afc0b7112d0c7e18f88d881f703ec325431f91ba0c7c0ae88cd11c20b3c2af88da89df238c216c4c111cd0c3e4c78844859f0f241ca8391059e13c421682e109de1124004830e89a711ec23a88f0863f236446e815d119a134c29588df032a238419688db063e143c2c4834f0ae5134e0ae83c9072211bc151c4d30545157e23d832d091a0ca44de85910c4a0eec1848841009213442e887f482bb0574468436191be238c2ef886886b304d41d8852500120d642d483c50cc60d8229cc8f10ba2187c4224509832e03120aec8e5119a23740ae84e90a110576234815c8a6b0e4c32a83908a670e7407844df891e123448040ed85e6137c0cc820d01d9145e4de8328881b0cbc206440f897e103a0aec8e511b2233446888dd11be238444b822d06da0572284c47911be238444b8195091a18e227fc8410fea263c40e44e9897e238a272c19301890db62c8832881fb03f41b644e38832102a17fc3a5064508f61f9823c85c70024053835b05fe0b8a265c473094b0bb430b4303865a0b7a0eec34f03b90c06181830087c314ac15183e103ed12261bc8634890f1fb4407832f1021054621d815088bf239405d88b888a32374221c0bb1161108e10888e28837239c05d88ba87ff0bc401b89c10aa103ee1f180fa83ef138c0fb84e885070a0c22f43238a720fe41c942fd808a082a17dc32305b30d5c2f1402b8a860ec401582ca826b0ec42a182cb05fa0bec1d883c505960be416c8641014e106409a438987e20e221fbc3a30bb10f96192832706ae0b1217dc3a305f60b2a1efc95f0a3a25621ecc41b09110d561d182c484830f041e2833b07b20f041aa863f04810f660b182c506450e1e053857f0a7103ce1d880f306ca029a1c0c1c509490d6617c800905960de41b843018602029a19dc33b0c89012e025835886c30e2405343298b9e19fa16fc3c909961592125c39104960e52154c5650792092c1c8429988f2037a127c0bb117d04d606d813501ad077601b829903b90906162839280e701cc1b084ef049e000419483f9071a1142039c07306c20aa422482df05c60b84000824106490b7e224807306c20e1c25684a907220f242cf42a985520e4a162c3f90ba90aa61fc83f10afa029a127c36105c60b7c1e2838d07be0c8a120c3830c41079e05d88ec80e7079c1b082e300e6093c23482df07b20aa417f824107ee) (ReplayFast.packedGroup 6 0x434047802906d21df43c088bb116e22d445c818708f2152404f810188da22b204fc32d02020b6c4c584bb057a0fb41f58351079e0e7404f4187917622dc45a8299117104360c3810d0792071c23485270265071e047810d030e00a41e4816908da17bc2fc8565072225244a284750c210436047846b0052061c0bf823908da251c11682b30266071c026810d0507074424b82b0838f0c441598347129225144a1804d0a3a119c0e386d6830f023c014818704a20f24235843905be0e44196839712c20d8419f8806830f00a4047846b06d209440a589650c3625aa0a5c479045a029406285910176052c0c38001009a0a0c4704187829217ec0dd81c1059e0cb40c382da859f25840cb810d100d0b1e25f891681e70f24079857c811f00a4047800d113e0c4400e8029011e0034170808f0cf20f42125c4c11125046e246848f124503f616784bf0495023e07e808f07920ddc128811b058d0b8605b8870858f22b4160c3031169046e1e483770a4e04cc1e48527016e046c16f4291806222ca0fcc2e505c1023e07e82510052023c48c891b122a11e426185eb0292172c4ca82c108d22432047c0fd04a200a4163808f032a11a40fc829112d6251c22f8329009a1812148c4c3117625b44a4836d052107e60ca85eb0292022c2e589b1132a260c0fc828b05820134159408f811e0c7e3008964811f023c01442c788f20c7a047c17f062222cc4b2896708f208b424784e50176023c40240fd86220b1c07e802906d20e3c1b88149014a22cc45a889f1362065429d86050086206a1c7c47908ea230a1b8c48d091e2312186c9670982258a07ec0fd06220b1a171c9170982246a163c46f079215941c8813507ea0e8c163820281fb03f4014817f062202ec047c561011d0946246848f12d903f61b4802905c608b448c896512e6202c4b58475091e03f4185825110690b8e0148369061a0b8c18fc47512c90c3623c82e382fe0b8c24780c508b6115440242e3923625b424684e510190b3e46584c1118d092e26188c8844b130c44841a9914e02ec4694135885e0b3a014c029035201e418b82f300f2003c154824b078a0f04188823d014e04d4159822502ba11ac0d6807d061a02ec122889f05c60c7a0aec45f097e05741acc0bb116d04d609a89cf05260dc2112c079001e0aa4184822508bd0c3e43880b7113d0c2645980bb00f2237a0d4c1a900510bce1148868856722b4151c0bb11b1089623882830359085e05d88e6835b19cc4704173916e02dc4424133854621ea094c883016e22d2076c9470986252202bc32f106100a601488a5017601e4468402980520f242b2839107d204a41cb8493061100a6014892b09d624c402b846d1249015e2388933091e05244ca892d050610fc27e402986220c3c02b83c90c5e15941c8800907d204a41cb83b1059e241c49987fd124a123c22d82f305be085c014832b02e6209202bc30f125a13ac498848d08e205241128933120e03b44928469125e13b428e81ad099a0834108839710ea0d644d780d902861ff402b813308b61ab2076c907029226c410f83110252229405d807d056603b43fe42b3801227e4159837d865e20920a7c14f128d0bde50b82f70b250da61b484c1097e25ca1b4c96f098625c21b0c96d098225a21adc35b0a3e21821adc0b70176219a18fc83f0fe60bd400c881a83630e8c0d842b1808217b212ac25505610c5e05c855e84f311ec13c431588d62332006c169001906a615481a8861f0c4449588b30176136c03e4309924a0c1449642e1882619641fa864085a7029c1fa838f083e188a10cc83f016e20e20afc8b9016e221a0a9c8bb016e2222094c8a5016e21d2058c829131e1ffa018c0b711010036313800d00f2007605d807c801b003400e8627116600c403e8407096a0f441dd8397016214dc30787f30aee22b2058c57b115a14dc1d787f30c920382018c8b3001a11ec00e80490252206c4c787f30062163c45685bb016208a2094c01d009222cc31388b1001a181411485bd0b66263409487f3115a02c6058831c817b0854401409f817a0862006c01d115e00340af8369078a01e40f5855d02a6027a15ac82f131e2012151c0b71159088643e8181816e22ba064c0c9116105462c6808504c5041e4c189b109a100c623d858f020e1524018411b865a220a083c47b056a194a032c12b0082101c25a8065062e09ba00ec627003a01e403e40c9816e21fa03cc11b096900c61dd84c90b01007633681070206189c0bf8229047a032423d803103260c7c1a98143003a0ec44e7846907220fa41dd826b028a191c2da848d065626c4110896112d200ac17884910d4500761a9847b059a0164226869b05a616d42de85550b2200740c0807902a219c2018c47b1006201401887ff0762273c1c883e906c2201a064c0bb0452041c31382a3116207bc459847505c2273c064849308d20fa419588b9116e0edc45a42e1916622b4179846f003622d41f4844084a3010c302420386b60b820fcc8b5052225aa0aac48d0611053e25f8944821314ac3358288807b094401e4107863e0c3c114847b020e010c05d88b30062179c45685bb03f1041e1a9847b0176041c45683b1139e0e441f483611169041e05d810310360cbc18a83e90212041c0aa8393029e13d433082030cbd0c561978647062a)) (q (ReplayFast.packedGroup 6 0x11cc092c68305c6187a075c0790239014e003890d02460494166805301d5056e295815d0725049e2d985bd0481046e08d89210916247a075c051054207942cb8203093503961cb832b06960d3c0ef40e18be6255a050c53b105901fe41984c1106d013e277820706b1009618b82f2803f256c2478970800f007c0038a170b26068c0f682370412066200fc0250246013c3f7801f00fe1164427885702b616cc4de804d09360704161885480ff013c091885700fe11cc42a407f809e048c01287ef00fe217400f804d093611a40e088590bca140c1858813137a0b3c4f9883880ff11a425a860f077616540708854809f013c0918025003e0d4c0c080e512860bbc0fc812703c618ac14288310656010417788b5016e220c095849500de0e5c050853f01d601fa0f1c07904a103960918025009e007c0c08353091a039416088290082126c0e0829883031ffc40384cb1009007e09180250542200c150804d093607044ab88b10586007c2c2415992b613044af404f88d2013c0f1812306a60094026849b038208440ac8291059e0602108c2511012203440387f30a3a02dc3f882cf0fd60cc44e3826c82e713040b941e3804a048c1e883a3075212d420382cd082214b429583ca809f0094091804f03c60094091804d0542256c4af895907be1304245849b03ca07040df825904220d3c21e84e70a5212cc28584f9094108460ac895683c700941508802809f013c25a860f12b6200c1dd887f042203844ab418192c20b0441741638a4e1a0400d415d8b4a10742084147808a15e40b185d281cb0d4c1778296804b00940c0807c804b19b40918181004a11a405c80bb11620d4c3f982b305de03942da899502b606b2072c2d10aa20eec2938880804b06040918025017622c43f980e505660bbc20d83ef088206b2072c0bb11621fcc0f282cd056603942958289045210f411e81e281cb0bbc22f84770c2e06b2012c123017622c40a38025018e08a2012c41b08be039424785cd0049051e1a98209049606b4246815d028d0b7e4af80df12b1060602886270301081e260841a830307942cb81bf04ca081c0e484aa82830f8c4e940e586a60392091c009121e002442882d51296060443e82df00860504400894f115e02ec46d8123127a0cb424d81c10aa6253216fc94b0362013425c88010936165c415894f03ae0b0423e862c85ab002415081b085a70024110422386be088c12342cf8082048a160c26d09ba0bd2105c3b30929048e09584690245059e0f28593142e126c0b381be819f045c067862280a7011419e85470ad2022402981c706aa0dfc10542b18012243a0d8c1ef11b5049620181b102490aa6197832d1045035613b80d483c7099c0f183be853f145c29d4271872a09c41c9429982b2250213dc94303ea201a138c3bb072e18ea125c47308ee2592120c2ed0c32182a091c3b1024626ba11cc2fd0a9d021e0438262845b0ec42b7422583fa080e0eb854b053e09920fcc5bd0b9e16cc18941f585de0b520c2c1f50bb505861c683cb086e045a091c35f04a609ea017c02f122102061d18664805f00bc03bc6271236122c48a402f805e24741508426805f00bc488403b85e2048a017c5d7005e24344898627030a0202017c9130c4e061410f802f108e058401d8677080a0fc41fc8337067623341ec80b910e20f8c27b402f80ee16ec01788cd017221c40e3c3b1139e0e2402983f90a8e0d2c27b83e30675060e1fb83e4805f10140908089069e00bc0c182d6830b246c17184c3123211a448682a1062a24540b288210bc20eec293845c82cb01142bc85d305fe0b120b1c2c5026b0e9c191408180a20202079c2ed01e60d12091c1dd0aa10236176808d043d047618388cc81e71354290409f8496223a047c1c7016e02ec4354017898625da004c017001101d605b887a805302e441e400980e60022007c0b911b90026004846d011d0026047846b00ea0024007802912ba0f242b2839107d20e5c4ab895f12b6256423a811c80eb002401480f312b9002601488b1013e003c0478029045a11ac49f895712be256c03a88030406002411682710776059204fc029116200a403c809e801f00a449482a9005225740148929011e136400781ed05ed027e05d88dc811f04d40b18029122204d40b1809f001a04d4014808f12ba027c09a8029116211a423c822d024614944ad8803082a08442a1887e824711a41dd89570246256a0b1c163048206141ca409f80e6027c0148929026a003c0fc414b8172223209ac02900e6052c4948911127e04d44ae83c90c5e0e440008009072e200c4ab84a70c0a16ca09ac02900e6052c49488b1045a2444006895f098611e409a80091006080c272413593f604d2101c48b12b1052e26d8135805201cc03e80730885027e03e80290885023e09a83c90c5e15941c8800107ea0ff41d182d305f2080a014c09f107e027c0148857079202dc2b2839110720fa41cb8493060a213a014c09f011e00a40bf846b08da171442d885710b2103c427409f813e03cc04f814b091a01e40d6414b811e11b4235802902960e3c45c88ad116e103c45a414b813e052c03c845e8297027c047846b08da00a403c82b302ba052a0e3c65b10c9061e4ba84c112f104360e881e8820312fc112409f821a023c04f83710582040204fc08f08d6) (ReplayFast.packedGroup 6 0x174401d8015021a028c10f861f0a9220b40708958802b004401d80510542009c043801502f603dc06d81ff07e2016a051c85310ae047c42a40878542009c31e405b85b2032a013c5dd00a208740e7817d037a009c06a401581f2113c0f140118336004401d8015016a043200ac009007600f40b4846b002a24f43ff8949115a25144a184c101be16ec12185ef089a14240cb80e7063900560bf801108d60124004803b002a021c0a0805b01560d84186807f05de049c25e83330a1e16442fb81dc80b707d4045821f100a16dc25b401180120404235803b007a05fc0d681d3025a0a9414e8009007a0164235803b02d205fc04380a300b6099400885dd068e0614277830d06c201fc0ac841708ce268c08586e8825b11ac01d803d02fe06b40e9817f007a00ec23581ad010e00240b4812d014506b6004823d0219028e2f787ff129225144a185fd082e065c051842501bd04b602a817f0076021c2358009007a04b44a68951100225544a7882b01be090c180412d810e00240d68185061a0d84265815880ab04b402a41d3909e00243f788510bca07d20c2c1851296236c4aa8633129d061610f8549030a0d4c401895907ce20b20c2c1d30b0e061416d848683a724fc4a581851005072e20c828e836323bc24588ec835f0e0c25741ad801208f202dc00900b50666004819883570024008419b801204020ccc01113f102ae40484c11019021e0e88043006a006405581bb0502021c141414f9292122c4a1413f827e00842d5401582f6086c00a4055809a01520a0c801129a253c4aa85b112a104b602681cf04b606f2086c25104d9036e2a7818903360d8c24480da81ef0a9407b810d0349015602a81bf039606ea02dc04d00b5043e02a85310196128c25540ab854e0a9410e81d50be100ee313803b001201e40d8403b807605fc0558309025a010c0e881bb089600640a782cd021d00de0ef8036825b119403c812d00ae0b9a055c03d01560064021844b03a206ec0a087ff029f069402a4141859a05fc009810f83d60042055c03d007611ac03c814f127e05a42f785f908c611941a38467021e1ffc2e8884f0156158a087c2cd007a05fc00982f1032e01642828699109e043c02481fa81570eec2be4057865e0bb41bd8375134500ee313803b001200f449e894b129a186c4a7403b807a11ec01d8079025a015c021844b03a206ec0ec8071091a258402a81eb034a215c403835307fd01c60e880430c3e0504195832d00e209ec055885680af015c0a0848d035905060fa861f04fe20142e88854807711ec0b4803d028217e42f7848d0116187c2db89830456213c01d85d10ffd050601e893e826f0cbc2878507100904b603c8450824b0ad442a411f865a09fa02bc32d00ad043e12a81ae821314ac08484b104ce0dac21981f6807b00f4006846d005e0ec41c883bb08d20adc0bf80490ba2227c2f789170332047c48c81eb01ea06ea01fc03f0682185207ac289021217d2065c055096100f6236803c818f0b7c4ad40bd8176230202dc0110005012e0658954807b00f401785d1017a0a94155829d08d20ec402481eb0aba06ec132822303ad00f62348009007a0da413c804b00b601242e88251014a082409b8804817b11a41d881410b85016e025803d08d2002413c836904a2022c4c1805b0c3e254c457839b1299016e42d839910a9012e02585d10092002401e827908d20da4100826d0495012e2348009024a00f413c836904da022c05e8009024a0ec41c889cf0caa10ac1e58457076a0f8c1af8348807b0ec44e7804b062200f402485d1092a031c095812d0222181c0fe81be807b11a41d8804b04a20c444e783e9001205fc02d847b0406179401e84950022043c063405b84a22554108805b019713044a8405b811605244c189b1129a06544a789510a76032c41581ab04b2010c2b6404b87620e441e383c3139e11a4004805b0092174424a8419014e012c103826d02b2092a025c33b0095016e2348009024a081c136815900b6092c02680c680b70024092846904da0564103894b007b002409283b107220f1c1e183bb139e08b4045834f0b6e168c1cf82e9059603d40e9866308160e0c10784ad00aa03dc01e805a84db2564245895e84bf10d41e5424b814a082440142418796167211ec0110bb904de23a8136802b00540dd423784be0afc07b8094842311d44a64209937a1644268420788ea11ec4bd42018ba202d205ec94b12ba02f44ab41cb8396097c04a410188ea11ec4a6409f8202027a019c033000d071e0168006805f00bc423419988b61fea0c0c48b0c5101a612d806880bb0dcc02e415d86a6269a017c02f0561055e0ab832308ae0cdc1f2415787460b241f241258542071a08dc363031100be08d83110012001c017411b82ae002400381990236175c09284690402056c1dd83e906ce2452092c181000e055c2eb8683000e175c0ae411b800e055c0cc811b0bae0492101c3b1139e1a041c841f9830224420f1c3a709ed077e2c881268347123c30f41578012243c00385d7000e055c0ccc009005d057630f82c71231055e4868913094a2452091c4bf0c3d014e2188156800f001c0ae891100a6211c091891309962452061c47305da030a0c0c48d1229057600380eb85420472029c007108e048c0298911121a03ac48d848f1226))) (q (q (ReplayFast.packedGroup 6 0x86091805500a604ac1af85270416006c1f1824704a610ac00483cb00420734034810f0129048e09581d11392155c23686130b5d00a623d802880ab091c1af825313f2015411189df04e60542010c04104c6008400140538082088c0958247053609cc029411f880e056a014c02902b9046e014860c823300a40b140c38052030a08ac02902450436014861e821700a413f41038052268a080c029081903fe014844681c700a407140fd80520512078c02901e103de0148586814b00a405240f380520522073c0290bd5036e014858a81ab00a407f40cf80520c6205ec029063502ce150835a815b00a40fa40538232014c08a409f8052087a04ec0291409022e014808a810311cc01480f2809f003c48840298102189c014808100ee013c15080d4810b01440f28597018a152c0e48264809f013c0408077803e02b2027c0290176036a014c0bd007a027404f848b0166021403b819308c20204028858f0c4e040c1218013016a021c01480b9009e0ab440c40bd813a027c245808508c2020402880770b1e02cc17d8627049d027604284610102014403b858f01660bec313809d0c6e06c204ec0810c4e00f405e82a1013902f604080b308d2027c245807700a2055c04281930c4e0a84481890501ce23ea04fc08508c2020402880770b1e02cc17d81930c4e027c06781b102ae11a405e88ff11ee23f4073c2150b0608d2067c081010a118402880770b1e02cc17d80cf017202f601e809f01661184042808100a201dc2c782430326189c00980b5010e15ac44582ad102d02ce004894f00120204313848b013e02f447a409f85420202043c0b50af2125c19e80b3047101de00780770103043407b8081013e076c22981e50cfa03f446e81bf037612641308087033a062c0bd824d03d208a204fc0e7013d020607b810d010205a4016867d01fa0dbc2468085002611844188857129e0d4c09b85f881fb07940ed8001031a07b40438095039e06e207bc1c701ce24a40e380818102039e086800f001a07e2070c1c703b608bc2988a170002031206fc605024d03160e381e5084210f2042c085018a043206dc8ab091622a206ac8d709162352062c0c5010a007c056892d018a021400f80ad091624ca056c051038e126c0f280ad039207fc31881f0819f0a840f388bc818b035406d848b018a22d405b8883008a033a06ac0db0916035409440db81b60a84042821681b7021445d40d5818a021406a803d00a2007c063841a81ab122c45a848b018a014401e801f018e033e05d88e0818f0484202808906ae188c097834c818b0214100810c815b014421084b0811b24b40e28824810b189c042808d001e027e0408928811b02140ed808d013e028e0438232813f023404282a5033e126c0f2845303160744124824d03d20092046c085000202340cf8592811b021400081db010e07940dc81cf03da0252043c25d07410216042800d0ff600342e8802e810b071c03c866f00f90206246892c80e302041c8405f864604d41d680a7058a143202bc323074a0e1a022c045025610140674055825614dc105404f829623ea025c085015a195c08b4037867a01140c140358a6e1ffa011c235032a22ca00bc18700be005a008c30f001f11ac004800f0022012c43e803703a215340bf8035002b07442a68023002900de00780111106010c0e8800f08da000c0dd81d9002221fc440887b099600dc41c80050fe1012e025800f002221f2025c04b001e0044442404b801e0044441804b08da11ec007801100a221ec02786271111013e260848b011a2202025c00f002221f4007801110fe0044007846d102a21ec4418881091a015a00ac2a50b7e005201ac0510542189c140402385ba00d40e885bf04ee05f401189c8803f0fe408d400f801e02dc05c82a1112d003e0cd800908da007c4a5893f001e256c063854905d6255a00fc04b08da002403c801f12a2253c06289550a92037a00fc01f08da01e4086804303a206ec0f5804f00e20d8418684cb0bc9013e4a480390346213a00fc01108da013c02a8079003e25c44ad8945001225444b4817305b607d41a980870a6e2162027c09f08da0044027800f80f2003a04fc04b002201e4086846d013e0354051821f0a9210a409940d5821a0ce44a183610a65033615084ee81970fa413840c5929e2544214893c810f201c40688090ffe0cb404340a38982054a027c82d12be21fc0ac893f12b6013c4ac409f902a20dc41988311052119c043409d90de122c436405f898a017a043c39d098203c203fc4c10345017e25f818680b7027c05b80fc80ab02e4471404f873a0602025c011004900ee122805e802b0a9c13a85f08023066c01d846b007a00540088039929213044a24011802a002401e893d007a005401d814f0022174442788ad0c3e24fc15082a2802b0044004803b08d600541b0830d00960da401c807f131e1794265814702b100e617684650bc20eec1ca83e913460564013c2a1009d00560088009007600544aa894f004e074402181a5010e01544a5863311b5009e01d8009002a25544a7848b019a08fc2358951129a00e44e5823b01be152428e87b50f6602fc0b4882b0c520ccc15e8397013a127c1c981c308fe120c1f484cf01ba084c0624015802200ec00a81d1003200d40d2810500aa04fc13240158022) (ReplayFast.packedGroup 6 0x3c017801700060aa4024819103d612640eb8205000a02641a781c1104221c448a80e9018200ec19440218002003c3fd40178002003c0178049131a005c022800300661fec41082ef065e017404e40178002003c003811c80070004007804301d6010c0238033002e009c2348021000200f402880a50c0a22044b18003105d0086000803d05420082013c017008601440008033014a009c3028940804f00cc021801700a20004023804b050e1932010c037010d005e00b80430c4e009a00bc043002e01442e983f900ae115c23482a10002189c023800f02ca0d5c1f280210cea0e0c0d385bf093212a40ec804f0056237c05c88810a4e0ecc0f984d6809f250441483811285005e02180510c4e011c00b802b063d005e02180010c4e013c00b803d00b5013e021862708d203b2025c08b0b6e04840448405069e0cac16b84c701e1010e000804b12b20034023804f02b211a449f8957005606540938043137a0282027c0330096256405289bd0002255c0ca82bb0c09012e0278000803b001c00e404780120b544a54025804a0002022c001001e0ac2020c007105500fe003807c8067066c000402d86a616f42e7826b06ea02f2005c00b101100ae06f8000804b03cc083808a804301440008627001e089431e4015931e201a009c829106e1274418400b931e20ca001c00108f6189c05c80cd01e626c42048128800300042358020800300ac001800102be11dc16940038056000c012804d0065000e001802b002a0322001c009005608840158025009a01e41b480030056004c005810d0431000601680010067004c01081db0b2e07940708631012900b6009816700560134012402b8042004c0ed80150056010c25c81d1000e11ac1b7802d00da04c401f821b01a601540198534807f00840e8801302fa04140ce4033802600840ed809503c2019411883db0002062c146804a805700ac0008033004211b42358009002600840ed8597018a079404a81bf0c62148c1ca806f04bd00ce01580010026126c010802b0002004c14e81ff018900ae009802d000600ac009802103b6164c0f28a17033e05dc0bc80a9037100ae010801303b600cc0d0850103c206d404a821d02f900860e380128033002449e829f129d004e00489270056011c0098019002a24a4020804500420e4c1d481eb032203d40248469007e14b419a8002807f0ae4289402180f207ac2ae83e90a2200fc1dd8021069e12c2010c02105ad00fe288839100e20ec409c803f06ba01ca022c0151252006402380410aba004c02283b1139e12541c881110395011600c8469125e24cc26080a5137a027c2dd80e7139600544948047008206440e0855d04b207ac009805f05e20b0c03483bb072a0fa406e80e3008a14a40338073895e05b4035c1130135017e0e08015125221dc4f9890903a2209c2818938808f006400a892900be00ac020c469008224ba015c02b12490106424804100fe24ca015c0190056011c056406380c60af2015c02b1092017e024898d0ff9011e495802b109206440e0801512520bb402f812704e226f41f482c3008e01ac031c5ad0b96033a02fc015125200ac42482ed00ba017c4c787fc80bf17443f4405d8196040a023c01512520cb41be804583a2242a015c019002a24a40aa892c803f03fc1b28562803311cc4954015802a018c05940158032018c02880150056249200cc04500c6005400c80b5003e10144248047005e24b43fe82ef00b901160318009124d007e0288327002a00ac29e834d003e113c022401980c6005400c813a808b002402f8241014d0066028898d005601cc06340158106018c0288227028e13ac00a8019131a00bc0038077074e035c06c827d0c7a083403180090382011406a4083803203e403bc051003e09a41f24019816a018c0d5801880e7111422484010a8901be2278393072a0e9c1dc4063838e018c03b405d904a02343fe833300ba180a022c38b008a24da015c389139e0ec415083f909ee0f8c19d802b06490056003801480d311cc08d404588f60112031c063008d01960ed818e80c3003c017885510260abc42b405583b6028a029c009115d012e0ba81b6808f011c3138084808f003c0d48073008e012c007892708e60bb404f810b0b7603942ac404b801e11ac49784c10c4e24ca023c46d001e249200ac051002a074431e4045859a0e2c239893a808311a44978849008a010405f8931023e0d6a022c46910920d4c188892f0012011430783b1139e0e4423683e9077601f402080bd01fa1724239855b127604240ec8083114d0116234892f1092010443c887708e615f40ad83bb07d203f2020c477022900864ce80bc800f04ac02089f9000e1014022811701260622003c041025627e401083ad074e001c023806f0096053405383830122024c256404b808204ac4fc8021075a0e9c003804700de16642c68117052606cc04d40478082012a003c021074e0eb4095804100ca001c029804700de02bc05383fd0a1a09bc08b8295087606cc25840478042001c1d683b100a60184023834304ae01541bc81ae808f0ecc1d3812b0082163408b827507fa011c0e6823701a2025a02ac0550366163202ac5a108920d0a029c04100420e9c1d680090256014c05383fd0a1a05841ca4007800e0662029c263070a155a003c67d000d)) (q (ReplayFast.packedGroup 5 0x11a4456802b1165005600488b6800f000400780030622001c03e8005001600240068033117613041f78029107e0124012898d0fe5001e00b8007000a00540048001001a000c01988bb103613040804017802a00140048033002e218c03d88b4802f00140048001001a005a00ac005001200040068015002f130445d4015802a00140048001006603cc4d8802310c50056000803d002700244564011809a01f2005c05300130004019801701e626c400580050012004c008816e80270004009800f00060c440198017017601f40268005038205ac27d80da80270004019801701e626c40058005001205c4008c1951299002e0088017000200140068003062200cc007810d017601f400c82b7015a040400d8013002a002c03d8839131e1fc2005c00b10b1005600a8856802720cc00988148037001c40985370fd5006600c8001001e000c1888033002e02ec03e804d021a0014012801b007a00c200dc035109d0066000800f00060c440198017014a02ec03e804d0c0a0012008c01700020014001803308d2004400c8101109e0124052860508d2250200cc469002e000400280030622003c05d807d009a00640ca8081109e20a40038026803300140198025024900460088017805e006400480170036088400280490055006e0188017805e008400c804900060c44000800f0012006c4c683e9002e253440282ef020602ec01f882e802f008400d83e9003201244c6802f002e000c00484170206110400183110002003c00e8830805f002400b893d004200640248001000a25040178527131a0eec3ff831d0b76179a017c01700e9009e43d800f02fe002441480b1131e03bc2268059028603ea010c001000a00341b0801700720064024800300660f542c7898d0155006600b8001000a003400180330012006426284c1007217944aa815512d9006601080190002005c427885700060ca42cd8219137a001c0304019800200140048027129a065400080050012005c0018311001e07bc00c8221008201f2013c003002e00cc08c8133016e05544414021802e0004002800d000600cc00480390bca25440aa8360802f02dc000803d000a003400b84c11111005e000803d08d22212008c00300660432002c0050002003c486803d00220002002c001001e00bc002898f0ff600040078045002e000c019802106421942010c0030002003c010832d1229008602282ef04e20fa40318002800b00040078045005e01240f5849903221574001803303ae0aa4102800500420bbc09e809d04e20d3c03540058002003c0178191009207ac24c81d7040a000c1548033000a02641a780f70002) (q (ReplayFast.packedGroup 2 0x2c004800d0cda01f4026800710b211a4002884f00562152006c00b000600cc086800b0066000c01680170b2226f40018007000200140068311001e00644a2803d110a0c3405c80110c090066000800b000a000c01984690232023c026828b1281005e0058003065a007a004c049000e002c0048005116e) (ReplayFast.packedGroup 1 0x7000211a400a40018026002c002800306a600040618960800b000400488568003000400780030622))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19265 : (runProg 6 (evenMask 217) (s19265,get4 s19265 0) p19265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h85 h89 h105 h115 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u114 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117) u121 121)
  have good : Claims4 f s19265 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6830 u25 25) u89 89),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z1236 96),Z2336,Z3823⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R (R Z7242 u25 25) u89 89) u116 116),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u96 Z1560 96),Z2646,Z5309⟩,⟨⟨Z617,(R Z7482 u118 118),Z617,Z617⟩,Z1857,Z3111,Z5807⟩,⟨(R (R Z959 u3 3) u17 17),(R u112 Z2067 112),Z3488,(R (R (R Z6251 u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z172,(R (R Z6948 u25 25) u89 89),Z172,Z172⟩,(R Z1354 u89 89),(R u112 Z2388 112),Z3862⟩,⟨⟨Z353,(R Z7311 u75 75),Z353,Z353⟩,(R u96 Z1646 96),(R Z2756 u50 50),Z5389⟩,⟨⟨Z690,Z7545,Z690,Z690⟩,Z1906,Z3184,Z5866⟩,⟨Z1018,Z2162,Z3613,Z6398⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7071 u25 25) u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1420 32),(R u48 Z2465 48),Z4900⟩,⟨⟨(R u9 Z466 9),(R Z7369 u75 75),(R u9 Z466 9),(R u9 Z466 9)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u49 Z2898 49),Z5505⟩,⟨⟨Z738,(R (R (R Z7691 u25 25) u89 89) u116 116),Z738,Z738⟩,Z1963,(R u112 (R u96 Z3310 96) 112),Z6020⟩,⟨Z1095,(R u105 Z2217 105),Z3656,(R (R Z6528 u25 25) u89 89)⟩⟩,⟨⟨⟨Z281,(R Z7175 u75 75),Z281,Z281⟩,(R u85 Z1507 85),(R u49 Z2495 49),Z5065⟩,⟨⟨(R u9 Z516 9),(R (R (R Z7439 u25 25) u89 89) u118 118),(R u9 Z516 9),(R u9 Z516 9)⟩,(R (R Z1812 u97 97) u115 115),Z3044,Z5702⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R (R Z7718 u25 25) u89 89) u116 116) u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u119 Z2015 119),Z3393,(R Z6108 u75 75)⟩,⟨(R u85 Z1185 85),(R u112 Z2280 112),Z3761,(R Z6688 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z6836 u25 25) u89 89),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1245 96),Z2341,Z3830⟩,⟨⟨Z333,(R (R Z7247 u25 25) u89 89),Z333,Z333⟩,(R u96 Z1600 96),(R Z2652 u50 50),Z5345⟩,⟨⟨(R u9 Z631 9),(R Z7495 u116 116),(R u9 Z631 9),(R u9 Z631 9)⟩,(R Z1867 u116 116),Z3126,Z5813⟩,⟨Z968,(R u112 Z2074 112),Z3498,(R Z6284 u75 75)⟩⟩,⟨⟨⟨Z176,(R (R Z6982 u25 25) u89 89),Z176,Z176⟩,(R Z1358 u89 89),(R u48 Z2410 48),Z3869⟩,⟨⟨Z379,(R (R Z7327 u75 75) u118 118),Z379,Z379⟩,(R u96 Z1651 96),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5413⟩,⟨⟨Z697,(R (R Z7580 u25 25) u89 89),Z697,Z697⟩,(R (R Z1923 u97 97) u117 117),Z3211,Z5871⟩,⟨(R Z1037 u116 116),(R u105 Z2167 105),Z3620,(R Z6432 u118 118)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R (R Z7096 u25 25) u89 89),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,(R u96 Z1440 96),(R u112 Z2474 112),Z4939⟩,⟨⟨Z475,(R Z7396 u75 75),Z475,Z475⟩,(R u114 Z1755 114),Z2959,Z5597⟩,⟨⟨Z743,(R (R Z7696 u25 25) u89 89),Z743,Z743⟩,(R Z1974 u118 118),Z3328,Z6044⟩,⟨Z1121,(R u105 Z2229 105),Z3663,Z6560⟩⟩,⟨⟨⟨Z289,(R (R Z7191 u25 25) u89 89),Z289,Z289⟩,(R u32 Z1530 32),(R u114 (R u113 Z2556 113) 114),Z5160⟩,⟨⟨(R u9 Z524 9),Z7444,(R u9 Z524 9),(R u9 Z524 9)⟩,Z1818,(R (R Z3051 u115 115) u121 121),Z5708⟩,⟨⟨Z883,(R (R (R Z7724 u25 25) u89 89) u118 118),Z883,Z883⟩,(R u119 Z2022 119),Z3399,(R Z6148 u116 116)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z2295,Z3767,Z6718⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),(R Z6858 u118 118),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1327,(R u48 Z2363 48),Z3847⟩,⟨⟨Z343,Z7291,Z343,Z343⟩,(R u96 Z1606 96),Z2742,Z5362⟩,⟨⟨Z654,(R (R Z7514 u25 25) u89 89),Z654,Z654⟩,Z1871,Z3147,Z5834⟩,⟨(R (R Z988 u81 81) u115 115),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3506,(R (R Z6308 u25 25) u89 89)⟩⟩,⟨⟨⟨Z186,(R (R (R Z6987 u25 25) u89 89) u118 118),Z186,Z186⟩,Z1404,(R u112 Z2431 112),Z3876⟩,⟨⟨Z403,(R (R (R Z7345 u25 25) u75 75) u89 89),Z403,Z403⟩,(R u96 Z1656 96),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5417⟩,⟨⟨Z714,(R (R Z7586 u25 25) u89 89),Z714,Z714⟩,Z1934,(R u119 Z3255 119),Z5956⟩,⟨(R Z1041 u116 116),(R u105 Z2171 105),Z3639,(R (R Z6494 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),(R (R Z7119 u25 25) u89 89),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,(R u96 Z1450 96),(R u112 Z2478 112),Z4993⟩,⟨⟨Z501,(R (R Z7412 u25 25) u89 89),Z501,Z501⟩,(R (R Z1787 u3 3) u33 33),(R Z2971 u50 50),Z5668⟩,⟨⟨(R Z772 u75 75),(R (R Z7702 u25 25) u89 89),(R Z772 u75 75),(R Z772 u75 75)⟩,Z1981,Z3337,(R (R Z6058 u25 25) u89 89)⟩,⟨(R u85 Z1127 85),(R u48 Z2254 48),Z3672,(R Z6608 u116 116)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z7204 u25 25) u89 89),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1535 32),(R u49 Z2577 49),Z5198⟩,⟨⟨Z588,(R Z7455 u116 116),Z588,Z588⟩,Z1828,Z3077,Z5750⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7731 u25 25) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u48 Z2045 48),Z3434,(R (R Z6192 u25 25) u89 89)⟩,⟨(R u32 Z1210 32),(R u105 Z2326 105),Z3774,(R (R Z6753 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,Z6916,Z160,Z160⟩,Z1333,(R u112 Z2378 112),Z3855⟩,⟨⟨Z349,(R Z7297 u75 75),Z349,Z349⟩,(R u32 Z1642 32),Z2749,Z5373⟩,⟨⟨(R Z669 u73 73),(R (R Z7520 u25 25) u89 89),(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R Z1896 u5 5) u33 33),(R (R Z3156 u117 117) u121 121),Z5859⟩,⟨Z1005,Z2154,Z3533,Z6340⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z7042 u25 25) u89 89),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1410 u75 75) u89 89),(R u112 Z2435 112),Z4775⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R (R (R Z7351 u25 25) u75 75) u89 89),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z1723,Z2866,Z5478⟩,⟨⟨Z720,(R (R Z7618 u116 116) u118 118),Z720,Z720⟩,Z1954,(R u48 (R u32 Z3284 32) 48),Z5992⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z2188,Z3645,(R (R Z6504 u25 25) u89 89)⟩⟩,⟨⟨⟨Z263,(R (R Z7125 u25 25) u89 89),Z263,Z263⟩,Z1466,(R u112 Z2482 112),Z5055⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z7434 u25 25) u89 89),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1796,Z2999,Z5679⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7707 u25 25) u89 89) u118 118),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2007,Z3380,(R Z6084 u118 118)⟩,⟨Z1148,(R u112 Z2273 112),Z3716,(R Z6664 u116 116)⟩⟩,⟨⟨⟨Z308,Z7225,Z308,Z308⟩,(R u96 Z1549 96),(R u49 Z2590 49),Z5257⟩,⟨⟨Z606,(R Z7476 u116 116),Z606,Z606⟩,Z1845,Z3105,Z5785⟩,⟨⟨(R u114 Z924 114),Z7768,(R u114 Z924 114),(R u114 Z924 114)⟩,(R u112 Z2058 112),Z3454,Z6228⟩,⟨(R u32 Z1219 32),(R u105 Z2332 105),Z3800,(R Z6787 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R Z6831 u25 25) u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,(R u96 Z1238 96),(R u105 Z2338 105),Z3827⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z7243 u25 25) u89 89) u118 118),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1561 96),Z2647,Z5312⟩,⟨⟨Z618,Z7487,Z618,Z618⟩,Z1859,Z3115,Z5808⟩,⟨(R (R Z960 u3 3) u17 17),(R u112 Z2070 112),Z3489,(R (R (R Z6252 u25 25) u75 75) u89 89)⟩⟩,⟨⟨⟨Z173,(R Z6954 u118 118),Z173,Z173⟩,(R Z1355 u89 89),(R u112 Z2389 112),Z3863⟩,⟨⟨Z354,(R (R Z7315 u75 75) u118 118),Z354,Z354⟩,(R u96 Z1647 96),(R Z2757 u50 50),Z5390⟩,⟨⟨Z692,(R Z7560 u118 118),Z692,Z692⟩,(R (R Z1918 u97 97) u117 117),(R Z3206 u118 118),Z5867⟩,⟨Z1023,(R u105 Z2164 105),Z3615,Z6400⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z7072,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,(R u32 Z1426 32),(R u48 Z2471 48),Z4903⟩,⟨⟨(R u9 Z469 9),(R (R Z7386 u75 75) u116 116),(R u9 Z469 9),(R u9 Z469 9)⟩,Z1749,(R u49 Z2904 49),Z5506⟩,⟨⟨Z739,(R (R (R Z7692 u25 25) u89 89) u118 118),Z739,Z739⟩,(R Z1971 u118 118),Z3318,Z6032⟩,⟨Z1111,(R u105 Z2218 105),Z3658,(R (R Z6532 u25 25) u89 89)⟩⟩,⟨⟨⟨Z282,(R (R (R Z7177 u25 25) u75 75) u89 89),Z282,Z282⟩,(R u85 Z1512 85),(R u49 Z2496 49),Z5075⟩,⟨⟨Z518,(R (R Z7441 u25 25) u89 89),Z518,Z518⟩,(R (R Z1814 u97 97) u115 115),(R (R Z3046 u115 115) u121 121),Z5704⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7720 u25 25) u89 89) u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u119 Z2017 119),Z3394,Z6112⟩,⟨(R u85 Z1186 85),(R u112 Z2281 112),Z3763,Z6704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z6837 u25 25) u89 89),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1247 96),Z2345,Z3831⟩,⟨⟨Z334,(R (R Z7278 u116 116) u118 118),Z334,Z334⟩,(R u96 Z1601 96),(R u49 Z2686 49),Z5353⟩,⟨⟨(R u9 Z637 9),(R Z7496 u118 118),(R u9 Z637 9),(R u9 Z637 9)⟩,(R Z1868 u116 116),Z3127,Z5814⟩,⟨(R (R Z984 u81 81) u115 115),(R u112 Z2076 112),Z3500,(R Z6288 u75 75)⟩⟩,⟨⟨⟨Z177,(R (R Z6983 u25 25) u89 89),Z177,Z177⟩,Z1359,(R u112 Z2428 112),Z3870⟩,⟨⟨Z380,(R Z7331 u75 75),Z380,Z380⟩,(R u96 Z1652 96),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5414⟩,⟨⟨Z702,(R (R (R Z7582 u25 25) u89 89) u116 116),Z702,Z702⟩,Z1924,(R u119 Z3248 119),Z5872⟩,⟨(R Z1038 u116 116),(R u105 Z2168 105),Z3632,Z6440⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7101 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1444 96),(R u112 Z2475 112),Z4942⟩,⟨⟨Z478,(R Z7397 u75 75),Z478,Z478⟩,(R (R Z1760 u66 66) u97 97),Z2962,Z5624⟩,⟨⟨Z748,(R (R Z7697 u25 25) u89 89),Z748,Z748⟩,(R Z1975 u118 118),Z3331,Z6046⟩,⟨(R u85 Z1122 85),(R Z2240 u75 75),Z3665,Z6564⟩⟩,⟨⟨⟨Z293,Z7192,Z293,Z293⟩,(R u32 Z1532 32),(R u114 (R u113 Z2557 113) 114),Z5164⟩,⟨⟨(R u9 Z525 9),(R Z7447 u116 116),(R u9 Z525 9),(R u9 Z525 9)⟩,Z1820,Z3052,Z5743⟩,⟨⟨Z894,(R (R (R Z7725 u25 25) u89 89) u118 118),Z894,Z894⟩,Z2025,Z3410,(R Z6152 u118 118)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z2303,Z3769,(R (R Z6720 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6890 u25 25) u89 89),Z141,Z141⟩,(R Z1328 u25 25),(R u48 Z2364 48),Z3849⟩,⟨⟨Z344,Z7292,Z344,Z344⟩,(R u96 Z1607 96),Z2743,Z5368⟩,⟨⟨Z660,(R (R (R Z7516 u25 25) u89 89) u116 116),Z660,Z660⟩,Z1874,(R (R Z3152 u117 117) u121 121),Z5837⟩,⟨Z992,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3512,Z6320⟩⟩,⟨⟨⟨Z187,(R (R Z6989 u25 25) u89 89),Z187,Z187⟩,(R (R Z1407 u75 75) u89 89),(R u112 Z2432 112),Z3878⟩,⟨⟨Z404,(R (R (R (R Z7347 u25 25) u75 75) u89 89) u116 116),Z404,Z404⟩,(R u96 Z1657 96),Z2840,Z5453⟩,⟨⟨Z715,(R (R Z7587 u25 25) u89 89),Z715,Z715⟩,Z1943,Z3260,Z5960⟩,⟨(R u85 Z1070 85),(R u105 Z2172 105),Z3641,(R (R Z6497 u25 25) u89 89)⟩⟩,⟨⟨⟨Z247,(R (R Z7120 u25 25) u89 89),Z247,Z247⟩,(R u96 Z1451 96),(R u112 Z2479 112),Z5001⟩,⟨⟨Z504,(R Z7417 u116 116),Z504,Z504⟩,(R (R Z1788 u3 3) u33 33),(R u114 Z2986 114),Z5669⟩,⟨⟨(R Z773 u75 75),(R (R Z7703 u25 25) u89 89),(R Z773 u75 75),(R Z773 u75 75)⟩,Z1990,Z3339,Z6062⟩,⟨(R u85 Z1129 85),(R u48 Z2259 48),Z3677,Z6620⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z7210 u118 118),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1546 96),(R u49 Z2578 49),Z5213⟩,⟨⟨Z590,(R Z7456 u118 118),Z590,Z590⟩,Z1834,Z3078,Z5751⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7732 u25 25) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2047 48),Z3436,(R Z6212 u116 116)⟩,⟨(R u32 Z1215 32),(R u105 Z2327 105),Z3793,(R (R (R Z6768 u25 25) u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z6921 u25 25) u75 75) u89 89),Z161,Z161⟩,Z1347,(R u112 Z2385 112),Z3859⟩,⟨⟨Z350,(R (R Z7301 u75 75) u116 116),Z350,Z350⟩,(R u96 Z1643 96),Z2750,Z5374⟩,⟨⟨(R Z670 u73 73),(R (R Z7521 u25 25) u89 89),(R Z670 u73 73),(R Z670 u73 73)⟩,(R (R Z1897 u5 5) u33 33),(R (R Z3157 u117 117) u121 121),Z5862⟩,⟨Z1015,Z2155,Z3564,Z6348⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z7048 u118 118),(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1411 u75 75),(R u112 Z2436 112),Z4848⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R (R (R Z7352 u25 25) u75 75) u89 89),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,(R (R Z1733 u33 33) u50 50),(R u119 Z2876 119),Z5479⟩,⟨⟨Z721,(R Z7621 u116 116),Z721,Z721⟩,Z1955,(R u112 (R u96 Z3300 96) 112),Z5996⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z2189,Z3649,(R (R (R Z6512 u25 25) u89 89) u116 116)⟩⟩,⟨⟨⟨Z267,(R (R Z7126 u25 25) u89 89),Z267,Z267⟩,(R u85 Z1500 85),(R u112 Z2484 112),Z5056⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z7435 u25 25) u89 89),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1798,Z3009,Z5686⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7709 u25 25) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u119 Z2009 119),Z3384,Z6092⟩,⟨(R u85 Z1175 85),(R u112 Z2274 112),Z3756,(R Z6668 u116 116)⟩⟩,⟨⟨⟨Z309,(R (R Z7238 u25 25) u89 89),Z309,Z309⟩,(R u96 Z1556 96),(R u49 Z2591 49),Z5277⟩,⟨⟨(R Z613 u75 75),(R Z7478 u116 116),(R Z613 u75 75),(R Z613 u75 75)⟩,Z1846,Z3106,Z5787⟩,⟨⟨(R u114 Z927 114),(R Z7770 u116 116),(R u114 Z927 114),(R u114 Z927 114)⟩,(R u112 Z2061 112),Z3455,(R Z6240 u75 75)⟩,⟨(R u32 Z1221 32),(R u105 Z2333 105),Z3810,(R (R Z6795 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),(R (R (R Z6833 u25 25) u89 89) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1241 96),(R u105 Z2339 105),Z3828⟩,⟨⟨Z331,(R (R Z7245 u25 25) u89 89),Z331,Z331⟩,(R u32 Z1573 32),Z2648,Z5318⟩,⟨⟨Z622,Z7488,Z622,Z622⟩,(R Z1865 u116 116),Z3117,Z5809⟩,⟨(R (R Z962 u3 3) u17 17),(R u112 Z2071 112),Z3495,(R (R Z6272 u75 75) u116 116)⟩⟩,⟨⟨⟨Z174,(R (R Z6960 u25 25) u89 89),Z174,Z174⟩,(R Z1356 u89 89),(R u112 Z2390 112),Z3866⟩,⟨⟨Z377,(R (R (R Z7321 u25 25) u75 75) u89 89),Z377,Z377⟩,(R u96 Z1648 96),(R Z2759 u50 50),Z5410⟩,⟨⟨Z694,(R (R Z7578 u25 25) u89 89),Z694,Z694⟩,(R (R Z1920 u97 97) u117 117),(R Z3208 u118 118),Z5869⟩,⟨Z1029,(R u105 Z2165 105),Z3617,(R (R Z6408 u25 25) u89 89)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7076 u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1431 32),(R u112 Z2472 112),Z4912⟩,⟨⟨Z471,(R (R Z7391 u75 75) u118 118),Z471,Z471⟩,(R u114 Z1750 114),Z2946,Z5508⟩,⟨⟨Z741,(R (R Z7694 u25 25) u89 89),Z741,Z741⟩,Z1972,Z3322,Z6036⟩,⟨Z1114,(R u105 Z2226 105),Z3660,(R Z6548 u116 116)⟩⟩,⟨⟨⟨Z287,(R Z7178 u75 75),Z287,Z287⟩,(R Z1515 u89 89),(R u49 Z2499 49),Z5093⟩,⟨⟨Z519,(R (R Z7442 u25 25) u89 89),Z519,Z519⟩,(R (R Z1815 u97 97) u115 115),(R (R Z3047 u115 115) u121 121),Z5706⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7721 u25 25) u89 89) u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u119 Z2019 119),Z3395,Z6116⟩,⟨(R u119 (R u85 Z1187 85) 119),(R u112 Z2286 112),Z3764,Z6708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z6838 u25 25) u89 89),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1307,(R u48 Z2361 48),Z3832⟩,⟨⟨Z336,(R Z7282 u116 116),Z336,Z336⟩,(R u96 Z1602 96),(R u49 Z2687 49),Z5359⟩,⟨⟨Z646,(R (R Z7512 u25 25) u89 89),Z646,Z646⟩,(R Z1869 u116 116),Z3130,Z5815⟩,⟨(R (R Z985 u81 81) u115 115),(R u105 Z2110 105),Z3503,Z6296⟩⟩,⟨⟨⟨Z184,(R (R Z6984 u25 25) u89 89),Z184,Z184⟩,Z1380,(R u112 Z2429 112),Z3874⟩,⟨⟨Z383,(R (R (R Z7343 u25 25) u75 75) u89 89),Z383,Z383⟩,(R u96 Z1653 96),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5415⟩,⟨⟨Z703,(R (R (R Z7583 u25 25) u89 89) u118 118),Z703,Z703⟩,Z1930,(R u119 Z3251 119),(R Z5930 u116 116)⟩,⟨(R Z1039 u116 116),(R u105 Z2169 105),Z3635,Z6444⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z7105,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,(R u96 Z1445 96),(R u112 Z2476 112),Z4957⟩,⟨⟨Z497,(R (R Z7400 u25 25) u89 89),Z497,Z497⟩,Z1765,(R Z2967 u50 50),Z5649⟩,⟨⟨Z765,(R (R (R Z7699 u25 25) u89 89) u116 116),Z765,Z765⟩,(R Z1976 u118 118),Z3333,Z6048⟩,⟨(R u85 Z1124 85),(R u48 Z2248 48),Z3668,Z6568⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z7197 u118 118),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u32 Z1533 32),(R u114 (R u113 Z2558 113) 114),Z5189⟩,⟨⟨Z565,(R Z7448 u118 118),Z565,Z565⟩,Z1821,Z3054,Z5744⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R Z7726 u25 25) u89 89) u118 118),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u48 Z2039 48),Z3432,Z6160⟩,⟨(R u119 Z1192 119),Z2309,Z3771,(R Z6726 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6906 u25 25) u89 89),Z158,Z158⟩,(R Z1329 u25 25),(R u112 Z2375 112),Z3852⟩,⟨⟨Z345,(R Z7294 u75 75),Z345,Z345⟩,(R u96 Z1608 96),Z2744,Z5371⟩,⟨⟨(R Z665 u73 73),(R (R (R Z7517 u25 25) u89 89) u118 118),(R Z665 u73 73),(R Z665 u73 73)⟩,(R (R Z1893 u5 5) u33 33),(R (R Z3153 u117 117) u121 121),Z5849⟩,⟨Z993,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3515,(R Z6328 u116 116)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z6990 u25 25) u89 89),(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1408 u89 89),(R u112 Z2433 112),Z3881⟩,⟨⟨Z405,(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118),Z405,Z405⟩,(R u96 Z1658 96),(R Z2864 u55 55),Z5476⟩,⟨⟨Z716,(R Z7599 u116 116),Z716,Z716⟩,Z1950,Z3264,Z5964⟩,⟨(R u85 Z1071 85),Z2177,Z3642,(R (R Z6499 u25 25) u89 89)⟩⟩,⟨⟨⟨Z261,(R (R (R Z7122 u25 25) u89 89) u116 116),Z261,Z261⟩,(R u96 Z1456 96),(R u112 Z2480 112),Z5028⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z7418 u118 118),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R Z1789 u3 3) u33 33),(R u114 Z2992 114),Z5671⟩,⟨⟨Z774,(R (R Z7704 u25 25) u89 89),Z774,Z774⟩,Z2004,Z3351,Z6064⟩,⟨Z1138,(R u48 Z2261 48),Z3708,Z6628⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z7216 u25 25) u89 89),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1547 96),(R u49 Z2579 49),Z5226⟩,⟨⟨Z591,Z7460,Z591,Z591⟩,Z1843,(R Z3103 u116 116),Z5760⟩,⟨⟨Z920,Z7766,Z920,Z920⟩,(R u48 Z2048 48),Z3437,(R Z6216 u118 118)⟩,⟨(R u32 Z1216 32),(R u105 Z2328 105),Z3794,(R (R Z6782 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z6935 u25 25) u89 89),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1350,(R u112 Z2386 112),Z3860⟩,⟨⟨Z351,(R Z7306 u75 75),Z351,Z351⟩,(R u96 Z1644 96),Z2754,Z5381⟩,⟨⟨Z671,Z7531,Z671,Z671⟩,Z1899,Z3163,Z5864⟩,⟨Z1016,Z2156,Z3566,(R Z6380 u116 116)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z7052,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1412 u75 75) u89 89),(R u112 Z2437 112),Z4871⟩,⟨⟨(R (R (R u9 Z429 9) u25 25) u41 41),(R (R Z7357 u75 75) u118 118),(R (R (R u9 Z429 9) u25 25) u41 41),(R (R (R u9 Z429 9) u25 25) u41 41)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z2892 u116 116) u118 118),Z5480⟩,⟨⟨Z723,(R (R Z7688 u25 25) u89 89),Z723,Z723⟩,Z1957,(R u112 (R u96 Z3306 96) 112),(R Z6008 u116 116)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z2209,Z3651,(R (R (R Z6516 u25 25) u89 89) u118 118)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7127 u25 25) u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u85 Z1501 85),(R u112 Z2485 112),Z5062⟩,⟨⟨(R u9 Z513 9),(R (R Z7436 u25 25) u89 89),(R u9 Z513 9),(R u9 Z513 9)⟩,Z1800,Z3023,Z5692⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7710 u25 25) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u119 Z2013 119),Z3390,Z6100⟩,⟨(R u85 Z1177 85),(R u112 Z2275 112),Z3759,(R Z6672 u116 116)⟩⟩,⟨⟨⟨Z310,(R (R Z7239 u25 25) u89 89),Z310,Z310⟩,(R u96 Z1557 96),Z2633,Z5279⟩,⟨⟨(R Z614 u75 75),(R Z7480 u118 118),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1848,Z3108,Z5788⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z7785 u116 116),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u112 Z2064 112),Z3456,(R (R (R Z6249 u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1229 96),(R u105 Z2334 105),Z3813,(R (R Z6807 u25 25) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1242 96),(R u105 Z2340 105),Z3829⟩,⟨⟨Z332,(R (R Z7246 u25 25) u89 89),Z332,Z332⟩,(R u96 Z1599 96),(R Z2651 u50 50),Z5325⟩,⟨⟨(R u9 Z625 9),(R (R Z7490 u25 25) u89 89),(R u9 Z625 9),(R u9 Z625 9)⟩,Z1866,Z3121,Z5812⟩,⟨Z967,(R u112 Z2073 112),Z3496,(R (R Z6276 u75 75) u118 118)⟩⟩,⟨⟨⟨Z175,(R Z6965 u116 116),Z175,Z175⟩,(R Z1357 u89 89),(R u48 Z2408 48),Z3868⟩,⟨⟨Z378,(R (R Z7326 u75 75) u116 116),Z378,Z378⟩,(R u96 Z1649 96),(R u119 Z2823 119),Z5411⟩,⟨⟨Z695,(R (R Z7579 u25 25) u89 89),Z695,Z695⟩,(R (R Z1922 u97 97) u117 117),(R Z3210 u118 118),Z5870⟩,⟨Z1036,(R u105 Z2166 105),Z3618,(R Z6428 u116 116)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7084 u25 25) u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1432 32),(R u112 Z2473 112),Z4928⟩,⟨⟨Z472,(R Z7395 u75 75),Z472,Z472⟩,(R u114 Z1752 114),Z2958,Z5586⟩,⟨⟨Z742,(R (R Z7695 u25 25) u89 89),Z742,Z742⟩,(R Z1973 u118 118),Z3326,(R Z6040 u75 75)⟩,⟨(R Z1116 u21 21),(R u105 Z2227 105),Z3661,(R Z6552 u118 118)⟩⟩,⟨⟨⟨Z288,Z7189,Z288,Z288⟩,(R u32 Z1520 32),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z5137⟩,⟨⟨Z522,(R (R Z7443 u25 25) u89 89),Z522,Z522⟩,(R (R Z1817 u97 97) u115 115),(R Z3048 u121 121),Z5707⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7722 u25 25) u89 89) u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u119 Z2020 119),Z3397,(R (R Z6126 u25 25) u89 89)⟩,⟨(R u85 Z1188 85),(R u112 Z2287 112),Z3765,Z6712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R Z6843 u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1325,(R u48 Z2362 48),Z3842⟩,⟨⟨Z342,Z7290,Z342,Z342⟩,(R u96 Z1605 96),(R u49 Z2698 49),Z5360⟩,⟨⟨Z653,(R (R Z7513 u25 25) u89 89),Z653,Z653⟩,(R Z1870 u116 116),Z3131,Z5816⟩,⟨(R (R Z986 u81 81) u115 115),(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3505,(R (R Z6306 u25 25) u89 89)⟩⟩,⟨⟨⟨Z185,(R (R (R Z6986 u25 25) u89 89) u116 116),Z185,Z185⟩,Z1395,(R u112 Z2430 112),Z3875⟩,⟨⟨Z392,(R (R (R Z7344 u25 25) u75 75) u89 89),Z392,Z392⟩,(R u96 Z1654 96),(R u119 (R Z2838 u115 115) 119),Z5416⟩,⟨⟨Z704,(R (R Z7585 u25 25) u89 89),Z704,Z704⟩,Z1931,(R u119 Z3254 119),(R Z5934 u118 118)⟩,⟨(R Z1040 u116 116),(R u105 Z2170 105),Z3637,Z6448⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7118 u25 25) u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1446 96),(R u112 Z2477 112),Z4970⟩,⟨⟨Z498,Z7402,Z498,Z498⟩,(R Z1786 u33 33),(R Z2968 u50 50),Z5652⟩,⟨⟨(R Z771 u75 75),(R (R (R Z7700 u25 25) u89 89) u118 118),(R Z771 u75 75),(R Z771 u75 75)⟩,Z1977,Z3335,Z6052⟩,⟨(R u85 Z1126 85),(R u48 Z2253 48),Z3670,(R Z6580 u116 116)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z7201,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1534 32),(R (R (R u114 Z2574 114) u116 116) u118 118),Z5192⟩,⟨⟨Z567,Z7452,Z567,Z567⟩,Z1822,Z3075,Z5748⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7730 u25 25) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u48 Z2044 48),Z3433,(R (R Z6190 u25 25) u89 89)⟩,⟨(R u119 Z1193 119),Z2315,Z3773,(R (R Z6737 u25 25) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6912 u118 118),Z159,Z159⟩,(R Z1330 u25 25),(R u112 Z2376 112),Z3854⟩,⟨⟨Z347,(R (R (R Z7296 u25 25) u75 75) u89 89),Z347,Z347⟩,(R u32 Z1627 32),Z2748,Z5372⟩,⟨⟨(R Z666 u73 73),(R (R Z7519 u25 25) u89 89),(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R Z1894 u5 5) u33 33),(R Z3154 u121 121),Z5852⟩,⟨Z999,Z2136,Z3528,(R Z6332 u118 118)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z6991 u25 25) u89 89),(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1409 u75 75) u89 89),(R u112 Z2434 112),Z4742⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R (R (R Z7350 u25 25) u75 75) u89 89),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,Z1712,(R Z2865 u55 55),Z5477⟩,⟨⟨Z719,Z7603,Z719,Z719⟩,Z1951,(R u48 (R u32 Z3280 32) 48),Z5980⟩,⟨(R u85 (R Z1089 u81 81) 85),Z2182,Z3644,(R (R Z6502 u25 25) u89 89)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7123 u25 25) u89 89) u118 118),Z262,Z262⟩,(R u96 Z1458 96),(R u112 Z2481 112),Z5053⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z7422,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R (R Z1791 u3 3) u33 33),(R Z2995 u121 121),Z5678⟩,⟨⟨(R Z775 u75 75),(R (R (R Z7706 u25 25) u89 89) u116 116),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u119 Z2006 119),Z3357,(R Z6080 u116 116)⟩,⟨(R Z1147 u118 118),(R u112 Z2269 112),Z3710,(R (R Z6656 u116 116) u118 118)⟩⟩,⟨⟨⟨Z300,(R Z7221 u116 116),Z300,Z300⟩,(R u96 Z1548 96),(R u49 Z2589 49),Z5249⟩,⟨⟨Z605,(R (R Z7474 u116 116) u118 118),Z605,Z605⟩,Z1844,(R Z3104 u116 116),Z5784⟩,⟨⟨(R u114 Z922 114),Z7767,(R u114 Z922 114),(R u114 Z922 114)⟩,(R u48 Z2050 48),Z3452,Z6224⟩,⟨(R u32 Z1218 32),Z2329,Z3799,Z6784⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6940 u116 116),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1353,(R u112 Z2387 112),Z3861⟩,⟨⟨Z352,(R (R (R Z7309 u25 25) u75 75) u89 89),Z352,Z352⟩,(R u96 Z1645 96),(R Z2755 u50 50),Z5388⟩,⟨⟨Z676,(R Z7541 u118 118),Z676,Z676⟩,Z1901,Z3181,Z5865⟩,⟨Z1017,(R Z2159 u41 41),Z3568,(R Z6384 u118 118)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1414 32),(R u48 Z2462 48),Z4875⟩,⟨⟨Z459,(R Z7361 u75 75),Z459,Z459⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u49 Z2895 49),Z5504⟩,⟨⟨Z735,(R (R Z7689 u25 25) u89 89),Z735,Z735⟩,Z1959,(R u112 (R u96 Z3309 96) 112),(R Z6012 u118 118)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z2214,Z3654,(R (R Z6524 u25 25) u89 89)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7161 u116 116),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u85 Z1506 85),(R u112 Z2487 112),Z5064⟩,⟨⟨(R u9 Z515 9),(R (R (R Z7438 u25 25) u89 89) u116 116),(R u9 Z515 9),(R u9 Z515 9)⟩,Z1809,Z3031,Z5697⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7711 u25 25) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2014,Z3392,Z6104⟩,⟨(R u119 (R u85 Z1178 85) 119),(R u112 Z2279 112),Z3760,(R Z6680 u118 118)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z7240 u25 25) u89 89),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u96 Z1559 96),Z2645,Z5284⟩,⟨⟨(R Z616 u75 75),(R Z7481 u118 118),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1851,Z3109,Z5801⟩,⟨Z936,(R u112 Z2065 112),Z3460,(R (R (R Z6250 u25 25) u75 75) u89 89)⟩,⟨(R u96 Z1232 96),Z2335,Z3814,(R (R Z6829 u25 25) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19265 ok19265)
