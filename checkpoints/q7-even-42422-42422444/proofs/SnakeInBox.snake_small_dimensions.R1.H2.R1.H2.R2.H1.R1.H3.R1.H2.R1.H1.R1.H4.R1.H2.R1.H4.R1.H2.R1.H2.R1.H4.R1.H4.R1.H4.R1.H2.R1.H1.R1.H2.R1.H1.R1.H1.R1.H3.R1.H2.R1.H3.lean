import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s12458 : Store4 := (node (node (node (node (node (lf 90119) (lf 12544308438262711230546) (lf 3293509) (lf 115459526344786)) (node (lf 50031738740763) (lf 1827037) (lf 5829873772398985314328) (lf 135247849963624)) (node (lf 32439284441139) (lf 16309182643) (lf 7527109338470707314718) (lf 32439284441139)) (node (lf 499761) (lf 1056881) (lf 945844441963970574) (lf 499761))) (node (node (lf 5033271307) (lf 5973286937) (lf 3375457) (lf 134148204068876)) (node (lf 270365) (lf 860199) (lf 7526983236581629083676) (lf 270365)) (node (lf 30239992635415) (lf 136905775538359) (lf 9371927861033094037534) (lf 30239992635415)) (node (lf 14362935495) (lf 3547567) (lf 141301337702426) (lf 14362935495))) (node (node (lf 81605370723237347941498886) (lf 1126020867820241098) (lf 3539321) (lf 7382827044)) (node (lf 57727112241161) (lf 132507057873101) (lf 8043564128240474112028) (lf 57727112241161)) (node (lf 4094124059) (lf 69827243499579) (lf 9298140900131284402234) (lf 4094124059)) (node (lf 128657491853515) (lf 3277083) (lf 108862456250406) (lf 128657491853515))) (node (node (lf 47830836387863) (lf 8523604059) (lf 6346364587667236257808) (lf 1108015258624950310)) (node (lf 129754989985965) (lf 8523735087) (lf 8855419025868775440412) (lf 129754989985965)) (node (lf 4094009373) (lf 114852675792889672121417788) (lf 10804838412) (lf 4094009373)) (node (lf 113813078204559) (lf 3326251) (lf 10805379140) (lf 113813078204559)))) (node (node (node (lf 2617319431) (lf 1761367) (lf 3293515) (lf 1126029660020228204)) (node (lf 33537051025421) (lf 1810593) (lf 8043483061248158040088) (lf 33537051025421)) (node (lf 133602945179827) (lf 139104664576213) (lf 8043618172535514284062) (lf 133602945179827)) (node (lf 1564849) (lf 2105585) (lf 1107974028549603342) (lf 1564849))) (node (node (lf 5033385995) (lf 16711885015) (lf 3514795) (lf 78072708399118)) (node (lf 1319069) (lf 974919) (lf 8043492070646436053020) (lf 1319069)) (node (lf 9076653869361651925142) (lf 140204310421719) (lf 8043618180232095678508) (lf 9076653869361651925142)) (node (lf 40136939708425) (lf 3244303) (lf 137449758998554) (lf 40136939708425))) (node (node (lf 113261375783055) (lf 8389369947) (lf 3342715) (lf 7382532134)) (node (lf 12349472937) (lf 139104396091597) (lf 7379535384781250838556) (lf 12349472937)) (node (lf 8254873651) (lf 140204713140459) (lf 137449759055994) (lf 8254873651)) (node (lf 59928551710789) (lf 3473693) (lf 17247830054) (lf 59928551710789))) (node (node (lf 100066162573463) (lf 14967070935) (lf 6862891436130552741904) (lf 1062947375842918450)) (node (lf 7449468967) (lf 111225898279994892218925104) (lf 6862945487022662680606) (lf 7449468967)) (node (lf 4228341815) (lf 9445872513899808129212) (lf 111061479538700) (lf 4228341815)) (node (lf 5436416017) (lf 3326259) (lf 137449758998596) (lf 5436416017)))) (node (node (node (lf 2617434119) (lf 135804116164807) (lf 3539277) (lf 7382286344)) (node (lf 34636696870935) (lf 1925349) (lf 7527046284777389129752) (lf 34636696870935)) (node (lf 133053390700723) (lf 139104664461525) (lf 9371783745845017919518) (lf 133053390700723)) (node (lf 1450145) (lf 3260675) (lf 88520753266710) (lf 1450145))) (node (node (lf 42334217707533) (lf 52232909905947) (lf 3482023) (lf 6979633178)) (node (lf 160532187643941) (lf 66528037642313) (lf 9371657643955939688476) (lf 160532187643941)) (node (lf 3825541145) (lf 113643749955257345633878072) (lf 8043618185729653817398) (lf 3825541145)) (node (lf 118761216090310) (lf 3457297) (lf 108862456250404) (lf 118761216090310))) (node (node (lf 82209907429036952849072140) (lf 8389369933) (lf 3506557) (lf 111058056986662)) (node (lf 163831125229578) (lf 139104127590573) (lf 9150422815860589019164) (lf 163831125229578)) (node (lf 1126004373065261234) (lf 9298289549712696230074) (lf 10804838408) (lf 1126004373065261234)) (node (lf 59928551661581) (lf 3227941) (lf 135250735710246) (lf 59928551661581))) (node (node (lf 10330573028833030774806) (lf 778329) (lf 6346391609265000529936) (lf 134148204068932)) (node (lf 12752126127) (lf 16846332147) (lf 7527046288075924013086) (lf 12752126127)) (node (lf 4228309023) (lf 115457138711704186097745982) (lf 10805428236) (lf 4228309023)) (node (lf 185823237144659) (lf 3375425) (lf 108862456578118) (lf 185823237144659)))) (node (node (node (lf 40133852274697) (lf 5973401685) (lf 3277139) (lf 129749620146188)) (node (lf 86441664369572614550765582) (lf 16443613413) (lf 6420178592157042720796) (lf 86441664369572614550765582)) (node (lf 16443154611) (lf 2023543) (lf 8043744273325080887326) (lf 16443154611)) (node (lf 178126521466949) (lf 3350935) (lf 10805084186) (lf 178126521466949))) (node (node (lf 25840603766799) (lf 138003407855819) (lf 3408249) (lf 134148204068890)) (node (lf 3154436103) (lf 16846250187) (lf 7527046286976412385308) (lf 3154436103)) (node (lf 12416622761) (lf 2056315) (lf 8043735281518988918842) (lf 12416622761)) (node (lf 1486237360156401674) (lf 3408153) (lf 129753177489444) (lf 1486237360156401674))) (node (node (lf 116560313417880) (lf 14832853197) (lf 3408255) (lf 7382827046)) (node (lf 7315234853) (lf 9298240007367613317292) (lf 8043699236229295472668) (lf 7315234853)) (node (lf 4094124061) (lf 68727329366109) (lf 88520215609356) (lf 4094124061)) (node (lf 129757137731789) (lf 3162411) (lf 909824992068845618) (lf 129757137731789))) (node (node (lf 50029859676187) (lf 1056857) (lf 6420223621556246741008) (lf 1062960569982451786)) (node (lf 11879702697) (lf 16577880275) (lf 6862999530218191224862) (lf 11879702697)) (node (lf 8523341855) (lf 1153061708849987774) (lf 88520215789582) (lf 8523341855)) (node (lf 133055538430163) (lf 3506497) (lf 1062960573539254346) (lf 133055538430163))))) (node (node (node (node (lf 17314168838) (lf 12544308438262711230532) (lf 3342661) (lf 1108000967859552338)) (node (lf 10404368998033204142090) (lf 1827025) (lf 6346382606463792283672) (lf 10404368998033204142090)) (node (lf 168228903354419) (lf 2007157) (lf 7600896314765679738910) (lf 168228903354419)) (node (lf 466993) (lf 2105599) (lf 88520216346638) (lf 466993))) (node (node (lf 1812062219) (lf 8120901657) (lf 3408225) (lf 78072305205262)) (node (lf 270361) (lf 974959) (lf 7600770212876601507868) (lf 270361)) (node (lf 93696104730989123407855638) (lf 140204444672215) (lf 8043618178033072422952) (lf 93696104730989123407855638)) (node (lf 14362984647) (lf 3178765) (lf 10805379098) (lf 14362984647))) (node (node (lf 81605370723245044522893318) (lf 1126021967331868874) (lf 3187075) (lf 134148204068900)) (node (lf 57727112224777) (lf 132507057873069) (lf 8043591149838238384156) (lf 57727112224777)) (node (lf 67624059232283) (lf 1702428837122097210) (lf 9371927876426256826426) (lf 67624059232283)) (node (lf 128657491869899) (lf 3293467) (lf 111061479538726) (lf 128657491869899))) (node (node (lf 30238650327047) (lf 6376087583) (lf 7526956208386795044880) (lf 134148204118054)) (node (lf 129754989985965) (lf 62129856946281) (lf 9150566931048665137180) (lf 129754989985965)) (node (lf 8389107757) (lf 114852675792886373586534460) (lf 97867339808780) (lf 8389107757)) (node (lf 999913480378728646) (lf 3457327) (lf 129753177489476) (lf 999913480378728646)))) (node (node (node (lf 4764803079) (lf 48934106587159) (lf 3342667) (lf 137449758998638)) (node (lf 51129237069837) (lf 1777825) (lf 6862900447727854010392) (lf 51129237069837)) (node (lf 133603213631667) (lf 139104933028053) (lf 8855274911780210950174) (lf 133603213631667)) (node (lf 1564833) (lf 3162371) (lf 88520753217558) (lf 1564833))) (node (node (lf 614411) (lf 14564368585) (lf 3539297) (lf 1098956382189453326)) (node (lf 1319065) (lf 974887) (lf 8855148809891132719132) (lf 1319065)) (node (lf 3825655833) (lf 140204310192311) (lf 9298140892434703007788) (lf 3825655833)) (node (lf 57729259986953) (lf 3375377) (lf 10804838436) (lf 57729259986953))) (node (node (lf 927837191354318991) (lf 6241869853) (lf 3375485) (lf 108858631045158)) (node (lf 3959808045) (lf 139104396091565) (lf 7822257242551085383708) (lf 3959808045)) (node (lf 67623924949019) (lf 9372081034555501134042) (lf 10804625416) (lf 67623924949019)) (node (lf 42336231399437) (lf 3490077) (lf 10805428262) (lf 42336231399437))) (node (node (lf 117658348617879) (lf 14967070927) (lf 7895909104260166680592) (lf 1098976173398753330)) (node (lf 7449468943) (lf 140753663295664) (lf 8043537107742221467678) (lf 7449468943)) (node (lf 4228341807) (lf 9445872510601273245884) (lf 115459526115340) (lf 4228341807)) (node (lf 7583965201) (lf 3391797) (lf 945864784204152902) (lf 7583965201)))) (node (node (node (lf 4764917767) (lf 118211661586583) (lf 3457359) (lf 129749620686856)) (node (lf 52228882915351) (lf 1990885) (lf 7527109335172172431384) (lf 52228882915351)) (node (lf 1482805) (lf 139104664461493) (lf 8043681222930297585694) (lf 1482805)) (node (lf 9445588753034933305504) (lf 3293443) (lf 10804822042) (lf 9445588753034933305504))) (node (node (lf 42334217805837) (lf 52232909840411) (lf 3506545) (lf 7382286362)) (node (lf 160532187676709) (lf 66528037642281) (lf 8043537106642709839900) (lf 160532187676709)) (node (lf 8120639513) (lf 9445854497302812229816) (lf 8043681238323460374586) (lf 8120639513)) (node (lf 14497218761) (lf 3490065) (lf 111061479538724) (lf 14497218761))) (node (node (lf 82209907429036952849072136) (lf 6241755165) (lf 3539325) (lf 115455700910118)) (node (lf 1417261) (lf 139104127393965) (lf 9297996768450533867548) (lf 1417261)) (node (lf 137451705696443) (lf 9372076526007534436538) (lf 10805084168) (lf 137451705696443)) (node (lf 100344827939109294114947084) (lf 3260709) (lf 137449758998566) (lf 100344827939109294114947084))) (node (node (lf 84628054252200188107210760) (lf 778321) (lf 6862900443329807499280) (lf 1062958370959196230)) (node (lf 104465417232526) (lf 16443662547) (lf 8043555122140730982430) (lf 104465417232526)) (node (lf 8523341879) (lf 115457138711701987074490430) (lf 134151224066060) (lf 8523341879)) (node (lf 185823505580115) (lf 3408193) (lf 1107994370789785670) (lf 185823505580115)))) (node (node (node (lf 1006739467) (lf 5973401625) (lf 3293523) (lf 7382286348)) (node (lf 999903581619609750) (lf 909417) (lf 6641539521041959993372) (lf 999903581619609750)) (node (lf 1098981675520925874) (lf 8523817079) (lf 8855419026968287068190) (lf 1098981675520925874)) (node (lf 1630279) (lf 3449251) (lf 108862456250394) (lf 1630279))) (node (node (lf 43432789811215) (lf 999920078253867210) (lf 3424633) (lf 6979633188)) (node (lf 10846928735012546469894) (lf 1941613) (lf 8043555121041219354652) (lf 10846928735012546469894)) (node (lf 16711622837) (lf 69827377979483) (lf 8043744288718243676218) (lf 16711622837)) (node (lf 1486237360290619402) (lf 3424537) (lf 134151224066084) (lf 1486237360290619402))) (node (node (lf 1237015) (lf 14832804045) (lf 3506559) (lf 134148204068902)) (node (lf 7315234829) (lf 8523751535) (lf 8043708243428550230044) (lf 7315234829)) (node (lf 8389107771) (lf 114852675792889672658419804) (lf 88520752545804) (lf 8389107771)) (node (lf 1695823) (lf 3244331) (lf 1125997774183022642) (lf 1695823))) (node (node (lf 50029725442059) (lf 729121) (lf 6420241635954756255760) (lf 111058057232458)) (node (lf 11879702673) (lf 16577880243) (lf 8043591150937750011934) (lf 11879702673)) (node (lf 12819226783) (lf 1056895) (lf 88520215805966) (lf 12819226783)) (node (lf 133055538446547) (lf 3522881) (lf 111061479833674) (lf 133055538446547))))) (node (node (node (node (lf 1006706695) (lf 16443416787) (lf 3162443) (lf 17247879272)) (node (lf 10404369013426366930954) (lf 1826977) (lf 6862891440528599253016) (lf 10404369013426366930954)) (node (lf 168229171789875) (lf 68727597867093) (lf 7822257243650597011486) (lf 168229171789875)) (node (lf 1056825) (lf 2105597) (lf 1062938032275816462) (lf 1056825))) (node (node (lf 122891) (lf 14564384981) (lf 3440993) (lf 78072707858446)) (node (lf 270353) (lf 909383) (lf 7822131141761518780444) (lf 270353)) (node (lf 135801968418967) (lf 140204444672183) (lf 7527055302971760164908) (lf 135801968418967)) (node (lf 1646665) (lf 3293453) (lf 10805428250) (lf 1646665))) (node (node (lf 95668115996815) (lf 6241869909) (lf 3219847) (lf 97863917256742)) (node (lf 12349472937) (lf 139104127639725) (lf 6863008536317934354460) (lf 12349472937)) (node (lf 4228341787) (lf 1702429936633724986) (lf 10805583884) (lf 4228341787)) (node (lf 1679437) (lf 3391773) (lf 115459526115366) (lf 1679437))) (node (node (lf 10256632915856673923078) (lf 8523604055) (lf 8043465042451602014224) (lf 135247849963558)) (node (lf 1433647) (lf 111225898279995991998988336) (lf 9298140883638609985564) (lf 1433647)) (node (lf 8389107741) (lf 139105067245805) (lf 10805084172) (lf 8389107741)) (node (lf 999913480378728590) (lf 3277107) (lf 10805428292) (lf 999913480378728590)))) (node (node (node (lf 1543626759) (lf 52232641470487) (lf 3391821) (lf 97859890626568)) (node (lf 10478164998020239958028) (lf 1712289) (lf 8043492068447412797464) (lf 10478164998020239958028)) (node (lf 133053122248883) (lf 139104933028021) (lf 9150422816960100646942) (lf 133053122248883)) (node (lf 1548449) (lf 3195139) (lf 141297311350806) (lf 1548449))) (node (node (lf 24740957921293) (lf 1794139) (lf 3285391) (lf 82470351716374)) (node (lf 1319057) (lf 581671) (lf 9150296715071022415900) (lf 1319057)) (node (lf 3825639449) (lf 113643749955258445950812216) (lf 8043618181331607306286) (lf 3825639449)) (node (lf 57729259970569) (lf 3408145) (lf 97867339808804) (lf 57729259970569))) (node (node (lf 113261375897743) (lf 8389369941) (lf 3391869) (lf 108859033698342)) (node (lf 163830319906826) (lf 132507057627309) (lf 8043618171436002656284) (lf 163830319906826)) (node (lf 8254873627) (lf 9372081034555501002938) (lf 88520215609352) (lf 8254873627)) (node (lf 51132458688525) (lf 3490079) (lf 17247879206) (lf 51132458688525))) (node (node (lf 963870386419859607) (lf 14967038111) (lf 8043483056850111528976) (lf 129749620686916)) (node (lf 91277957943850287122137102) (lf 1153054011597390000) (lf 6420241643651337650206) (lf 91277957943850287122137102)) (node (lf 4228341791) (lf 115457138711704186634747966) (lf 141301337702412) (lf 4228341791)) (node (lf 14027448521) (lf 3359031) (lf 108862456528966) (lf 14027448521)))) (node (node (node (lf 13745036271623) (lf 135804116164759) (lf 3162451) (lf 134148204068872)) (node (lf 34636696870927) (lf 1990891) (lf 8043618169236979400728) (lf 34636696870927)) (node (lf 64324987412517) (lf 139104664330421) (lf 8043699237328807100446) (lf 64324987412517)) (node (lf 178125984563269) (lf 3318163) (lf 10804838426) (lf 178125984563269))) (node (node (lf 9887797121270329483274) (lf 67626072694859) (lf 3539313) (lf 129749620686874)) (node (lf 3154452519) (lf 16846266603) (lf 6420241642551826022428) (lf 3154452519)) (node (lf 12416639145) (lf 1153058410315055288) (lf 8043699252721969889338) (lf 12416639145)) (node (lf 1663051) (lf 3211543) (lf 115459526115364) (lf 1663051))) (node (node (lf 82209907429036952849055752) (lf 8389369885) (lf 3359103) (lf 115456103563302)) (node (lf 3288702989) (lf 9298240007368015970476) (lf 9371783744745506291740) (lf 3288702989)) (node (lf 4094124085) (lf 2072701) (lf 108862456250376) (lf 4094124085)) (node (lf 120960239378634) (lf 3309861) (lf 97867339956274) (lf 120960239378634))) (node (node (lf 10330573028833030774792) (lf 761945) (lf 7526983229984559317008) (lf 108859033976902)) (node (lf 3288702993) (lf 16443662515) (lf 6862972508620426952734) (lf 3288702993)) (node (lf 4228243487) (lf 9445881521099733975230) (lf 137449758998540) (lf 4228243487)) (node (lf 185823505596499) (lf 3440961) (lf 945866983227408458) (lf 185823505596499)))) (node (node (node (lf 1812045835) (lf 8120901717) (lf 3391829) (lf 129749620686860)) (node (lf 1318945) (lf 974953) (lf 6862900449926877265948) (lf 1318945)) (node (lf 1499191) (lf 69827109511255) (lf 9150566932148176764958) (lf 1499191)) (node (lf 118211393167559) (lf 3482023) (lf 111061479538714) (lf 118211393167559))) (node (node (lf 81604190059559036492267526) (lf 1126021967399051474) (lf 3449251) (lf 7382286372)) (node (lf 22542605918217) (lf 68727060930637) (lf 9297933718055750565916) (lf 22542605918217)) (node (lf 16711622825) (lf 69827377979451) (lf 8855419042361449857082) (lf 16711622825)) (node (lf 119860593524939) (lf 3490073) (lf 137449758998564) (lf 119860593524939))) (node (node (lf 17044108140551) (lf 6376087639) (lf 3539327) (lf 135247849914406)) (node (lf 59926403915789) (lf 69826572574799) (lf 8043735265026314502172) (lf 59926403915789)) (node (lf 4094074909) (lf 114852675792889672658419772) (lf 10804740108) (lf 4094074909)) (node (lf 61028197556239) (lf 3260715) (lf 108862456250436) (lf 61028197556239))) (node (node (lf 50031738724379) (lf 1056849) (lf 6862963493724590800912) (lf 1098989367538286666)) (node (lf 16174686381) (lf 16846315731) (lf 6863008537417445982238) (lf 16174686381)) (node (lf 516153) (lf 1056893) (lf 801729253887852558) (lf 516153)) (node (lf 1744981) (lf 3547567) (lf 1098989370558283850) (lf 1744981))))) (node (node (node (node (lf 1543577607) (lf 1098999269854716114) (lf 3244363) (lf 137449758998632)) (node (lf 10404369013426501148682) (lf 1810641) (lf 7526974227183351070744) (lf 10404369013426501148682)) (node (lf 168229171806259) (lf 68727597867061) (lf 7896044219945569435678) (lf 168229171806259)) (node (lf 96718788214909369626001440) (lf 2105593) (lf 88520216395790) (lf 96718788214909369626001440))) (node (node (lf 221195) (lf 14564384969) (lf 3490145) (lf 1062927584633618446)) (node (lf 1319071) (lf 909351) (lf 7895918118056491204636) (lf 1319071)) (node (lf 1107989974287311026) (lf 136905775308983) (lf 7527109346167288709164) (lf 1107989974287311026)) (node (lf 57729259987013) (lf 3211535) (lf 134151224066074) (lf 57729259987013))) (node (node (lf 113260302041231) (lf 6241869901) (lf 3309947) (lf 6979878950)) (node (lf 12349472937) (lf 139104396091621) (lf 8043600157037493141532) (lf 12349472937)) (node (lf 3959840795) (lf 140204713140467) (lf 10805583940) (lf 3959840795)) (node (lf 44535388921869) (lf 3440925) (lf 10805379110) (lf 44535388921869))) (node (node (lf 10256777044239291965446) (lf 8523603999) (lf 5829873768000938803216) (lf 137447141654566)) (node (lf 3154436111) (lf 111225898279995991730552880) (lf 9371927859933582409756) (lf 3154436111)) (node (lf 12685058221) (lf 9445872513900345000124) (lf 108862456250380) (lf 12685058221)) (node (lf 5436448785) (lf 3309875) (lf 134151224066116) (lf 5436448785)))) (node (node (node (lf 2617368583) (lf 47834326425623) (lf 3457357) (lf 6979633160)) (node (lf 17044242358287) (lf 9445732885817342951584) (lf 6862963498122637312024) (lf 17044242358287)) (node (lf 133053390684339) (lf 136905641074869) (lf 9297996769550045495326) (lf 133053390684339)) (node (lf 1515681) (lf 3227907) (lf 1062938032812687382) (lf 1515681))) (node (node (lf 42333143965709) (lf 51133398212635) (lf 3457393) (lf 97859890626586)) (node (lf 160531650773029) (lf 8121098345) (lf 9297870667660967264284) (lf 160531650773029)) (node (lf 8120639541) (lf 113643749955258445145505848) (lf 8043618184630142189620) (lf 8120639541)) (node (lf 118761216090310) (lf 3440913) (lf 10805084196) (lf 118761216090310))) (node (node (lf 9346855575561) (lf 6241820701) (lf 3416479) (lf 111057654333478)) (node (lf 163831125213194) (lf 139104127590605) (lf 8855274910680699322396) (lf 163831125213194)) (node (lf 104466222637234) (lf 9372081034554964132026) (lf 10804822024) (lf 104466222637234)) (node (lf 59928551710733) (lf 3178789) (lf 134151224066086) (lf 59928551710733))) (node (node (lf 117659959279767) (lf 778333) (lf 9150287701274697891856) (lf 7382827076)) (node (lf 104465417232526) (lf 16577896691) (lf 6862963501421172195358) (lf 104465417232526)) (node (lf 8523341883) (lf 115457138711704186634616894) (lf 10805379084) (lf 8523341883)) (node (lf 14027432137) (lf 3350935) (lf 1062958374515998790) (lf 14027432137)))) (node (node (node (lf 22541666230281) (lf 135804116066455) (lf 3227987) (lf 6979633164)) (node (lf 52231030431771) (lf 16242262244) (lf 6346391615862070296604) (lf 52231030431771)) (node (lf 11363716799950966136882) (lf 9298262528114529304756) (lf 8043735266125826129950) (lf 11363716799950966136882)) (node (lf 178126521434181) (lf 3326211) (lf 97867339808794) (lf 178126521434181))) (node (node (lf 1171471) (lf 50033349713947) (lf 3252619) (lf 7382827034)) (node (lf 2751782919) (lf 15906726091) (lf 6862963500321660567580) (lf 2751782919)) (node (lf 16711622839) (lf 1153058410180837560) (lf 8043708259921224646714) (lf 16711622839)) (node (lf 1486230763086635018) (lf 3277079) (lf 10805379108) (lf 1486230763086635018))) (node (node (lf 114361021759633) (lf 14832853205) (lf 3383707) (lf 129749620686886)) (node (lf 3020201997) (lf 9298226494919463764140) (lf 8043681221830785957916) (lf 3020201997)) (node (lf 4094124077) (lf 68727732084797) (lf 10805379080) (lf 4094124077)) (node (lf 1062970472298815690) (lf 3211559) (lf 891810593559330866) (lf 1062970472298815690))) (node (node (lf 32437673631771) (lf 761937) (lf 8043492064049366286352) (lf 1098987168515031110)) (node (lf 7583703057) (lf 16846348531) (lf 8043564129339985739806) (lf 7583703057)) (node (lf 8523341871) (lf 1153061709118423230) (lf 88520215707662) (lf 8523341871)) (node (lf 133055269994707) (lf 3473729) (lf 111061479784522) (lf 133055269994707)))) (node (node (node (lf 106507) (lf 5973385241) (lf 3318163) (lf 7382827020)) (node (lf 270367) (lf 860231) (lf 7379409283991684235292) (lf 270367)) (node (lf 31339772796951) (lf 140204444672243) (lf 9298140884738121613342) (lf 31339772796951)) (node (lf 13826064583) (lf 3514795) (lf 115459526115354) (lf 13826064583))) (node (node (lf 81605370651179753903570950) (lf 1126021967399051466) (lf 3506553) (lf 129749620686884)) (node (lf 57727112241189) (lf 68727060930605) (lf 6862972507520915324956) (lf 57727112241189)) (node (lf 1531963) (lf 68727731871803) (lf 9150566947541339553850) (lf 1531963)) (node (lf 128656686547147) (lf 3522841) (lf 97867339808806) (lf 128656686547147))) (node (node (lf 30238650343447) (lf 6376087631) (lf 5756068777307456864272) (lf 137447141605414)) (node (lf 12617908397) (lf 69826572574767) (lf 8043744272225569259548) (lf 12617908397)) (node (lf 8389107765) (lf 114852675792889672658288700) (lf 10804822028) (lf 8389107765)) (node (lf 100948774286038799349235726) (lf 3309867) (lf 111061479538756) (lf 100948774286038799349235726))) (node (node (lf 32437673615371) (lf 106390194915959185433296928) (lf 8043618164838932889616) (lf 115456103743570)) (node (lf 1466419) (lf 16846315699) (lf 8043600158137004769310) (lf 1466419)) (node (lf 499769) (lf 1056889) (lf 88520216051726) (lf 499769)) (node (lf 64327135158341) (lf 3178821) (lf 115459526295634) (lf 64327135158341))))))
set_option maxRecDepth 524288 in
private def p12458 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17ce0c780a7031602ac03486b100d51746104806a85530aa42f982ab0b810aa615682a90ba117c615385f08d7f02b405381e1008d1af630082ad054a172a35dc5dd054a1792300c5f1054e17022fdc027003e15722e6c2a70b0d16de2e182a70bf5084e05380ab0425069e0d385608b1700ac00f8568882b17ac1528600875f05941af40c1818216da173c1fd022601620d3c2ad0acd04d60d681a70aa903e607b81eb05cd01ce099822300e60ebc02940c7826a03e4063422b82660cb2112c22b044a06820f8c1f1080f10540cb432183c206fa0f9c1ff03e509a614a835305e20daa113c19f034609a411342598b9a0d7a113c22704b107d620381f4826f04dc2c5833706420d3a0f9c199082a07ca1ffc3ff032916fe15685be8d7308e40e046b785fe043a350c2b90381150e09b8336860f0c9c2a1427b84ea09e413d833d02de1a8209ec13d066d04be09783070659172610b81a284b3172412c428f8b920a3a35ac6af0a3d1ace03c84d289b3136428a80770a6912e629384b900ee13c2356c6ad097113ce24b84f300fa13ba0dbc03b007206da352c1bb03b61a940d146b1842e049a357c54100ee1392356c07909e11aae11b81f2871b10ec1c646a983fe065a081c68f0205144619d8510882f00a420b46a786320dba352c20903e91a8e0048394836f00ac0db434f85320a5a0dbc34f036d18161ca80d08b9b10041c545c98b9a172430245cd85360a842e645c9854e1722215c01b0855163600f80cc8b1704dc19a40fb81f6015a0c9c58d0b16064a350c35f08020fca34fc395019d020e1c883970105168604d804c8adb15b42b581928b3f16842cf81928d330e5406640fd81fa0bb222ac45506e11a560d2820903410d3e1a7840a8d23041c346c68f0721150e09b833287a30f441ed80ce89cf113c0cc4423884606da25bc44f032912c60dd840703e50e660668685015d0d3e1cc80cc869b04cc1fd4295869e0a541a64457879a061a227c3ff000510e607380cc886300141c9442d868e0a5a215c04f006910a606180ae882f08dc0cf81a103b608240dd8407082d109e1c7800307b60f3c067841f816604fc20f4425800e0e4a211c1a50843076c0cf43e3873e116a076c0ed07c60e1a20fc113021d105e11b81f488270a7432b40a18142109a0f4c1e909cd0ec605183b0878b02841e2440f81421a521dcc21f0771103610f854287df0df4258433186fe0cc2197c37f065d0dbe1bd836e86e30dec1b8436d86f60db2196c37f06590d761be835c80a302940284075814601d2038c0a300e101ce051807286bf0df41af436386fa0d8a1adc37d06b50d861be836085cb0e0417243cd88520f321c2c3ef07090fa61f783e88787107c1e143a5883e0e921fcc43108250fde218840e87c710c41f143c1889e10321cbc42d078109fe215827e871b109413f438b884609fa1c4c42104fd061e1fc8186870f0fdc0c340038716000a1c2c3970005027e1c6800280a702940294099813e02621c1c0a508ad096e1c08438836308ac0d8416783de096a09cc13902cd015e05680568137029c04d42eb87120baa1b5c38506d50cde1c3833686f30e0c1bc4335870e0cd2199c38706650dde1c1837686eb0e0c1ba4369870a0da21b3c38506cd0f9608383e5019d0fee0c3827f0d320fea1f8c3f1030d0ff60c383fd07f50f9620b83e48753008c1d443918722000a23ec527096e00bc23e452b8a520cf429543a9811e003402180030d1a0ea22a1c0a1026201d2273c01901ea00b402a430986120c4414b425983de096414742e787020b9a26ac38502760c3419944bd85f607ea258c16506c10236052802f04a60232179c0a102c200b4046420585e608140fc43b18266088c13f83b100e10e6e052813304460e6c02943b9849e0ee21d9c4290765115e07b81eb00a10f1612a83c508ae0d8a109c21300d5115e22883cb88520f2a226c44d09ce135404084b0889b113428880790a850ba634882e8889b01f403b8520887b0534067442f814202321dcc0a307710eee21e83ba87eb0fd40c34055814601521d7c3bb087a0eba1f6c45707d90ef621483bc878b059404643b1877610f4212439d873a0ec21dcc075011a0f1422783b885b30e7421742d585b20a4416a405580aa0e6e1d7839b077601d221cc0f703d60ba2200c44f08990806100841d08710efe20f840087430e841df441983ea000c20c842d0721058e0b1815b02ae12f20b1c4b702c6134a0d8c1ef0361109e213808c8d3b0bc414b425b84b60752176c38905d90fce1f9818688ab11540c3469b8292041a34cc3a1085510ee1cd843a884f09fc1e2844f08451076227841c873f0e7c213827e88ab0fc4222c45708a90ed622283b487d7113c1f54697856a0b5a0b3c1670235105e21683dc880f101c20b4437886e0ea21b9c37b06e51a561be8255030e02341f98693889e0f12348c187085e10c41fb43b7885a0eda1c7c38f00050f8601280e701a10e661cc83e0872b0f7c1c9c003072a0e4a1d3c445074d101e21b84068d0b0f3c1ec441587fe1052221c0030d0a02ca20dc41f08350f3e22183ce820b045408243a388860e8a347c42d07c91a3621b838e8d1700ac0dc46898d120652204c41f08111a2620283ff88860ffa343c0030d0b0f3c221838a8d07009c06843db886e0f6a1ebc44507ad) (ReplayFast.packedGroup 6 0x11a40f58289031a048c1b5830306d209a415c84850266088c157809d0bee0cc4117838c824702a406380790d96133c03680fd01c30a54304860b05c6181a036c0a9018e01e4146819100da0bb4267406d818e01e414280a903160de41bb831900da1344070824909a60d2409c40e1818e12141118133015a02a403c846903d603dc1c0812304c602740c6828903220fec1cf843f065a0c0c1b580e102c501b60c580a900f212140c780a7031a0644055816b06461314036805f0b1e16441718192827302a40c682890492091426984cb06120daa091c0a9018e01e40ba82bf097d031e091828d032214ec0558123092a04e429f8223026605a405484cd015a11fc0538509013a06340c880f703d6031c045816101c214a2063c0ab092a02b423f80a70a120254048817502e201cc2968531012f005c06385228117025c0f580f707f6061c04583b3077a0e0c0478070812f03dc04b413d81ee088c0998165027a025e04b8093030e0ef4038413d82ca09540f580f7044604cc1fd8091076104e60b481230156125405480ad08fe029c28480fd05160c6c09c8131025604b429185310a5e1b2c0b5853d089a07ac133813d0156125405484cd014e142404e8303061e0c3429c86af049e087c12c416982460a340c883810a7504e6091832f063604e4055849501521334056847f014e142407e828b031e02740c383f3077a10041388523002e103429c8169066d09c6091832f063604e4056847f01fa1b2c13881eb0a790cbe0538509015205e40b8844d02d614c218dc0a9024613340538509031a0a240ae81650a5e0dd435742718156125405484cd014e1424145809d030e0fcc1de8401027a05a429c824f043e0fec049807084430ef4110835882d30c0c18586af04aa0d7a09cc0ad08fe03dc365853c824703f405680a7013a02a41b9812300ee056423b813904e209e413a821f0436088c28b85190a3a05a4191844d065e0db41fe80f706350db614580a7026204b427584fb061e04f2197c28b031e029c22e845306de0c64199830306160db2191c28503160c8c1bc4169814e02a40b4816f09fe05ac2264139814e048c03b80ad08ee0dcc07e809d01520634144832f027205f40958133025a13fc28e84fb0d96146c0f5816b089a0c9418c83270a3209941b7845b073e0f8c1bac30d06d50c96145818f066905ae142818b064a0de209cc12300ee029c09c816b09ee0afe0c8818b01e104e60918077015a029c23b828d032204e407b82be86db0d7c28f4139813a048c03b832f02b20fd41dd8373027201d2101c075011a080c00a84b686b3006403a432f814e0e0418dc6cb0a350afe176851a8273048c053807706e602b423b80190a260a2c14681b2824702a40c682890156048c272836b02720876186830b00b104e6144818d0152048c272836906d60bc405384a902da0dcc146819109c60bb42708139069208740aa84c306260a5a10ec0a9015a11b407b822302660dfc181809d07fa11041578330827302a4056846d03220a341b984e302660bb427080f706fe029c254816d01fa0274226826702820ff422e812f86360dba091c0a7015212a40b6837302b6048c27183550266088c097829506fa02a4056846d050a0274146819103160bb427080f707fa110409c832f06320de209cc0a903220a3417682af09c104be1be80a9015a11b405384a901fa0a1404e828d0322062c304812f06ea1134133813905da138407b82e308a904e605380a90952099c1be80ad08da027436584e101ee07ac1fe83fb08820d64198412f863203f4304837d015202b4236828b014e0274146828903220bb430384e105c603dc15982bf07fa12cc25d845d08820db4196821d025e113418184dd098604e410382fb02220cac25e412382b60df41aa80a7015212a40b680ad08da0dcc07e828b031e0274146819102460a54226860905da0cd419b860709c20c6418182e301ee0db422c845d08020ff41af812d049a130c1f6c30f09b9048e142818b06f2056c1be80a7015212a40b680ad08da0dcc04e828d03220c6419284c700be04ac17684e101ee051c1f883ed024503f6142818b06720ddc07e452b815a029c23980f70a15134605380a90a1a01e4268448b814e02a43594485814e02a4055848500f2122a246c4e300ee14721f1c07704aa147a1b9c0a7015202ac2468077091108661bf813304460e3419740fd8512063419c8369015a029c054828d089a1b1c19d847f0d92086407a80f70a5603f429e421981521334144818d06720da42a0825502ca029c284826702f20dec04e828d032208641fe845d06e60c641f1853b85da14f21f1c09d01561254056847f0516063c0f583fb04460cd429f4219814e1424133817901561254056847f06f60a2c0c7809d025604cc09685310a7e14bc365853d03d60cd409d8319064e14e41b9853b04320f8a365c28d03220bb2364c0a701521134144818d06720da4363833b051a064417682db0a79115e02f812b08ae0262363c0a701520d0419e86b48677029c054833b0d671acc28746c5833e068c0d2820903e119d606b80ae88730a9c15682a10ce90c160128438843b0874182832c827704ec18783368d87009c1c241a1834207b40d1434f8d0a02ca177c2ef069d0d4e17b82b506a51b0615a82f106ca0d42358c0f10089)) (q (ReplayFast.packedGroup 6 0x3841f784510796023202ac0a7018e014403b837300da0aec0548055025604cc09684ff03c613ec0b5844d00e207d41f186c707de112c222808904ca1464193832481130dbc18c832480e301b4145818d05121354186835306cd015605680a7018e014403b847702b20dcc145809d051a061c11081b30a250146055849500a2078c111837f00e20154056847f014e1424063809d040214f407b81eb01160254048817502e201cc296809703ad0146145818f066e031c197807100a20154056847f01561254053850900da0aec04e80a90d8203f4226837b040214f407b808b07fa09d410f84530a720d8c185854080e3014402a80ad08fe02ac24a80a70a12031c03682bb013a02a40c2812b026604b40eb81e30a5e05ac226826700e20c3418781f50a72095410f8363078a1144016802f073e14a426c81eb059a14f2038c0ab092a04cc0f1812b03ae0a2c2a1405181561254145830300a204ac09981d70a86078a028c0ad08fe014429480f500aa02ac24a80c7013a01c413c827504460bcc0f183cb065e061a038c0ad08fe014429480ab092a0a2c14681e9036614ca028c30300aa02b423f80ab092a029c28480c700da0a2c0c7813b03ea0df412a8051030603dc29e8337059a078c29a822303ce00bc21780a1078e024c1dd807080a304ec0fa8255015a11fc053850900da0aec142828d027a14f4166853503ce00bc0ae839d07ee01440e98037007602220aec0ad08fe01b409d81f5027a14f4166853500aa0f24046413d86fa02b423f80ab092a029c28480c70516063c04e813d066e078a09dc055015a11fc03682cb05a614f429a802f04a604ec1e4842e827702b423f81eb01ee01b415d8285051a0e741fb82d90706074c172803703ba02260da81e50a6d0156063806d02fe06040b0808902ba0594294852f0a820b2c29e822f015a11fc0f580ab092a0a2c02a821f044614e409d81e2845f02b423f80ab092a063c0c880170192148a10ec0f703d60ba210dc1e7005e0e2c1e081d282f3031c117806d0d820c0c15d80a7015202ac07e844d043a029c054849d02f2098c145818f09160cec124821b06b508be03686c10606031c15d828b031e029c054807d010203f4226834104c205bc0a584af02b60d7410dc44b088a08661b783190669052e05580a90439045e05380a9018e01b436080fd089a12a40b68373060602740a186c702960c34261812d07e60fac08b4203814e02a427080770a350806146819105d5078e06381e30a7d07d606380a701521ad20f1c0a7015212320ebc0c7014e02a429884fd00f213120b9c0a7015601aa0b4c2b5059e10b20afc223069904e61ca858c824702b4053807a81fb0a140c5837681f307d40dc40e181c20cfc19e852081c31444284406d80da031e2d1829b0b4901ee072804480db02a4063806d0102029c03e86cb095603f40c6828901f20dac07080a9018e01b404080a700fa0a240c6836b095e056c124807b015a119c36584ab03d60e0407e8285013a0a340c5837906ee048c17b835107160ae42008361057a075c25041238152029c05584810436088c2538323095903e603d80a9018e01b404080ad014e01f423386cb095607ac07b83810156120407e809d060603e4257824902b60d7c228839f043e086c11184a5094e12b4187832309361134096827a81f301ec05480c700da020405680a700fa119c36584ab03d603dc1c080ab090202740c6828906d20bc407c830d062a0c4c25684a5052e04cc111824506920e7c226816f0282061a07cc289031a0da403d80a9018e01b404080ad014e01f423386cb095603dc1c080ab090203f404e828d0322062c24d8155025a03e4226826902de0ae40c383fd076611741b882df093203cc01b838303ae038c250803109e503e60548289031a0da405583490612016203dc0c700da020405480a700fa02ac142818d0512062c12e8261046608c412f84a7089a128c1bc83770652057c15c829706a20dac188831300b101b605680a7051a0644036847302720a340c882ed018e121403d84d10446027405380a900da1274125812302d21134130839f086602b4239850b02e60b6c07c4173814e01b4063807b09a20abc2854169818e121403d84d1014e02a4036849d04960a1404e828d0322062c0b482ed06f2142c18c82af043101d61d0807482d3031c03d84d1014e02a4036849d0496121412e82330462097c28385030446029c142818d0512062c1bc837706320ca40af82b906a20a5c1b58303062208ac100850482bf0a1414681e3042217d203dc123014e01b406380a902d2057c03d825d04c2141c191844c8247029c036828d03220e04091415f814e01b4054849d018e1214145818f043e086c282850706461134365852b04060cd419b813b064e0c2c27c84fd0916057c0968173081d080e05380ad08e602a424e828d051200bc0ec850082d3029c0568473051a064409cc1eb024501ee06380a7015201b424e824b013a0e7c1c5827f08a21a4c20e83a100f5048e176850a80f7031c05380a900da127403d824b090a03f4145818f02460c0c19b4123814e02b423980a9093a063414483af0a1e0dac185830d0a0a13e4096815d06b2080a036c0c70152063414480ab02460dac036821d09a101b605480c700f21b2c2678263014e01b4226837b015a) (ReplayFast.packedGroup 6 0x6b40cb401984860a041204015850a029c054818b00da031c01c844d002a0ddc1bc82b50115005605380a9018e00e422680150032020403e806d007600dc119827304de01440558481026602b4233837f0576027407e82b5068e05a414b84a105a213cc01881d308220514029403b867203f201bc0c70032051405380a9018e00e42268051002a006403e80ab01021204111837f00da0a140c5803b00aa13cc0ab80370492091c25784a102d20dda01bc4530576029c04e80a904fe0d8401b84ae80ab02a405680a708ce027402a827f03ce07ac25082cd0955015605380a900a900ee02880c7002a006403e80a7015602a40408481026602b4233837f00da027402984f3007601561248247095e0b4c250403b818e02a405380150032020404e805106fe01f4056846701561204099805309e600e4226806d050a062c01d84af058a0b44216837680a7055c07a83fc807701440638015003201f405380ab015202042408133044602b4233837f00da0aec04e815b06c20ff422880f701ea0e7c25584f303ce0b34250403980a2031c00a801900fa029c05580a9010212040998223015a119c1bf806d057602741a0826102de00e4257824902b60d842288453073e0ff40f381eb01ea128425582cd09e500e600c816f002a09841a08051018e01f405380ab015202042408133015a119c1bf806d05760a2c04e828d0072091c25082c905a612ac27980f702ae08741fe82b108ba127c1b8836f05ba0c740d784a3033a129a01cc06d018e005400c807d010200dc0b782610682014405380ab01521204111837f013a0e24222812e806f02a405680a708ce079c0f584a1059212aa00cc015018e014c03c84850032031c00a805300f202a405684690402133c028848500aa00dc01c803b097d015605680a908d207ac07b839a803302b4054846905160a3400c81b30991014e053805509d2014400a80c700da121405380ad08e6005c0998223057601d421a80530402142a029c2b304b5014600a80c70516063c053805100f201f42868337002a031c028807900fa0a340c8805305d614aa029c30300a2031c00a807d00f2029c286814b09160594125806d05760d8c225844501521b0407e844d06760984145818f00a605f410c405386060144063801500fa01e4053850d0296122c0b2824b00da0aec1b1845301521b0407e844d06f6029c04e819103160ff40bb80f109e9014600a80c70516063c0288179066d014605380a909a20204256401580a2005406380a9099a02b423680f70402080a00ac0a70152014404a8014807706440c580f2802b00540548051099a031c05384a902da02ac244809d031a0a2401d833902860d9c18180fd089a0dec08b81e3044604cc1fa843b00a500ee05580a900a21224056846d0076005c2598055831e0644064405384560a74198403b802a02240548051099a029c254816d015a11b4036828b031e027402983b300aa016c0f183330076135436084c30a9205540c3405b815202b4028846d0112014c1d98015099a029c254816d01561224036818f013a062c1bf813300e6061c02d805f02ae055426384bb098604a416282d102120a5a02ac0a9015a0144236808900a60eac22283b3099a029c254816d01561224063831900aa078c039805f00c2024c26384df06de0cac2264055802a02a402884cd014e12a40b6806d013a00ec02a818702ae055425d84c3058a0b44038831f052d01560548051099a031c03680a707020dec2a48203089a0ad41a382c7052d00ee05580a900a21224095812d098e130c0b58070802b02240548051099a031c05384a900fe05b4056846d03ea0234137825100aa00ec2268295012e005402983ab013211143534015815602a424480ad08da006400a84b70bd1026602a80a900a213340fa815b06fa029c254816d0156122403682bb0516063c04e83ad076610040c3835d02660c0c19981e2812f029c0548051012b12a4056809508d900ee05480a700a212a4056846d0076025601c82bf098100ee02880a90076136c0fa808d049a137405380c704a2136413784cd02b60df404484a902da02ac24480ad08da027422b84c702d6078c0998387030e0e741e680530132006403084d709be06740d8403b815201440fa808d049a137405380c704a2136413784cd02b60df404484a902da02ac24480ad08da027401d8457098e05ac0f18133070e0e741fc80530032135c0b381b1036a066c0ef408d83ea023402ac339050a062c05380a9018e07d40288055099902360548051099a056c1be8089014e12a40b680ab0912031c03682bb0516063c04e836108961144229844507fa04ac099812d098e078c261816b089a099c1b7839f0632087c1f68332811302a402884cd014e12a40b680ab091202b423680c700da0aec145809d04fa09dc0f381eb09b2080c16682c1059207d40b1808906c2114c1fe812b0266131c09b81e28113031c14280a70152062c19c8055867a0ddc2264051818e0144044808d028a0152046c0ad014e031c028807708ee01b41c0837d0406147c1648515005e1512044c0ad014e031c028807708ee01b414280a9031603d407b84f304060b0c165808906ee0de4045c2f706a1022605680a7018e014403b847701ee080c03680a901ea13cc166851505960f8c0fa81590576))) (q (q (ReplayFast.packedGroup 6 0x1ee2c380e70b95017e0228023015a029c03d86bf003e03441ef806907250116011800f008a156402f85670026048c30280270ab9017e35f819c808b008c012c025001e00341c983df01a203ac2b84023827e008c022805f00fa00e41448285002a08fc089807f001e0044041855d0aee035c1a783048107053406c857480ff1afc0d7407d8b7a05342c9406b851a06440b74069801e004400985c080c70034047808280bf16540a685d2808b00541428170807701741c9402380be01140c6818b02a200ec2b985750aba052400a80630d06039401183e7020a157a01dc05f008a003c2fd803b0b4e051c0af85ce807706340c58151001e17ec01d815f0b2a174c00780150bf6057c11680ab00fa01a403f813706fa0d5c06a834500d60f0c0508085010e0174019849280d7003c04e83df07ce1a0c34d82e102ee047c076405f831a062c0a88015045a003c05680a70bb606742cb8563029a04dc2be86bf0bae004c05083df00f61a0a022c18d0316054402f8563007615742ba800f002a018c34180e500460f9c34d81210ac1008e116800f015a029c1e18023008a1562031c00f002a17ec116806280d3003c00a85fb045a05f4031c3df07ba0f0c347806280bf06740c6818b02a200542fd822d001e017c2ed8597029a04dc2be86bf0bae004c1c983df02fa035c2d6405f801e17ec01d805f02be165202fc03b033a00542fd822d001e01ac03485e9035a01fc02f8343056e051203fc44708920f0c1f4806380c60e4a034c19d007601ac0c6819100d20adc06f803b002a17ec116800f015a02a416b835500fa16f406b847c80fb0d0c2238449078605b40504069802a08b40c6819101c601a2035c015045a06340c8829901c6017c034c0690b72035c00781370b0a1afc03f85ee80d3074406d852680bf003c2fd80a70156178c06d83e509de017c247403b828e05242d4400f8012063c0c681910316164414d81928013002400781a6801300ec053858b001e02ac109806b041215a42b0855d0ad6152c11b80090831003e0c8818b01e2029c00780ad0089003e01d858b001e005409f80690a9a15e406b857b0d46033a034c191031e03140c580ef00fa00ec2c581ad001e005409f80ad012e16ac2a780e7009e01a423c4097815a029c05480d7019e0f641e780970aa2039c23d84ed096a00bc0db409781ae02b4093842901ce171a03ec03b0b6d01a605e80c08077003c00a818b031a029c03e8153057207040558069021606f4142828d05120de41a58297059e0762007c0ad014e06440c586b100fa00ec05380ab0ba2025c07f800f0012153207fc09701fe01f2093c04f01ae11ea07fc1bd026a0aac30140978bf608b42e2857b033e106201dc0a70076084c154407d8be601f42df85d680fb01f407f818f014e062c055806b00d20854093407d812e01f20b9c5e10536179209ac22d0bf6106203ec0ff0be6029c05480ab0b6204d402c811300d2155408e807d017a170209ac1ab03fa17740b98209026a07c20d5c5eb0356070a0dec0a7015606f20d5c0a70156085c0354135835604d42ee41c38c060a742ff41bd824a01a20d5c1350bc206ac2a941b18b9a15ea0cec285051208fc0ce41af855a17c20d6c18d0322037a0d4c5630ab615740a38136833f00140078550833b00540c6818b02a504d609a8557035217b20cdc41b08121a920cbc2fb021905be17582d4821f0bd40874023804605ba037c30103f100ee10a812500dd006601d811105fe00620c3c021039606e2083c1ed020d061614d829d0cc9060e14c869c830307840cf417f86ca1a5a0bec027087905ee0ff816882f30aac15082a70d0105d6209866082e30a2411e416f811e021a0b6c3e900c5057e008815e82d7199c14d865e82d305a4362414586aa0b5a07ac14503fe101c07a4169846a076c258416783c2068a033c023001a023c033839082cb0a6c32e416386aa0d0a09bc023001a023c09b839080cf0edc03341618536185a083c287050607bc11e81bc80c7021c031810682b707740ad4133854204ca0afc1210d2105760d68007096d04f609e865a82b703ac1d441598c4e0a6431541578ce60a6433b4155854e0a8433f414b8ca60a6c32a4145834a105a0a1c63b053618f209ec29b0cc5046e055818d0152063c08d805880b7094c02d413b801a03ac34c4137872e021a099c2a70c8101d603a8417080a06941ff412f825e0a6c1508650825f193c153867a8257025c21c812b0c9501b635f806c825304bc0948640825f0a6c150863c825b025c095c29b05421932094c2a70c75045e08b829b054218ca08bc637054e18c2036c32103c201b203ac02900e9042631f82990c85040e32b82990cb501fe013807e81fb009c0a3869e81ef19e414c867c81eb07fc35540e18cd20a6433540d9803e035c22140c985321882052c639053218d2051c1d1003a139a04dc01d070901fe03f81470135028600e839281370f7c06740998ce20a643364097855a0a9404ac29f0cb100de01b8007089d02360bd809a81170f54044c3bf0812108c0ca408181b2009c221407f80260e4a03ec0b102060f4a03ac237037101ce03982a7054218a2039c6250536188a038c027028e1a34082406d844e070a02dc0a504350156051815e80a70ae435c405184520c1a01dc301022100e6180810e806f) (ReplayFast.packedGroup 6 0x4ba00dc12f0036045c07a813c8023004c019800b025e0044095801d0251004617f82f502d6004409e400b825200940038023002600c41df83a501ae007c0958033084a00ec0e8803d0d5204f400a813f00be030c316800b005e0a5c15b8174807b04ac018801f034a060421880728077065421581a5030201ca01bc149029a18ba019c0010295009617d8024805f049401b400d839203e434a800c80030004017803280730c5c09f8162806f0bec06b81970222044c09f80b30d0a00a201ac04701f60132019c033012a1932019c12d054a192a004c13305420a9c004861e803b00740184009803e002405b80b901ae0e62018c3df07aa035c20f8028802308d4008402f800210e2014c01f0051005e07580168053035c0674013802600a2016c00102aa052c000c001004900a6324829b0c8d00960128179030a1962013c2b700d9009615382a302c9008e308829b0c1d008611b81168013007c1c983d5001202d433a40138542004a00ec1cb0042022200dc2b50305003e007805701f606242d0401983a2065200bc0050011005608c810e8017040c00b82ad02ae042405e800b01ee026400a802b0396022c33a400b8016009c052400b802e002c343801902b2002c0848293013e0e3c1eb83db020602f407380b10176044c08e83e1021a04040704019852201b40ab82ad0205005e30a82990c250056064861c80170a44002800b02b201b40ab4013854e19ba004c01f001100460e581f2801f011c046804880030be4000400d83921a240dc4001842207ec0fb81a3034209ac12b82250001002606b8138800f058430d4003857201b2000c28f0bf6003c06380070d7a1afc0008583001a15bc1c78437011e0a2c14681b30aae013c0044001801e05cc00081c50bf6057400386bd0d7e02a4055854b0006139c0fe80590a9e044c06c4009884200fa003c289051a0754000400380fe003a000c1ad0002000c2cc800f000e023c035857e8007000400780ad015606b40038565000601740168013005e00cc2304003800600441168001015a02a401180090afe06b42b2800f0b32001c04880930bbe00a42a380a700fa1b0c1c9813f028201dc20583df0032004c34581bb00c2073c0e381cd03b6178c025803b01ca033406a803100aa11ac028846e80230004004857f035a159400385df0b3200a40078015027e004403c801300ba0e4c1ef80cf01ae16ba009c0ad015202ac01684830062117a008c015027e003c05680a9015601f402e802d091200bc232400980021664007808f035a001e00080110ac9000e00085530002177c2b281ad0b5e008400785d5000e109400183d5074600242f181cf01ba02bc01680170069002600080230076179c08a80d88003003c0c681910012004c000808f01be0042000c0230002014c01180010026002415c801b001e003404f83a7037e07040ed822d003a1694075813b0082010c069803100c200b200ec18b031a063c0c884190b3d004e00480230002003c0c7818d0322062c00e85770d7e1a8400f80530b3608b42cf820f00250076011800100a600742c086bf08290076000801d0d7e06c200ec00f003a083c300401d8002008c15c81c1045a002400e80690831004e00984188013008c0008045004a00242af4025802a04fc01240098aba009c007800d013e0ed41d38003079e023c2a281b50012063c0c68191031608b411c80370352018c09b856d05fe04fc0a086b70222044c08e80810162110c03380650262032c105820d077200f402d84e6806f1574013800f001a027c1da83a700060f3c0478009045a06a409b82ff027e1adc0888113023a02c422180650196005c01e4001800215740008037001e06b40088039005a01741c2838f08160f6c2ce868b045a005409f80cf01ae164a01cc0010396167201bc0210b390046008807a805b02a40558487015a02ac248802d08c5004605680a701520044250802d08e9004605680a7015200cc0188466800300040088023035a00dc01d809b0816029c05480390396061c11682370d5a081406b85b4807302a405585f90b66028c17380d8806f0004008809b0816007405480ab0072016408980d90b6600dc2dd811b03fe16d403785b3045a061a01cc0010022026c201801d00460a2c14481fd040e0bf401c8199039617f406b8071084e176201cc4e7039616ca01bc1cb09cd0046000800f002215a401b80390ab100de2c58569031a062c03e822d046e00542b5814f00de07f42b7800f006e152a01dc29902fd00e60ad85708023000409f8015050a0a2411d81470ac604fc01c81130ac2157c2fd8003079e02c405f856e8003003c00881ad007600042b0813f014e02a40e584b901ae003c00885aa8077003c00885c2800306b40078011000215840e5803b01ae16aa03fc007001a1532022c5590d7e069a011c0450aca008c0ce407d815a029c1c28605081603940dd81db009501ee05680a7015213c424b802f08e1008e0078045004601ac2bf800d003e181407585e480d71afc35d4045808a067201dc00f014e02ac067849109e200ec1ef405f803e035c1e88674808b011400f8023001e01ec03e804500be01ec0c682890322062c07985870546162403f82b705de0d9c06f806a80ff06340c880e30b0a036c0e8852480fb0034302407b80be01ec07580e90af5)) (q (ReplayFast.packedGroup 2 0x640ba400d825e045c01681cb00e900160a1800701ae003408b800501f900360058143000e191400b860c800b0014011400b801604bc0158033002604ac00682ff05ea05ac0bd813c801b04ac009803300160074008812f005600340cd84470c32006c0b5816902f607f409e8119002a0a6401c401d8042) (ReplayFast.packedGroup 1 0x90002001c0a1800b002604ac006800500e607840c0802702ce000c0d2810702d600d401b826d0052003c1ef85c9077e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12458 : (runProg 5 (evenMask 217) (s12458,get4 s12458 0) p12458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h74 h77 h83 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s12458 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2159 u10 10),Z3639,(R Z6638 u119 119)⟩,⟨Z634,(R u112 Z2472 112),Z4904,(R (R Z7838 u116 116) u119 119)⟩,⟨Z1255,(R u113 Z2939 113),Z5259,Z1255⟩,⟨(R u32 Z1633 32),(R u48 (R u32 Z3284 32) 48),Z6142,(R u32 Z1633 32)⟩⟩,⟨⟨(R u1 Z201 1),(R u48 Z2260 48),Z3758,(R (R Z7024 u70 70) u116 116)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u51 (R u49 Z2579 49) 51),Z5064,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1374,Z3029,Z5306,Z1374⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3339,(R Z6324 u77 77),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩⟩,⟨⟨Z323,(R Z2346 u77 77),Z3864,(R (R (R Z7553 u82 82) u116 116) u119 119)⟩,⟨Z999,Z2763,Z5110,Z999⟩,⟨(R u21 Z1474 21),Z3121,Z5745,(R u21 Z1474 21)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3446,(R Z6414 u83 83),(R (R Z1922 u69 69) u97 97)⟩⟩,⟨⟨Z519,(R u48 Z2404 48),Z4736,(R Z7625 u83 83)⟩,⟨(R (R Z1143 u82 82) u85 85),(R u51 Z2805 51),Z5183,(R (R Z1143 u82 82) u85 85)⟩,⟨(R u32 Z1533 32),Z3182,(R (R Z6050 u70 70) u83 83),(R u32 Z1533 32)⟩,⟨Z2016,Z3525,(R (R Z6546 u98 98) u116 116),Z2016⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2189,Z3668,Z6686⟩,⟨Z679,(R u112 Z2480 112),Z4916,Z679⟩,⟨Z1284,Z2978,Z5263,Z1284⟩,⟨(R u96 Z1645 96),(R u112 (R u96 Z3310 96) 112),Z6162,(R u96 Z1645 96)⟩⟩,⟨⟨(R u1 Z212 1),(R u112 Z2274 112),Z3763,(R (R Z7159 u116 116) u119 119)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u51 (R u49 Z2589 49) 51),Z5068,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1409,Z3037,Z5459,Z1409⟩,⟨Z1822,Z3385,(R Z6346 u77 77),Z1822⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u48 Z2351 48),Z3872,(R (R (R Z7593 u83 83) u98 98) u119 119)⟩,⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z2774,Z5138,(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R u21 Z1484 21),Z3133,Z5951,(R u21 Z1484 21)⟩,⟨Z1930,Z3455,(R (R Z6428 u83 83) u116 116),Z1930⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u112 Z2428 112),Z4757,(R Z7718 u116 116)⟩,⟨(R u21 Z1161 21),Z2866,Z5197,(R u21 Z1161 21)⟩,⟨(R u32 Z1573 32),Z3208,(R Z6070 u70 70),(R u32 Z1573 32)⟩,⟨(R u48 Z2048 48),Z3561,(R Z6566 u98 98),(R u48 Z2048 48)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2229,Z3679,(R (R (R Z6814 u68 68) u83 83) u119 119)⟩,⟨Z736,(R u113 Z2507 113),Z4957,Z736⟩,⟨(R (R Z1306 u73 73) u81 81),Z2989,Z5267,(R (R Z1306 u73 73) u81 81)⟩,⟨(R u96 Z1655 96),Z3323,(R Z6278 u119 119),(R u96 Z1655 96)⟩⟩,⟨⟨Z263,Z2308,Z3830,(R (R (R Z7417 u77 77) u83 83) u116 116)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2645,Z5072,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1430 32),Z3078,Z5658,(R u32 Z1430 32)⟩,⟨(R (R Z1866 u68 68) u98 98),Z3395,(R Z6366 u82 82),(R (R Z1866 u68 68) u98 98)⟩⟩,⟨⟨Z377,(R u48 Z2362 48),Z3878,(R (R Z7608 u83 83) u119 119)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z2778,Z5145,(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z1514 u85 85),Z3156,(R (R Z5978 u68 68) u83 83),(R Z1514 u85 85)⟩,⟨Z1943,Z3491,(R Z6442 u83 83),Z1943⟩⟩,⟨⟨(R Z588 u10 10),(R u48 Z2457 48),Z4769,(R (R Z7756 u98 98) u116 116)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R u113 Z2924 113),Z5213,(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u32 Z1578 32),Z3235,(R (R Z6086 u70 70) u119 119),(R u32 Z1578 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z3614,(R Z6586 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩⟩⟩,⟨⟨⟨Z159,(R u48 Z2243 48),Z3703,(R (R Z6966 u70 70) u83 83)⟩,⟨Z749,(R u113 Z2553 113),Z5059,Z749⟩,⟨(R u74 Z1343 74),Z2999,Z5298,(R u74 Z1343 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3328,(R (R Z6310 u77 77) u98 98),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z308,Z2338,Z3859,(R (R Z7476 u77 77) u116 116)⟩,⟨(R u51 Z955 51),(R u113 Z2724 113),Z5093,(R u51 Z955 51)⟩,⟨(R u96 Z1450 96),Z3105,Z5733,(R u96 Z1450 96)⟩,⟨(R (R Z1896 u33 33) u53 53),Z3433,(R Z6382 u82 82),(R (R Z1896 u33 33) u53 53)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R u112 Z2376 112),Z3882,(R (R (R Z7619 u83 83) u116 116) u119 119)⟩,⟨(R u21 Z1102 21),Z2786,Z5160,(R u21 Z1102 21)⟩,⟨(R u32 Z1522 32),Z3175,(R Z6030 u70 70),(R u32 Z1522 32)⟩,⟨(R (R Z1976 u70 70) u98 98),Z3517,Z6502,(R (R Z1976 u70 70) u98 98)⟩⟩,⟨⟨Z622,(R u48 Z2466 48),Z4785,(R Z7803 u116 116)⟩,⟨(R u96 Z1232 96),(R u113 Z2933 113),Z5236,(R u96 Z1232 96)⟩,⟨(R u32 Z1582 32),(R Z3262 u119 119),(R Z6114 u82 82),(R u32 Z1582 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z3618,Z6610,(R (R Z2134 u73 73) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R Z2162 u10 10),Z3641,Z6646⟩,⟨(R Z640 u9 9),(R u112 Z2474 112),Z4906,(R Z640 u9 9)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2946,Z5260,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u32 Z1636 32),(R u112 (R u96 Z3300 96) 112),(R Z6146 u116 116),(R u32 Z1636 32)⟩⟩,⟨⟨(R u1 Z205 1),(R u48 Z2261 48),Z3759,(R (R Z7101 u83 83) u116 116)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u51 (R u49 Z2586 49) 51),Z5065,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1383,Z3031,Z5368,Z1383⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3372,(R (R Z6326 u77 77) u116 116),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩,⟨⟨Z326,(R Z2347 u77 77),Z3866,(R (R Z7554 u82 82) u116 116)⟩,⟨Z1005,Z2764,Z5122,Z1005⟩,⟨Z1476,(R (R Z3130 u53 53) u57 57),Z5746,Z1476⟩,⟨(R (R Z1923 u69 69) u97 97),Z3447,(R Z6418 u83 83),(R (R Z1923 u69 69) u97 97)⟩⟩,⟨⟨Z529,(R u48 Z2405 48),Z4742,(R (R Z7627 u83 83) u119 119)⟩,⟨(R (R Z1145 u70 70) u85 85),Z2841,Z5184,(R (R Z1145 u70 70) u85 85)⟩,⟨(R u32 Z1534 32),Z3184,(R Z6058 u70 70),(R u32 Z1534 32)⟩,⟨(R Z2024 u119 119),Z3540,(R Z6550 u98 98),(R Z2024 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2193,Z3670,(R Z6698 u119 119)⟩,⟨Z680,(R u112 Z2483 112),Z4926,Z680⟩,⟨Z1293,Z2984,Z5264,Z1293⟩,⟨(R u96 Z1646 96),Z3317,(R Z6270 u116 116),(R u96 Z1646 96)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),(R u112 Z2279 112),Z3764,(R Z7160 u116 116)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u51 (R u49 Z2590 49) 51),Z5069,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1419 32),Z3044,Z5501,(R u32 Z1419 32)⟩,⟨Z1828,Z3392,(R (R Z6350 u82 82) u83 83),Z1828⟩⟩,⟨⟨(R Z351 u67 67),(R u48 Z2352 48),Z3873,(R (R Z7599 u83 83) u116 116)⟩,⟨(R u21 Z1044 21),Z2775,Z5141,(R u21 Z1044 21)⟩,⟨Z1485,Z3152,(R (R Z5954 u68 68) u70 70),Z1485⟩,⟨Z1931,Z3456,(R (R Z6434 u83 83) u119 119),Z1931⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u112 Z2429 112),Z4762,(R Z7720 u116 116)⟩,⟨(R u21 Z1164 21),(R (R Z2891 u116 116) u119 119),Z5203,(R u21 Z1164 21)⟩,⟨(R u32 Z1574 32),Z3210,(R Z6074 u70 70),(R u32 Z1574 32)⟩,⟨(R u48 Z2050 48),Z3564,Z6574,(R u48 Z2050 48)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2230,Z3684,(R (R Z6869 u68 68) u116 116)⟩,⟨Z737,(R u113 Z2508 113),Z5003,Z737⟩,⟨Z1307,Z2990,Z5272,Z1307⟩,⟨(R u96 Z1658 96),Z3325,(R (R Z6294 u77 77) u82 82),(R u96 Z1658 96)⟩⟩,⟨⟨Z267,Z2310,Z3831,(R (R (R Z7419 u77 77) u83 83) u119 119)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2646,Z5083,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1432 32),Z3101,Z5712,(R u32 Z1432 32)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),Z3397,(R Z6370 u82 82),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩⟩,⟨⟨Z378,(R u48 Z2363 48),Z3879,(R (R Z7612 u83 83) u116 116)⟩,⟨Z1095,Z2780,Z5146,Z1095⟩,⟨(R (R Z1516 u77 77) u85 85),Z3157,(R (R Z5990 u68 68) u98 98),(R (R Z1516 u77 77) u85 85)⟩,⟨Z1948,Z3493,(R Z6446 u83 83),Z1948⟩⟩,⟨⟨Z590,(R u48 Z2458 48),Z4773,(R Z7782 u116 116)⟩,⟨(R (R Z1198 u85 85) u119 119),(R u113 Z2927 113),Z5217,(R (R Z1198 u85 85) u119 119)⟩,⟨(R u32 Z1579 32),Z3236,(R Z6090 u70 70),(R u32 Z1579 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z3615,Z6594,(R (R (R Z2108 u9 9) u33 33) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u48 Z2249 48),Z3704,(R (R (R Z6967 u70 70) u83 83) u119 119)⟩,⟨(R Z773 u77 77),(R u51 (R u49 Z2576 49) 51),Z5060,(R Z773 u77 77)⟩,⟨(R Z1355 u82 82),(R u51 Z3004 51),Z5303,(R Z1355 u82 82)⟩,⟨Z1765,Z3333,(R Z6314 u77 77),Z1765⟩⟩,⟨⟨Z309,(R Z2343 u77 77),Z3860,(R (R (R Z7495 u82 82) u83 83) u116 116)⟩,⟨(R Z957 u17 17),Z2734,Z5097,(R Z957 u17 17)⟩,⟨(R u96 Z1452 96),Z3108,Z5738,(R u96 Z1452 96)⟩,⟨(R (R Z1897 u33 33) u53 53),Z3434,(R Z6390 u82 82),(R (R Z1897 u33 33) u53 53)⟩⟩,⟨⟨Z512,(R u112 Z2385 112),Z3885,(R (R Z7620 u83 83) u116 116)⟩,⟨(R u21 Z1105 21),(R u51 Z2792 51),Z5167,(R u21 Z1105 21)⟩,⟨(R u32 Z1523 32),Z3179,(R Z6038 u70 70),(R u32 Z1523 32)⟩,⟨Z1977,Z3521,Z6530,Z1977⟩⟩,⟨⟨Z627,(R u48 Z2467 48),Z4799,(R (R Z7804 u116 116) u119 119)⟩,⟨(R u96 Z1235 96),(R u113 Z2934 113),Z5242,(R u96 Z1235 96)⟩,⟨(R u96 Z1606 96),(R u48 (R u32 Z3274 32) 48),(R Z6118 u83 83),(R u96 Z1606 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z3619,(R Z6614 u119 119),(R (R Z2135 u73 73) u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u74 Z2172 74),Z3661,(R (R Z6660 u116 116) u119 119)⟩,⟨(R Z643 u9 9),(R u112 Z2476 112),Z4910,(R Z643 u9 9)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z2958,Z5261,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u32 Z1638 32),(R u112 (R u96 Z3306 96) 112),Z6150,(R u32 Z1638 32)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),(R u112 Z2269 112),Z3760,(R (R Z7103 u83 83) u119 119)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u51 (R u49 Z2587 49) 51),Z5066,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1402,Z3032,Z5422,Z1402⟩,⟨Z1818,Z3378,(R (R Z6334 u77 77) u119 119),Z1818⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u48 Z2349 48),Z3868,(R (R Z7584 u83 83) u119 119)⟩,⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z2769,Z5127,(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨(R u21 Z1480 21),(R (R Z3131 u53 53) u57 57),(R Z5879 u70 70),(R u21 Z1480 21)⟩,⟨Z1924,Z3452,(R Z6422 u83 83),Z1924⟩⟩,⟨⟨(R Z533 u9 9),(R u48 Z2407 48),Z4746,(R (R Z7628 u83 83) u119 119)⟩,⟨Z1148,Z2864,Z5185,Z1148⟩,⟨(R u32 Z1535 32),Z3189,(R (R Z6062 u70 70) u98 98),(R u32 Z1535 32)⟩,⟨(R Z2027 u119 119),Z3559,(R (R Z6554 u98 98) u119 119),(R Z2027 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2202,Z3672,(R (R Z6807 u68 68) u83 83)⟩,⟨(R Z697 u10 10),(R u112 Z2485 112),Z4932,(R Z697 u10 10)⟩,⟨(R (R Z1304 u73 73) u81 81),Z2985,Z5265,(R (R Z1304 u73 73) u81 81)⟩,⟨(R u96 Z1650 96),Z3319,(R Z6272 u116 116),(R u96 Z1650 96)⟩⟩,⟨⟨Z261,Z2295,Z3823,(R (R Z7326 u83 83) u116 116)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u51 (R u49 Z2591 49) 51),Z5070,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1425 32),Z3075,Z5537,(R u32 Z1425 32)⟩,⟨Z1834,Z3393,(R Z6358 u82 82),Z1834⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u48 Z2360 48),Z3874,(R (R Z7601 u83 83) u119 119)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z2776,Z5143,(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u21 Z1486 21),Z3154,(R Z5958 u68 68),(R u21 Z1486 21)⟩,⟨Z1933,Z3465,(R (R Z6436 u83 83) u119 119),Z1933⟩⟩,⟨⟨(R Z563 u67 67),(R u112 Z2434 112),Z4763,(R (R Z7754 u98 98) u116 116)⟩,⟨Z1173,(R Z2892 u116 116),Z5208,Z1173⟩,⟨(R u32 Z1575 32),Z3233,(R Z6076 u70 70),(R u32 Z1575 32)⟩,⟨(R u112 Z2061 112),Z3572,(R Z6578 u116 116),(R u112 Z2061 112)⟩⟩⟩,⟨⟨⟨Z146,Z2231,Z3697,(R (R Z6871 u68 68) u116 116)⟩,⟨Z738,(R u113 Z2515 113),Z5007,Z738⟩,⟨Z1316,Z2991,Z5280,Z1316⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3326,(R (R Z6298 u77 77) u83 83),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩,⟨⟨(R Z270 u2 2),Z2312,Z3832,(R (R Z7474 u77 77) u116 116)⟩,⟨(R u51 Z943 51),(R u113 Z2712 113),Z5088,(R u51 Z943 51)⟩,⟨(R u96 Z1444 96),(R Z3103 u116 116),Z5720,(R u96 Z1444 96)⟩,⟨Z1871,Z3424,(R Z6374 u82 82),Z1871⟩⟩,⟨⟨Z379,(R u48 Z2364 48),Z3880,(R (R Z7614 u83 83) u119 119)⟩,⟨(R u21 Z1098 21),Z2784,Z5147,(R u21 Z1098 21)⟩,⟨(R u32 Z1520 32),Z3158,(R Z5994 u68 68),(R u32 Z1520 32)⟩,⟨(R (R Z1972 u70 70) u98 98),Z3495,(R Z6494 u98 98),(R (R Z1972 u70 70) u98 98)⟩⟩,⟨⟨(R Z591 u10 10),(R u48 Z2461 48),Z4775,(R (R Z7783 u116 116) u119 119)⟩,⟨(R u32 Z1215 32),(R u113 Z2928 113),Z5224,(R u32 Z1215 32)⟩,⟨(R u32 Z1580 32),Z3260,(R Z6098 u70 70),(R u32 Z1580 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z3616,Z6602,(R (R (R Z2109 u9 9) u33 33) u57 57)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R u48 Z2254 48),Z3708,(R (R Z7022 u70 70) u116 116)⟩,⟨Z777,(R u51 (R u49 Z2577 49) 51),Z5062,Z777⟩,⟨Z1360,Z3005,Z5304,Z1360⟩,⟨Z1796,Z3335,(R Z6318 u77 77),Z1796⟩⟩,⟨⟨Z321,(R Z2344 u77 77),Z3861,(R (R (R Z7497 u82 82) u83 83) u119 119)⟩,⟨Z992,Z2748,Z5100,Z992⟩,⟨(R u96 Z1457 96),Z3109,Z5743,(R u96 Z1457 96)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3437,(R Z6398 u82 82),(R (R Z1919 u69 69) u97 97)⟩⟩,⟨⟨Z517,(R u48 Z2402 48),Z3886,(R (R Z7621 u83 83) u116 116)⟩,⟨Z1114,Z2795,Z5173,Z1114⟩,⟨(R u32 Z1531 32),Z3180,(R (R Z6042 u70 70) u77 77),(R u32 Z1531 32)⟩,⟨Z1993,Z3522,(R Z6534 u98 98),Z1993⟩⟩,⟨⟨Z628,(R u48 Z2468 48),Z4802,(R Z7805 u116 116)⟩,⟨(R u96 Z1242 96),(R u113 Z2936 113),Z5247,(R u96 Z1242 96)⟩,⟨(R u32 Z1628 32),(R u48 (R u32 Z3280 32) 48),Z6126,(R u32 Z1628 32)⟩,⟨Z2136,Z3620,Z6618,Z2136⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z2183 u98 98),Z3665,(R Z6670 u116 116)⟩,⟨(R Z644 u9 9),(R u112 Z2478 112),Z4912,(R Z644 u9 9)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z2959,Z5262,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u32 Z1642 32),(R u112 (R u96 Z3309 96) 112),(R Z6154 u119 119),(R u32 Z1642 32)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),(R u112 Z2273 112),Z3762,(R Z7158 u116 116)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u51 (R u49 Z2588 49) 51),Z5067,(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1408 u83 83),Z3035,Z5455,(R Z1408 u83 83)⟩,⟨Z1821,Z3384,(R Z6338 u77 77),Z1821⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u48 Z2350 48),Z3871,(R (R (R Z7591 u83 83) u98 98) u116 116)⟩,⟨(R (R (R Z1040 u68 68) u83 83) u116 116),Z2771,Z5133,(R (R (R Z1040 u68 68) u83 83) u116 116)⟩,⟨(R u21 Z1483 21),Z3132,(R Z5915 u98 98),(R u21 Z1483 21)⟩,⟨Z1928,Z3454,(R (R Z6426 u83 83) u116 116),Z1928⟩⟩,⟨⟨(R Z538 u9 9),(R u48 Z2411 48),Z4751,(R (R Z7629 u83 83) u119 119)⟩,⟨(R u21 Z1160 21),Z2865,Z5186,(R u21 Z1160 21)⟩,⟨(R u96 Z1556 96),Z3207,(R Z6066 u70 70),(R u96 Z1556 96)⟩,⟨(R u48 Z2045 48),Z3560,(R Z6558 u98 98),(R u48 Z2045 48)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2204,Z3675,(R (R (R Z6812 u68 68) u83 83) u116 116)⟩,⟨Z735,(R u112 Z2487 112),Z4955,Z735⟩,⟨(R (R Z1305 u73 73) u81 81),Z2988,Z5266,(R (R Z1305 u73 73) u81 81)⟩,⟨(R u96 Z1653 96),Z3321,Z6274,(R u96 Z1653 96)⟩⟩,⟨⟨Z262,Z2304,Z3829,(R (R Z7412 u77 77) u83 83)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u51 Z2633 51),Z5071,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1426 32),Z3077,Z5603,(R u32 Z1426 32)⟩,⟨(R (R Z1865 u98 98) u116 116),Z3394,(R (R Z6362 u82 82) u98 98),(R (R Z1865 u98 98) u116 116)⟩⟩,⟨⟨Z354,(R u48 Z2361 48),Z3875,(R (R Z7606 u83 83) u116 116)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z2777,Z5144,(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R (R Z1513 u77 77) u85 85),Z3155,(R (R Z5974 u68 68) u82 82),(R (R Z1513 u77 77) u85 85)⟩,⟨Z1934,Z3488,(R Z6438 u83 83),Z1934⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u48 Z2456 48),Z4765,(R (R (R Z7755 u98 98) u116 116) u119 119)⟩,⟨(R (R Z1195 u83 83) u85 85),(R u113 Z2921 113),Z5211,(R (R Z1195 u83 83) u85 85)⟩,⟨(R u32 Z1576 32),Z3234,(R (R Z6078 u70 70) u116 116),(R u32 Z1576 32)⟩,⟨(R u112 Z2067 112),Z3613,Z6582,(R u112 Z2067 112)⟩⟩⟩,⟨⟨⟨Z158,Z2235,Z3701,(R (R (R Z6965 u70 70) u83 83) u116 116)⟩,⟨Z740,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z5058,Z740⟩,⟨(R Z1330 u10 10),Z2997,Z5293,(R Z1330 u10 10)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3327,(R Z6306 u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩,⟨⟨Z300,Z2313,Z3854,(R (R (R Z7475 u77 77) u116 116) u119 119)⟩,⟨(R u51 Z946 51),(R u113 Z2713 113),Z5091,(R u51 Z946 51)⟩,⟨(R u96 Z1446 96),(R Z3104 u116 116),Z5727,(R u96 Z1446 96)⟩,⟨(R (R Z1894 u33 33) u53 53),Z3427,(R (R Z6378 u82 82) u116 116),(R (R Z1894 u33 33) u53 53)⟩⟩,⟨⟨(R (R Z405 u68 68) u70 70),(R u112 Z2375 112),Z3881,(R (R Z7618 u83 83) u116 116)⟩,⟨(R u21 Z1101 21),Z2785,Z5152,(R u21 Z1101 21)⟩,⟨(R u32 Z1521 32),Z3165,(R (R Z6006 u68 68) u116 116),(R u32 Z1521 32)⟩,⟨(R Z1974 u70 70),Z3500,Z6498,(R Z1974 u70 70)⟩⟩,⟨⟨Z621,(R u48 Z2462 48),Z4779,(R Z7784 u116 116)⟩,⟨(R u32 Z1221 32),(R u113 Z2930 113),Z5230,(R u32 Z1221 32)⟩,⟨(R u32 Z1581 32),(R Z3261 u119 119),(R Z6110 u77 77),(R u32 Z1581 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z3617,(R Z6606 u116 116),(R (R Z2133 u73 73) u97 97)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R u48 Z2255 48),Z3756,(R (R (R Z7023 u70 70) u116 116) u119 119)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u51 (R u49 Z2578 49) 51),Z5063,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1363,Z3026,Z5305,Z1363⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3337,(R Z6322 u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩,⟨⟨Z322,(R Z2345 u77 77),Z3863,(R (R Z7552 u82 82) u116 116)⟩,⟨Z993,Z2749,Z5104,Z993⟩,⟨Z1466,Z3115,Z5744,Z1466⟩,⟨(R (R Z1920 u69 69) u97 97),Z3439,(R Z6406 u83 83),(R (R Z1920 u69 69) u97 97)⟩⟩,⟨⟨Z518,(R u48 Z2403 48),Z4733,(R (R Z7622 u83 83) u116 116)⟩,⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z2796,Z5178,(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u32 Z1532 32),Z3181,(R (R Z6046 u70 70) u82 82),(R u32 Z1532 32)⟩,⟨Z1999,Z3524,(R Z6538 u98 98),Z1999⟩⟩,⟨⟨Z632,(R u48 Z2471 48),Z4854,(R (R Z7819 u116 116) u119 119)⟩,⟨Z1254,(R u113 Z2937 113),Z5253,Z1254⟩,⟨(R u32 Z1632 32),(R u48 (R u32 Z3283 32) 48),(R Z6130 u98 98),(R u32 Z1632 32)⟩,⟨Z2144,Z3632,(R Z6630 u116 116),Z2144⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12458 ok12458)
