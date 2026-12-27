import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s26213 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 9371729710346070769708) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 11006910500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 13556596756) (lf 121509793849485) (lf 121509793849485)) (lf 16980582645)) (node (node (lf 927837190414786698) (lf 9298122883533751631926) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 31339638579221) (lf 1157540564901183538) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045651) (lf 8781695104366632828964) (lf 64327672045651) (lf 64327672045651)) (lf 115457138711701987074490430)) (node (node (lf 972865490711134344) (lf 9372062995410194464846) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12416622745) (lf 1157562559160598638) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 135253487173706) (lf 16846135515) (lf 16846135515)) (lf 3506497)) (node (node (lf 3624255527) (lf 738668406630522894) (lf 3624255527) (lf 3624255527)) (node (lf 1564833) (lf 945833992576466958) (lf 1564833) (lf 1564833)) (lf 1908841) (lf 9372026932528314974224))) (node (node (node (lf 110512261177481) (lf 7600869301964008489006) (lf 110512261177481) (lf 110512261177481)) (node (lf 91277957943850287122137102) (lf 1157522971909570598) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 43435743043599) (lf 91269531746326) (lf 43435743043599) (lf 43435743043599)) (lf 136905775308983)) (node (node (lf 7674638256168252833928) (lf 9371909862027747311674) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1098981675520925874) (lf 14093918290) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426915254343) (lf 135251071254566) (lf 65426915254343) (lf 65426915254343)) (lf 2105597)) (node (node (lf 14698373259) (lf 9298276025712291807322) (lf 14698373259) (lf 14698373259)) (node (lf 138001394393267) (lf 97865662087176) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853205) (lf 137454792163436) (lf 14832853205) (lf 14832853205)) (lf 3539291)) (node (node (lf 97318121824421) (lf 1157552657113350158) (lf 97318121824421) (lf 97318121824421)) (node (lf 47284235075655) (lf 8781397854696597929998) (lf 47284235075655) (lf 47284235075655)) (lf 68727060930637) (lf 8043564128240474112028))) (node (node (node (lf 13624500363) (lf 9298239972726016966702) (lf 13624500363) (lf 13624500363)) (node (lf 3288719377) (lf 1157554857747251238) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 137449020801046) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445854497302006923448)) (node (node (lf 30238650343447) (lf 8855419050058031251528) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 1044943972181000225) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 127554758180906) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522833)) (node (node (lf 52228882882575) (lf 17248092168) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107765) (lf 9395404812) (lf 8389107765) (lf 8389107765)) (node (lf 14967038159) (lf 8781695129655400267858) (lf 14967038159) (lf 14967038159)) (lf 3449251)) (node (node (lf 3087368235) (lf 1056788) (lf 3087368235) (lf 3087368235)) (node (lf 12101460473106039095304) (lf 8781541969884674048014) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 69276749652046) (lf 8855256902879259574312))) (node (node (node (lf 918820095555379338) (lf 9372026952319524274228) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174686377) (lf 909820594022334506) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 8781451909986754379812) (lf 14027399313) (lf 14027399313)) (lf 2072701)) (node (node (lf 118208171532435) (lf 9372026965513663807564) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 1157554860700041298) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384921) (lf 137450899849266) (lf 14564384921) (lf 14564384921)) (lf 3391789)) (node (node (lf 1319057) (lf 9395511308) (lf 1319057) (lf 1319057)) (node (lf 4228309039) (lf 108861046964236) (lf 4228309039) (lf 4228309039)) (lf 1810641) (lf 7600761199080276983824)) (node (node (lf 59927477723173) (lf 1157540563022135318) (lf 59927477723173) (lf 59927477723173)) (node (lf 5235114059) (lf 1044926379994693652) (lf 5235114059) (lf 5235114059)) (lf 111225898279995991730552880) (lf 9150512894450206359592)))) (node (node (node (node (lf 303113) (lf 9297996777246626889772) (lf 303113) (lf 303113)) (node (lf 8707709974640019669132) (lf 1044925280483049505) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472298815690) (lf 15972810772) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16980549813)) (node (node (lf 9346855575561) (lf 9298239977124063477814) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 1157555958064201778) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544200349672429731860) (lf 7305712385186817523750) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 140204578824383)) (node (node (lf 10671595667) (lf 9372081013107238862932) (lf 10671595667) (lf 10671595667)) (node (lf 16711622809) (lf 76974940848136) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855819) (lf 130855977467986) (lf 138003407855819) (lf 138003407855819)) (lf 3408201)) (node (node (lf 12215189671) (lf 747686058359308302) (lf 12215189671) (lf 12215189671)) (node (lf 1548449) (lf 7453160223793056235534) (lf 1548449) (lf 1548449)) (lf 66527500509225) (lf 8043564126041450856472))) (node (node (node (lf 109962438246537) (lf 7600959373956556062766) (lf 109962438246537) (lf 109962438246537)) (node (lf 105015105904807) (lf 891803990382395425) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197523471) (lf 93468555034646) (lf 61028197523471) (lf 61028197523471)) (lf 1144050661371592886)) (node (node (lf 1466515) (lf 9372026955618059157562) (lf 1466515) (lf 1466515)) (node (lf 1499191) (lf 17248911468) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 8781541983078813581350) (lf 65426781003799) (lf 65426781003799)) (lf 3416479)) (node (node (lf 981886983952629898) (lf 9372063014101892137072) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 12819325107) (lf 115457848393736) (lf 12819325107) (lf 12819325107)) (node (lf 16980353237) (lf 135256305746036) (lf 16980353237) (lf 16980353237)) (lf 3473761)) (node (node (lf 101716168335497) (lf 1157560353694859278) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393167559) (lf 7305712371992677990414) (lf 118211393167559) (lf 118211393167559)) (lf 68177238007884) (lf 9372080982320913285148))) (node (node (node (lf 42333143965709) (lf 7379517383576880857140) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703085) (lf 1098969576328445985) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 8560235088593331830806) (lf 7583965261) (lf 7583965261)) (lf 69827377979451)) (node (node (lf 29688827412503) (lf 9372062992111659581512) (lf 29688827412503) (lf 29688827412503)) (node (lf 101717107859607) (lf 1157555959406379078) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 135251339690026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522841)) (node (node (lf 10551960982613844549646) (lf 1157559253780561928) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12685107381) (lf 7453160222693544607756) (lf 12685107381) (lf 12685107381)) (lf 778333) (lf 3391869)) (node (node (lf 96218878664843) (lf 141302814277652) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912455614601) (lf 9076870019049658892302) (lf 114912455614601) (lf 114912455614601)) (lf 132507191861423) (lf 9297996775047603634216))) (node (node (node (lf 1171471) (lf 7896107283534492270646) (lf 1171471) (lf 1171471)) (node (lf 3624304691) (lf 1157554858015686698) (lf 3624304691) (lf 3624304691)) (node (lf 6040485971) (lf 127554355527716) (lf 6040485971) (lf 6040485971)) (lf 114852675792886373586534460)) (node (node (lf 963857191877664914) (lf 8855392031758801862734) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9076653868811560468630) (lf 1157562557281550418) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 115462009143366) (lf 16711885001) (lf 16711885001)) (lf 3391797)) (node (node (lf 3557138469) (lf 909815644810723340) (lf 3557138469) (lf 3557138469)) (node (lf 12819325103) (lf 129751768203276) (lf 12819325103) (lf 12819325103)) (lf 2105561) (lf 8043492064049366286352)) (node (node (lf 97318390292621) (lf 1157555956185153558) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813212455051) (lf 891806189405683732) (lf 113813212455051) (lf 113813212455051)) (lf 9445818464107210014896) (lf 8855419032465845207080)))) (node (node (node (node (lf 1170955695667904520) (lf 8855364991469339918380) (lf 1170955695667904520) (lf 1170955695667904520)) (node (lf 26941189349391) (lf 1157555957124677668) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464460) (lf 1071984262045827092) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 69827109511255)) (node (node (lf 44531361882121) (lf 9371864826031473524794) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 13288128545) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854716114) (lf 9002812839971183280166) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445881521099197104318)) (node (node (lf 14698127507) (lf 9298239994716249522262) (lf 14698127507) (lf 14698127507)) (node (lf 67624193450035) (lf 909801896485748744) (lf 67624193450035) (lf 67624193450035)) (node (lf 9224371956933029675210) (lf 129757942218856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457357)) (node (node (lf 26940786663433) (lf 801729253887852558) (lf 26940786663433) (lf 26940786663433)) (node (lf 2105529) (lf 7305649321597894688782) (lf 2105529) (lf 2105529)) (lf 65977744687144) (lf 9372026936926361485336))) (node (node (node (lf 1155211) (lf 8043708253324154880046) (lf 1155211) (lf 1155211)) (node (lf 131403384971407) (lf 1157536166049300518) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 108861718052886) (lf 131405532717255) (lf 131405532717255)) (lf 2039929)) (node (node (lf 29139004497941) (lf 8855355999663247949896) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 16375513121) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 9003074048749571244070) (lf 119311441748119) (lf 119311441748119)) (lf 3522821)) (node (node (lf 10478164998020239958036) (lf 141303619682337) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 138001260109995) (lf 134149546344456) (lf 138001260109995) (lf 138001260109995)) (node (lf 6376087631) (lf 8560235114981610897478) (lf 6376087631) (lf 6376087631)) (lf 3408241)) (node (node (lf 128104447385737) (lf 91262015512596) (lf 128104447385737) (lf 128104447385737)) (node (lf 14362935495) (lf 115458251046926) (lf 14362935495) (lf 14362935495)) (lf 16980517101) (lf 9371864810638310735902))) (node (node (node (lf 95117487743115) (lf 7822338320538517733428) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702701) (lf 1157560355305472038) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 93469494558756) (lf 7583965201) (lf 7583965201)) (lf 69277555056698)) (node (node (lf 47282624118807) (lf 9150512914241415659596) (lf 47282624118807) (lf 47282624118807)) (node (lf 135802505322675) (lf 1062960573539254346) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901719) (lf 108863597101106) (lf 8120901719) (lf 8120901719)) (lf 3408159)) (node (node (lf 8191210140627843072142) (lf 1157507577001721868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091061) (lf 91268860657676) (lf 16980091061) (lf 16980091061)) (lf 729169) (lf 3539325)) (node (node (lf 102266259726474) (lf 141303619682324) (lf 102266259726474) (lf 102266259726474)) (node (lf 128107668906121) (lf 909817289648668692) (lf 128107668906121) (lf 128107668906121)) (lf 131957436039342) (lf 9298059825442386935848))) (node (node (node (lf 43433863667727) (lf 9298077847537477845046) (lf 43433863667727) (lf 43433863667727)) (node (lf 100617462112403) (lf 1157562554597195818) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410953375891) (lf 135250937036836) (lf 120410953375891) (lf 120410953375891)) (lf 9445872513900345131196)) (node (node (lf 13745439023113) (lf 9298122896727891165262) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639541) (lf 1157560359734657128) (lf 8120639541) (lf 8120639541)) (node (lf 51133398278219) (lf 134153707094086) (lf 51133398278219) (lf 51133398278219)) (lf 3391803)) (node (node (lf 12148088997) (lf 1157554856002420748) (lf 12148088997) (lf 12148088997)) (node (lf 17114325175) (lf 137448349712396) (lf 17114325175) (lf 17114325175)) (lf 9445732885817342951584) (lf 7600842263873569800208)) (node (node (lf 103915460059277) (lf 747687708901818404) (lf 103915460059277) (lf 103915460059277)) (node (lf 119860459298954) (lf 1071950177184858132) (lf 119860459298954) (lf 119860459298954)) (lf 68727597867093) (lf 9372026945722454507560)))) (node (node (node (node (lf 40134926016521) (lf 9371909854331165917228) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810471) (lf 765703206922960934) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806795) (lf 90170020102166) (lf 61028331806795) (lf 61028331806795)) (lf 69277286588502)) (node (node (lf 79724190736521) (lf 9371873833230728282170) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460787) (lf 13557309514) (lf 134702859460787) (lf 134702859460787)) (node (lf 134155184283858) (lf 127554489745446) (lf 134155184283858) (lf 134155184283858)) (lf 1056893)) (node (node (lf 12550660235) (lf 9372081014206750490710) (lf 12550660235) (lf 12550660235)) (node (lf 11585104751533025091626) (lf 7453223270889304653832) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6241820749) (lf 137454523727976) (lf 6241820749) (lf 6241820749)) (lf 3391829)) (node (node (lf 57728185999397) (lf 1157533965415399438) (lf 57728185999397) (lf 57728185999397)) (node (lf 9445588753034933305504) (lf 6567788565847425204238) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 15638012073) (lf 8043492070646436053020))) (node (node (node (lf 11476787339) (lf 9298113871936450363438) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1157552658723962918) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 129752439291926) (lf 131405532684431) (lf 131405532684431)) (lf 113643749955258445950812216)) (node (node (lf 46732801155093) (lf 9371873840927309676616) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 17248993398) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 7453286339975785627690) (lf 118211661586583) (lf 118211661586583)) (lf 3408145)) (node (node (lf 14832345229) (lf 88519813005320) (lf 14832345229) (lf 14832345229)) (node (lf 4094124085) (lf 6567680478356856487948) (lf 4094124085) (lf 4094124085)) (node (lf 8523603999) (lf 8781695125257353756746) (lf 8523603999) (lf 8523603999)) (lf 3506545)) (node (node (lf 8560118009301034107016) (lf 141298653020180) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57730333745223) (lf 134149948997646) (lf 57730333745223) (lf 57730333745223)) (lf 69826572574799) (lf 9372026940224896368670))) (node (node (node (lf 112710479126669) (lf 9298086853637220974644) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686313) (lf 11408850977) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 7453286336677250744356) (lf 14027448465) (lf 14027448465)) (lf 139654890217658)) (node (node (lf 100615985504407) (lf 9371900864724097204300) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642742935) (lf 1157560357721391178) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 129754318340146) (lf 8120901657) (lf 8120901657)) (lf 3424553)) (node (node (lf 270353) (lf 1157516373094875148) (lf 270353) (lf 270353)) (node (lf 4228341815) (lf 9002758782482003574796) (lf 4228341815) (lf 4228341815)) (lf 1827025) (lf 3539327)) (node (node (lf 24741897609229) (lf 1157522970835828758) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874766045320) (lf 11140382740) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 62129856946281) (lf 9298077839840896450600))) (node (node (node (lf 96216999387275) (lf 9150512902146787754038) (lf 96216999387275) (lf 96216999387275)) (node (lf 102266662445202) (lf 17248436274) (lf 102266662445202) (lf 102266662445202)) (node (lf 119861130453138) (lf 7748542328248197529636) (lf 119861130453138) (lf 119861130453138)) (lf 69827243729007)) (node (node (lf 84628054252200188107194376) (lf 9371927887421373104206) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639145) (lf 1157560360003092588) (lf 12416639145) (lf 12416639145)) (node (lf 12765696389844770185290) (lf 127556905664586) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3375425)) (node (node (lf 30239724216359) (lf 1157562552583929868) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 8560235083095773691916) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2007277) (lf 9371864802941729341456)) (node (node (lf 130304007577741) (lf 801730902282879012) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625469003) (lf 945853783786012692) (lf 59929625469003) (lf 59929625469003)) (lf 68177774944340) (lf 7527055302971760164908))))) (node (node (node (node (node (lf 1196170) (lf 7379508371979579588652) (lf 1196170) (lf 1196170)) (node (lf 8707709976289488486564) (lf 17248321572) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 14093533204) (lf 130305886871693) (lf 130305886871693)) (lf 16712114389)) (node (node (lf 927837191354318991) (lf 9150566945342316298294) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64325255864371) (lf 1044932977064558625) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995624981) (lf 93469628776486) (lf 51132995624981) (lf 51132995624981)) (lf 140204578889967)) (node (node (lf 972878685320454294) (lf 9372081009808703979598) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622837) (lf 1157560360539963508) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 137452510462026) (lf 122610245066955) (lf 122610245066955)) (lf 3522881)) (node (node (lf 100617059377319) (lf 738678859104550926) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105535) (lf 1044913185855012878) (lf 2105535) (lf 2105535)) (lf 66528037642313) (lf 9372080975723843518480))) (node (node (node (lf 110512261243017) (lf 8043591159733843034158) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524510375) (lf 11140382753) (lf 97318524510375) (lf 97318524510375)) (node (lf 61029271330891) (lf 7305658333195195957270) (lf 61029271330891) (lf 61029271330891)) (lf 140204310192311)) (node (node (lf 1237139) (lf 8855419042361449857082) (lf 1237139) (lf 1237139)) (node (lf 1098979476296319140) (lf 17248698450) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 65427317907539) (lf 137450094542886) (lf 65427317907539) (lf 65427317907539)) (lf 2105593)) (node (node (lf 837756402579685514) (lf 9372063002007264231514) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 12685107371) (lf 7453286321284087955464) (lf 12685107371) (lf 12685107371)) (node (lf 14832853197) (lf 134156391448686) (lf 14832853197) (lf 14832853197)) (lf 3375457)) (node (node (lf 101716168335525) (lf 1157554856136638478) (lf 101716168335525) (lf 101716168335525)) (node (lf 5235081287) (lf 9002758783581515202574) (lf 5235081287) (lf 5235081287)) (lf 68727060930605) (lf 9371765730346996776988))) (node (node (node (lf 1155085) (lf 9372026949020989390894) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 1071947978161569825) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 8560181045397803286550) (lf 5436465229) (lf 5436465229)) (lf 9445854496202495295672)) (node (node (lf 47830836387863) (lf 9298239987019668127816) (lf 47830836387863) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 1044943973859000390) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 129753781469226) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408153)) (node (node (lf 10551816850933027094542) (lf 1157540562082611208) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4094009373) (lf 891789696731086860) (lf 4094009373) (lf 4094009373)) (lf 17114587351) (lf 3473785)) (node (node (lf 3892674603) (lf 2105364) (lf 3892674603) (lf 3892674603)) (node (lf 12101532535098123534344) (lf 8560235084195285319694) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 69276749652014) (lf 9150404808059149271080))) (node (node (node (lf 918828891648401546) (lf 9372080995515052818484) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16174686353) (lf 1157536166317735978) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 108862657576996) (lf 1728595) (lf 1728595)) (lf 68727732084845)) (node (node (lf 118209782145171) (lf 9298276018015710412876) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 1157555960211685458) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 8560181060790966075442) (lf 14564368585) (lf 14564368585)) (lf 3457325)) (node (node (lf 1351717) (lf 10805673996) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 111060070252556) (lf 4228309023) (lf 4228309023)) (lf 2105565) (lf 8043483056850111528976)) (node (node (lf 59926403915789) (lf 1044917583901630486) (lf 59926403915789) (lf 59926403915789)) (node (lf 6040420427) (lf 1062940778772611092) (lf 6040420427) (lf 6040420427)) (lf 111225898279994892218925104) (lf 8855401018067335692328)))) (node (node (node (node (lf 172045) (lf 7600977387255553949740) (lf 172045) (lf 172045)) (node (lf 8707709976289488437388) (lf 1044925282161328164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990906280989769868) (lf 16375513108) (lf 990906280989769868) (lf 990906280989769868)) (lf 139104664330421)) (node (node (lf 26939175854093) (lf 9372026953419035902006) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 1157559256599134258) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262711230484) (lf 8560090982201348735014) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 140204310388927)) (node (node (lf 12550660253) (lf 9298140915524447191126) (lf 12550660253) (lf 12550660253)) (node (lf 1531963) (lf 78074452492296) (lf 1531963) (lf 1531963)) (node (lf 14698569931) (lf 134154512400466) (lf 14698569931) (lf 14698569931)) (lf 3457353)) (node (node (lf 12215238823) (lf 747675612126429198) (lf 12215238823) (lf 12215238823)) (node (lf 2105533) (lf 8781325797102559870990) (lf 2105533) (lf 2105533)) (lf 65978214719560) (lf 7822230218754297856024))) (node (node (node (lf 109962438312073) (lf 7600977388355065577518) (lf 109962438312073) (lf 109962438312073)) (node (lf 96218744414351) (lf 891803994342080550) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929432590) (lf 7453250300183650320406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136356019486902)) (node (node (lf 1728659) (lf 9298276008120105762874) (lf 1728659) (lf 1728659)) (node (lf 31339772796951) (lf 15972810785) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 9002902911963730853926) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 981886983818330250) (lf 9372081028500401651824) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 138001528610995) (lf 127552476479496) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832803997) (lf 137455329034356) (lf 14832803997) (lf 14832803997)) (lf 3490145)) (node (node (lf 128105521160359) (lf 1157562552718147598) (lf 128105521160359) (lf 128105521160359)) (node (lf 117661570236615) (lf 8560090969007209201678) (lf 117661570236615) (lf 117661570236615)) (lf 68177238007852) (lf 8043564129339985739806))) (node (node (node (lf 42334217707533) (lf 7822239241346715402292) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670225) (lf 1098969577201500198) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 6272640672762163413028) (lf 5436448785) (lf 5436448785)) (lf 68727731871803)) (node (node (lf 47281013456919) (lf 9372081006510169096264) (lf 47281013456919) (lf 47281013456919)) (node (lf 135802102669479) (lf 1157559257941311558) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 137450362978346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773)) (node (node (lf 86441664369572614550765582) (lf 1157503178955145228) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107373) (lf 90169349013516) (lf 12685107373) (lf 12685107373)) (lf 778329) (lf 3416479)) (node (node (lf 102266259734699) (lf 141303082745876) (lf 102266259734699) (lf 102266259734699)) (node (lf 128107668906183) (lf 10066509844) (lf 128107668906183) (lf 128107668906183)) (lf 140203773255855) (lf 9371783751342576058408))) (node (node (node (lf 25840603766799) (lf 8855337975369133785142) (lf 25840603766799) (lf 25840603766799)) (node (lf 3892740147) (lf 1157555957527330858) (lf 3892740147) (lf 3892740147)) (node (lf 6040502355) (lf 129753378816036) (lf 6040502355) (lf 6040502355)) (lf 139105067245789)) (node (node (lf 963870386017198226) (lf 8043744299713359953998) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825655833) (lf 1157554862176436328) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 127556637229126) (lf 14564270233) (lf 14564270233)) (lf 3424565)) (node (node (lf 28590255439909) (lf 1157536164304470028) (lf 28590255439909) (lf 28590255439909)) (node (lf 12819325087) (lf 130851279847436) (lf 12819325087) (lf 12819325087)) (lf 1777825) (lf 6420241635954756255760)) (node (node (lf 130304007577771) (lf 1157559254720086038) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410282221707) (lf 909820588183601172) (lf 120410282221707) (lf 120410282221707)) (lf 9445818464107209818288) (lf 9298140890235679752232)))) (node (node (node (node (lf 1122313) (lf 9298086849239174463532) (lf 1122313) (lf 1122313)) (node (lf 61026184060971) (lf 1098968479837356068) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472298815628) (lf 1108013059601661972) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 69827109511223)) (node (node (lf 82209907429036952849072140) (lf 7896134307331279798330) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93091568025198314593222676) (lf 13288874054) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120960776315090) (lf 108862791794726) (lf 120960776315090) (lf 120960776315090)) (lf 9445881518900173848766)) (node (node (lf 12550643851) (lf 9372026971011221946454) (lf 12550643851) (lf 12550643851)) (node (lf 67624193450027) (lf 945830694041583624) (lf 67624193450027) (lf 67624193450027)) (node (lf 6241869909) (lf 130857453863016) (lf 6241869909) (lf 6241869909)) (lf 3359055)) (node (node (lf 57727649128487) (lf 1157522970298957838) (lf 57727649128487) (lf 57727649128487)) (node (lf 1450145) (lf 7453223274187839537166) (lf 1450145) (lf 1450145)) (lf 16175145161) (lf 9372080980121890029592))) (node (node (node (lf 11476770955) (lf 8855364992568851546158) (lf 11476770955) (lf 11476770955)) (node (lf 131404458746023) (lf 1157540564095877158) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 111060741341206) (lf 113813078204559) (lf 113813078204559)) (lf 66528440393833)) (node (node (lf 46731190542357) (lf 9371864833728054919240) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680295) (lf 16375881844) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 9003083055948826001446) (lf 135804250415303) (lf 135804250415303)) (lf 3547567)) (node (node (lf 10478164998020239958028) (lf 725156514947497992) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16845856947) (lf 135249057988616) (lf 16845856947) (lf 16845856947)) (node (lf 6376087583) (lf 8781713137456840015942) (lf 6376087583) (lf 6376087583)) (lf 3441009)) (node (node (lf 6789194545579406164104) (lf 91270269943828) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14362984647) (lf 127552879132686) (lf 14362984647) (lf 14362984647)) (lf 16175177901) (lf 8043708244528061857822))) (node (node (node (lf 95118293049483) (lf 8855355988668131672116) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702697) (lf 1157562554328760358) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 7305676355290286866468) (lf 14027448525) (lf 14027448525)) (lf 68177976049722)) (node (node (lf 87421443301523) (lf 9298086866831360507980) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 1157554860163170378) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 111062620389426) (lf 5973385289) (lf 5973385289)) (lf 3473695)) (node (node (lf 270367) (lf 738678858970333196) (lf 270367) (lf 270367)) (node (lf 12684992669) (lf 7305658327697637818380) (lf 12684992669) (lf 12684992669)) (lf 106390194915959185433296928) (lf 3359103)) (node (node (lf 1417261) (lf 141303753916436) (lf 1417261) (lf 1417261)) (node (lf 1044953874766045382) (lf 945846087204503572) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1144046262788145326) (lf 9371846801737359360040))) (node (node (node (lf 25290780835855) (lf 9371864823832450269238) (lf 25290780835855) (lf 25290780835855)) (node (lf 102816619585683) (lf 11945787425) (lf 102816619585683) (lf 102816619585683)) (node (lf 119861130461395) (lf 137449960325156) (lf 119861130461395) (lf 119861130461395)) (lf 9445872513899808129212)) (node (node (lf 31337759301653) (lf 9371909873022863589454) (lf 31337759301653) (lf 31337759301653)) (node (lf 8120639529) (lf 1157562558757945448) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905995) (lf 135253218738246) (lf 52232909905995) (lf 52232909905995)) (lf 3440955)) (node (node (lf 12148121765) (lf 1157555955514064908) (lf 12148121765) (lf 12148121765)) (node (lf 17114325167) (lf 7453376395475658784780) (lf 17114325167) (lf 17114325167)) (lf 1941737) (lf 8043564121643404345360)) (node (node (lf 130304812884139) (lf 765702107411333156) (lf 130304812884139) (lf 130304812884139)) (node (lf 119860593516682) (lf 11945787412) (lf 119860593516682) (lf 119860593516682)) (lf 68727597867061) (lf 9298275998224501112872)))) (node (node (node (node (lf 40134926082057) (lf 9150666019036560490540) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585067) (lf 1157518573862993958) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535523139599) (lf 7305649325995941199894) (lf 44535523139599) (lf 44535523139599)) (lf 69277286588470)) (node (node (lf 97316510998665) (lf 8043744288718243676218) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322573477) (lf 17248632906) (lf 134702322573477) (lf 134702322573477)) (node (lf 134155184308437) (lf 129753513033766) (lf 134155184308437) (lf 134155184308437)) (lf 1056889)) (node (node (lf 14698143883) (lf 9150666044325327929434) (lf 14698143883) (lf 14698143883)) (node (lf 11585104750433446281258) (lf 7748371176069194350600) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6241820701) (lf 130857722298476) (lf 6241820701) (lf 6241820701)) (lf 3473749)) (node (node (lf 57728185999369) (lf 1157536164438687758) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 91268994875406) (lf 1630279) (lf 1630279)) (lf 136904835670185) (lf 7379472334386467536924))) (node (node (node (lf 13624270987) (lf 9150548926545760272430) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1062940778772611105) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297862) (lf 130851950936086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 113643749955258445145505848)) (node (node (lf 46732801187861) (lf 8855401035659521736776) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 17249026170) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 108863060230186) (lf 135804116164759) (lf 135804116164759)) (lf 3440913)) (node (node (lf 990895282853224588) (lf 141296371138568) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8389107771) (lf 78074720927756) (lf 8389107771) (lf 8389107771)) (node (lf 14967070935) (lf 9224416983027188301898) (lf 14967070935) (lf 14967070935)) (lf 3539313)) (node (node (lf 1400875) (lf 141299189956628) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 135249460641806) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574767) (lf 9372080983420424912926))) (node (node (node (lf 112711552868493) (lf 8855392017465150701620) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 11409825834) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 7748434241857140441124) (lf 14027432137) (lf 14027432137)) (lf 1144052860663316666)) (node (node (lf 118208171548823) (lf 9371927886321861476428) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322663) (lf 1126010968322555978) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 130853829984306) (lf 14564384981) (lf 14564384981)) (lf 3506473)) (node (node (lf 1319071) (lf 765700456734605324) (lf 1319071) (lf 1319071)) (node (lf 4228341807) (lf 93467883945996) (lf 4228341807) (lf 4228341807)) (lf 2105567) (lf 8043465042451602014224)) (node (node (lf 59926403964965) (lf 10805755926) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 891803990382395412) (lf 1663051) (lf 1663051)) (lf 62129722695761) (lf 9371864816135868874792))) (node (node (node (lf 113811198713999) (lf 9371900852629469298742) (lf 113811198713999) (lf 113811198713999)) (node (lf 102266796662930) (lf 891810593559330866) (lf 102266796662930) (lf 102266796662930)) (node (lf 1744981) (lf 8781559996377811468324) (lf 1744981) (lf 1744981)) (lf 69826975227999)) (node (node (lf 101715094462601) (lf 9150666037728258162766) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 1157562559026380908) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439179) (lf 129755928952906) (lf 121510733439179) (lf 121510733439179)) (lf 3408193)) (node (node (lf 29689901285415) (lf 88520215658510) (lf 29689901285415) (lf 29689901285415)) (node (lf 1564861) (lf 765690004797292558) (lf 1564861) (lf 1564861)) (lf 1941669) (lf 8043708236831480463376)) (node (node (lf 103915460010125) (lf 1157522971775352868) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 1044932977064558612) (lf 59928551710733) (lf 59928551710733)) (lf 68177774944308) (lf 7600842279266732589100))))) (node (node (node (node (node (lf 106505) (lf 7379517379178834346028) (lf 106505) (lf 106505)) (node (lf 8707655931444491223180) (lf 1157533966891794468) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 15570108436) (lf 130306155323533) (lf 130306155323533)) (lf 16712114357)) (node (node (lf 927837191354310794) (lf 9298140897932261146678) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 64325524299827) (lf 1157552659529269298) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 7305676356389798494246) (lf 64327135158293) (lf 64327135158293)) (lf 140204578889951)) (node (node (lf 7969822190145161576584) (lf 9298239993616737894484) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 1157562559563251828) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356819) (lf 127557442535506) (lf 138003676356819) (lf 138003676356819)) (lf 3547567)) (node (node (lf 100067236446375) (lf 1157515273717448718) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548473) (lf 1071934784021889038) (lf 1548473) (lf 1548473)) (lf 66528037642281) (lf 8043492068447412797464))) (node (node (node (lf 92369178460297) (lf 7896026214343152943150) (lf 92369178460297) (lf 92369178460297)) (node (lf 131403519221931) (lf 11141390374) (lf 131403519221931) (lf 131403519221931)) (node (lf 52232104534031) (lf 8707610882799672016918) (lf 52232104534031) (lf 52232104534031)) (lf 139654621749462)) (node (node (lf 12013723795) (lf 9150566947541339553850) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 17248878696) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003847) (lf 8560181054193896308774) (lf 65426781003847) (lf 65426781003847)) (lf 2105585)) (node (node (lf 981871590655541386) (lf 9372081016405773746266) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 138001394393259) (lf 108860778528776) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 135255903092846) (lf 16980353243) (lf 16980353243)) (lf 3408225)) (node (node (lf 92919941079177) (lf 1157555955648282638) (lf 92919941079177) (lf 92919941079177)) (node (lf 5771952199) (lf 93468018163726) (lf 5771952199) (lf 5771952199)) (lf 62129722466349) (lf 9371864809538799108124))) (node (node (node (lf 3020038157) (lf 9372062977818008420398) (lf 3020038157) (lf 3020038157)) (node (lf 3288703017) (lf 1071947979437228070) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 8781541974282720559126) (lf 7583965263) (lf 7583965263)) (lf 2056315)) (node (node (lf 47832447000599) (lf 9372026963314640552008) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957927) (lf 1157552660871446598) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 130853293113386) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424537)) (node (node (lf 10551960966121102950414) (lf 1157552656710696968) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 8389107757) (lf 945832893064839180) (lf 8389107757) (lf 8389107757)) (lf 14967038111) (lf 3506553)) (node (node (lf 3892690987) (lf 141300532297748) (lf 3892690987) (lf 3892690987)) (node (lf 99135754527527676485877768) (lf 8781695092272004923406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 61580100878382) (lf 9371765736944066543656))) (node (node (node (lf 918828892453707914) (lf 8043618185729653817398) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 1157540564364312618) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 111061680865316) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672658419772)) (node (node (lf 118209782210711) (lf 9372062994310682837068) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 1157559258746617938) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 9003056040948131495986) (lf 16711885013) (lf 16711885013)) (lf 3457327)) (node (node (lf 3020234789) (lf 17248124940) (lf 3020234789) (lf 3020234789)) (node (lf 8523341879) (lf 115458116829196) (lf 8523341879) (lf 8523341879)) (lf 1810593) (lf 6346391609265000529936)) (node (node (lf 90671650296583557193433100) (lf 1157552657650221078) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6040436811) (lf 1071947978161569812) (lf 6040436811) (lf 6040436811)) (lf 132507192107217) (lf 9150548923247225389096)))) (node (node (node (node (lf 303117) (lf 8855355984270085161004) (lf 303117) (lf 303117)) (node (lf 1433647) (lf 1157552658589745188) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 16509747220) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1135043461982617780)) (node (node (lf 44531361898509) (lf 9372062982216054931510) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 1157560356110778418) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 8707664934791293583398) (lf 134704738771155) (lf 134704738771155)) (lf 9445881521099734106334)) (node (node (lf 14698143901) (lf 9371927891819419615318) (lf 14698143901) (lf 14698143901)) (node (lf 33539064487979) (lf 801715503818244104) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846119123) (lf 135254024044626) (lf 16846119123) (lf 16846119123)) (lf 3490121)) (node (node (lf 1384489) (lf 1157516373229092878) (lf 1384489) (lf 1384489)) (node (lf 1515697) (lf 6567779558648170446862) (lf 1515697) (lf 1515697)) (lf 65978214719528) (lf 9371765728147973521432))) (node (node (node (lf 900812294652559497) (lf 8855355985369596788782) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131403384971431) (lf 1157533967026012198) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967755) (lf 97866601611286) (lf 131405666967755) (lf 131405666967755)) (lf 1144050661371592886)) (node (node (lf 14161436819) (lf 9372062984415078187066) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508531) (lf 15972966510) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441748167) (lf 8560235097389424853030) (lf 119311441748167) (lf 119311441748167)) (lf 3482023)) (node (node (lf 981886983952547978) (lf 9372081032898448162936) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 16845889723) (lf 129751499767816) (lf 16845889723) (lf 16845889723)) (node (lf 16980353181) (lf 137455463252086) (lf 16980353181) (lf 16980353181)) (lf 3514795)) (node (node (lf 128104447402121) (lf 141297310679060) (lf 128104447402121) (lf 128104447402121)) (node (lf 117661570236615) (lf 108861181181966) (lf 117661570236615) (lf 117661570236615)) (lf 61579966644268) (lf 7822230222052832739358))) (node (node (node (lf 5167751181) (lf 8043600170231632674868) (lf 5167751181) (lf 5167751181)) (node (lf 7583703081) (lf 1157559255793827878) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 91270471270436) (lf 7583965257) (lf 7583965257)) (lf 69827243499579)) (node (node (lf 387339256781275159) (lf 7822347340931912024140) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 135802102669463) (lf 1157560357452955718) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 8781541985277836836906) (lf 1777753) (lf 1777753)) (lf 3440925)) (node (node (lf 10671546511) (lf 88520081440780) (lf 10671546511) (lf 10671546511)) (node (lf 16980091067) (lf 7305649320498383061004) (lf 16980091067) (lf 16980091067)) (lf 778273) (lf 3473789)) (node (node (lf 95669055742090) (lf 130849265950740) (lf 95669055742090) (lf 95669055742090)) (node (lf 119310502125705) (lf 11006148628) (lf 119310502125705) (lf 119310502125705)) (lf 139654084813006) (lf 7600959370658021179432))) (node (node (node (lf 43432789811215) (lf 9150485880549023481910) (lf 43432789811215) (lf 43432789811215)) (node (lf 3892756531) (lf 1157559256062263338) (lf 3892756531) (lf 3892756531)) (node (lf 120410953392339) (lf 130852890460196) (lf 120410953392339) (lf 120410953392339)) (lf 139105067180253)) (node (node (lf 963870386419851410) (lf 8855401038958056620110) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8120639543) (lf 1157555961688080488) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 129755660517446) (lf 16711884953) (lf 16711884953)) (lf 3506487)) (node (node (lf 99517413531813) (lf 945844441829752844) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 134149814779916) (lf 12819292335) (lf 12819292335)) (lf 2105553) (lf 7600833256674315042832)) (node (node (lf 103915460059301) (lf 1157560354231730198) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416439435) (lf 945849385739436052) (lf 120410416439435) (lf 120410416439435)) (lf 9445818463007429755056) (lf 9371927866530652176424)))) (node (node (node (node (lf 22541666230281) (lf 9371873825534146887724) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637770743847) (lf 1157559255659610148) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 1126027458379579412) (lf 1695823) (lf 1695823)) (lf 66528440148023)) (node (node (lf 82209907429036952849072136) (lf 8043708259921224646714) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101716973740197) (lf 13288611910) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854716114) (lf 111061815083046) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2105473)) (node (node (lf 14698373277) (lf 9298276023513268551766) (lf 14698373277) (lf 14698373277)) (node (lf 67623924949035) (lf 82472499068936) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869901) (lf 134155988795496) (lf 6241869901) (lf 6241869901)) (lf 3490127)) (node (node (lf 31338833174537) (lf 10805690382) (lf 31338833174537) (lf 31338833174537)) (node (lf 2105521) (lf 7748371179367729233934) (lf 2105521) (lf 2105521)) (lf 16712016073) (lf 6346391615862070296604))) (node (node (node (lf 13624254603) (lf 9150512897748741242926) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 1044926379994693665) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717199) (lf 115458787917846) (lf 131405532717199) (lf 131405532717199)) (lf 66528440295513)) (node (node (lf 3556974613) (lf 8855365006862502707272) (lf 3556974613) (lf 3556974613)) (node (lf 34638307680279) (lf 16375619700) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609976631495) (lf 97867943788586) (lf 122609976631495) (lf 122609976631495)) (lf 3383707)) (node (node (lf 85837127663781805736230924) (lf 1157502079175065608) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16845856939) (lf 137448081276936) (lf 16845856939) (lf 16845856939)) (node (lf 8523604055) (lf 9076870049835984470086) (lf 8523604055) (lf 8523604055)) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 141298384551956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 129751902421006) (lf 1646665) (lf 1646665)) (lf 1135039063399170220) (lf 8043735266125826129950))) (node (node (node (lf 112710479093899) (lf 9371864822732938641460) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702673) (lf 801734202965245994) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 97867541135396) (lf 14027448521) (lf 14027448521)) (lf 69277487677498)) (node (node (lf 100615582834835) (lf 8855392030659290234956) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 1157555959674814538) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901717) (lf 115460666966066) (lf 8120901717) (lf 8120901717)) (lf 3490079)) (node (node (lf 270365) (lf 1157515273583230988) (lf 270365) (lf 270365)) (node (lf 16980091053) (lf 7453232280287582666764) (lf 16980091053) (lf 16980091053)) (lf 1827037) (lf 3383707)) (node (node (lf 26941055131685) (lf 1157515274254319638) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211819656) (lf 1044925280483049492) (lf 972891882211819656) (lf 972891882211819656)) (lf 139654017433774) (lf 7822338313941447966760))) (node (node (node (lf 42884040622095) (lf 7896134305132256542774) (lf 42884040622095) (lf 42884040622095)) (node (lf 102266796671155) (lf 11946696754) (lf 102266796671155) (lf 102266796671155)) (node (lf 117661972979858) (lf 7453376408669798318116) (lf 117661972979858) (lf 117661972979858)) (lf 9445872510601273245884)) (node (node (lf 84628054252200188107210772) (lf 8855419053356566134862) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639513) (lf 1157555961956515948) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 137452242026566) (lf 67626072694859) (lf 67626072694859)) (lf 3506491)) (node (node (lf 98967590600869) (lf 1157559254048997388) (lf 98967590600869) (lf 98967590600869)) (node (lf 516145) (lf 8560181039900245147660) (lf 516145) (lf 516145)) (lf 2007273) (lf 9371765723749927010320)) (node (node (lf 130303739125901) (lf 1157518573728776228) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 891810587452260372) (lf 1679437) (lf 1679437)) (lf 66528305913909) (lf 9372062974519473537064)))) (node (node (node (node (lf 92919001391241) (lf 9372026947921477763116) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026049810447) (lf 801731996492808225) (lf 61026049810447) (lf 61026049810447)) (node (lf 52232104534087) (lf 7748371183765775745046) (lf 52232104534087) (lf 52232104534087)) (lf 65978684325942)) (node (node (lf 7674638256168252850316) (lf 9150548933142830039098) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 846777897163571364) (lf 14093533217) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1761367) (lf 130853024677926) (lf 1761367) (lf 1761367)) (lf 1056881)) (node (node (lf 14698373279) (lf 9298239996915272777818) (lf 14698373279) (lf 14698373279)) (node (lf 103916399648939) (lf 91268592222216) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369933) (lf 134156257230956) (lf 8389369933) (lf 8389369933)) (lf 3359067)) (node (node (lf 89464347826477860678582280) (lf 945844441963970574) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 47834058006599) (lf 7305658328797149446158) (lf 47834058006599) (lf 47834058006599)) (lf 1117024664621220008) (lf 7527055294175667142684))) (node (node (node (lf 1400971) (lf 9371909855430677545006) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715618958) (lf 1062940782329954342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8191291231262545068174) (lf 134150485868566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 113643749955257345633878072)) (node (node (lf 5704687637) (lf 9150548940839411433544) (lf 5704687637) (lf 5704687637)) (node (lf 65424633258007) (lf 1157536168196784198) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068487) (lf 111062083518506) (lf 135804653068487) (lf 135804653068487)) (lf 3457297)) (node (node (lf 1302559) (lf 801729253485199368) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 8559928838321111941132) (lf 4094074925) (lf 4094074925)) (node (lf 14967070927) (lf 9003083075740035301450) (lf 14967070927) (lf 14967070927)) (lf 3408249)) (node (node (lf 32438747504683) (lf 270356) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745161) (lf 137448483930126) (lf 57730333745161) (lf 57730333745161)) (lf 62129856700463) (lf 7822230227550390878248))) (node (node (node (lf 112711552966797) (lf 9150539922645040398388) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 17248370730) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 8560090981101837107236) (lf 14027432081) (lf 14027432081)) (lf 138555311210682)) (node (node (lf 118209782161559) (lf 9150666036628746534988) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 1157562556744679498) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 134152364916786) (lf 14564384969) (lf 14564384969)) (lf 3522857)) (node (node (lf 1319069) (lf 1157518572118163468) (lf 1319069) (lf 1319069)) (node (lf 4228341791) (lf 97865930522636) (lf 4228341791) (lf 4228341791)) (lf 1826977) (lf 5829873768000938803216)) (node (node (lf 59927477723179) (lf 1157533965952270358) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033081294923) (lf 909818389160312852) (lf 50033081294923) (lf 50033081294923)) (lf 62129722695729) (lf 7896134297435675148328))) (node (node (node (lf 783713206245908618) (lf 8855401025763917086774) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 1157533967831318578) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 8707809048879858073636) (lf 64327403610195) (lf 64327403610195)) (lf 69826975227967)) (node (node (lf 119307280507017) (lf 9298239990318203011150) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622839) (lf 1099009158747635745) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 130855440597066) (lf 138003542139091) (lf 138003542139091)) (lf 3440961)) (node (node (lf 3087335463) (lf 141296773791758) (lf 3087335463) (lf 3087335463)) (node (lf 1564857) (lf 801718802353127438) (lf 1564857) (lf 1564857)) (lf 2007205) (lf 8043735258429244735504)) (node (node (lf 130303739076749) (lf 11006148641) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285802504204) (lf 1062947375842476052) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 65978550091828) (lf 8855220876281263800364))))) (node (node (node (node (node (lf 172041) (lf 9371765739143089799212) (lf 172041) (lf 172041)) (node (lf 8707709976289488486540) (lf 1157536165915082788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 15838576660) (lf 130306960629901) (lf 130306960629901)) (lf 16980549845)) (node (node (lf 1187857) (lf 9150666024534118629430) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 1157554858552557618) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045589) (lf 97867675353126) (lf 64327672045589) (lf 64327672045589)) (lf 140204578824415)) (node (node (lf 972878685320454280) (lf 9372026969911710318676) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622825) (lf 1157562559697469558) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 129756465823826) (lf 14967070931) (lf 14967070931)) (lf 3375433)) (node (node (lf 11678318759) (lf 747675606019481614) (lf 11678318759) (lf 11678318759)) (node (lf 1548465) (lf 82472901722126) (lf 1548465) (lf 1548465)) (lf 62129453998121) (lf 7379472332187444281368))) (node (node (node (lf 109961364504713) (lf 9150404811357684154414) (lf 109961364504713) (lf 109961364504713)) (node (lf 131403519221927) (lf 17248337958) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556239) (lf 8781397859094644441110) (lf 61028197556239) (lf 61028197556239)) (lf 139654621749430)) (node (node (lf 14161207443) (lf 9298239979323086733370) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520925860) (lf 15838748780) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 8707755006783841157158) (lf 47834326425623) (lf 47834326425623)) (lf 3375365)) (node (node (lf 981886983952629906) (lf 9298276037806919712880) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 16845873339) (lf 111059801817096) (lf 16845873339) (lf 16845873339)) (node (lf 14832804045) (lf 137454926381166) (lf 14832804045) (lf 14832804045)) (lf 3440993)) (node (node (lf 128104447402149) (lf 1157559254183215118) (lf 128104447402149) (lf 128104447402149)) (node (lf 5772001351) (lf 97866064740366) (lf 5772001351) (lf 5772001351)) (lf 68726792233005) (lf 9372026939125384740892))) (node (node (node (lf 24740957921293) (lf 9372080992216517935150) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288702993) (lf 1157555957258895398) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 9224281846451064619030) (lf 5436448841) (lf 5436448841)) (lf 69827377979483)) (node (node (lf 47832447049751) (lf 9298276015816687157320) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669491) (lf 1157554859894734918) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 134151828045866) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490073)) (node (node (lf 10551960982613844549654) (lf 1157554855733985288) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8389107741) (lf 82472767504396) (lf 8389107741) (lf 8389107741)) (lf 17114587343) (lf 3375485)) (node (node (lf 102816082665643) (lf 141300800765972) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532535098593320968) (lf 9003083042754686468110) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 69276682272814) (lf 8043618178033072422952))) (node (node (node (lf 918828892453732493) (lf 9297996782744185028662) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 32439284441139) (lf 1157552658992398378) (lf 32439284441139) (lf 32439284441139)) (node (lf 5772050515) (lf 115459727441956) (lf 5772050515) (lf 5772050515)) (lf 114852675792889672658288700)) (node (node (lf 819742003801809042) (lf 9372081008709192351820) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9076653869361651826838) (lf 1157560358258262098) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368537) (lf 111063962566726) (lf 14564368537) (lf 14564368537)) (lf 3375413)) (node (node (lf 3557105701) (lf 891801246301208588) (lf 3557105701) (lf 3557105701)) (node (lf 12819325111) (lf 127552744914956) (lf 12819325111) (lf 12819325111)) (lf 1777873) (lf 7526983229984559317008)) (node (node (lf 90673421238059478307602444) (lf 1157554856673509398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120410416455883) (lf 11408850964) (lf 120410416455883) (lf 120410416455883)) (lf 132507191877809) (lf 9371909852132142661672)))) (node (node (node (node (lf 303125) (lf 9371864818334892130348) (lf 303125) (lf 303125)) (node (lf 26941189349415) (lf 1157554857613033508) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 16778215444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023543)) (node (node (lf 26939175854089) (lf 9372080996614564446262) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337380) (lf 1157562555134066738) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206611) (lf 8781451911086266007590) (lf 134705007206611) (lf 134705007206611)) (lf 9445881521099733975230)) (node (node (lf 12550643859) (lf 9150666042126304673878) (lf 12550643859) (lf 12550643859)) (node (lf 34638576115755) (lf 9126969352) (lf 34638576115755) (lf 34638576115755)) (node (lf 16846119115) (lf 137453047332946) (lf 16846119115) (lf 16846119115)) (lf 3539273)) (node (node (lf 57727112241189) (lf 1157518572252381198) (lf 57727112241189) (lf 57727112241189)) (node (lf 1515681) (lf 90169483231246) (lf 1515681) (lf 1515681)) (lf 61579698176040) (lf 9371864807339775852568))) (node (node (node (lf 9597722763) (lf 7896134300734210031662) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746027) (lf 909818394999078950) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405666967751) (lf 7453286328980669349910) (lf 131405666967751) (lf 131405666967751)) (lf 139654554370230)) (node (node (lf 1946361877) (lf 9372080998813587701818) (lf 1946361877) (lf 1946361877)) (node (lf 65424767508519) (lf 17248927854) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 8781596026274342125606) (lf 135804250415315) (lf 135804250415315)) (lf 3514795)) (node (node (lf 1286173) (lf 141303082745889) (lf 1286173) (lf 1286173)) (node (lf 12550824107) (lf 130851011411976) (lf 12550824107) (lf 12550824107)) (node (lf 6376087639) (lf 8781560015069509140550) (lf 6376087639) (lf 6376087639)) (lf 3539297)) (node (node (lf 97318121808009) (lf 141298250317844) (lf 97318121808009) (lf 97318121808009)) (node (lf 13826064583) (lf 111060204470286) (lf 13826064583) (lf 13826064583)) (lf 68177036410924) (lf 7600977379558972555294))) (node (node (node (lf 42334217805837) (lf 9371765743541136310324) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 1107976778603741222) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 8707610890496253411364) (lf 5436416017) (lf 5436416017)) (lf 69277555056730)) (node (node (lf 47282624069655) (lf 8855365009061525962828) (lf 47282624069655) (lf 47282624069655)) (node (lf 105015642841255) (lf 1157562556476244038) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 9002920928561263624234) (lf 5973401673) (lf 5973401673)) (lf 3359007)) (node (node (lf 12819095695) (lf 141296639574028) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 7748371178268217606156) (lf 12685058221) (lf 12685058221)) (lf 761937) (lf 3506557)) (node (node (lf 102266125508746) (lf 141303216979988) (lf 102266125508746) (lf 102266125508746)) (node (lf 128106595147913) (lf 891802890870751252) (lf 128106595147913) (lf 128106595147913)) (lf 139654084812974) (lf 7896107275837910876200))) (node (node (node (lf 43433863553039) (lf 9371846809433940754486) (lf 43433863553039) (lf 43433863553039)) (node (lf 102816619602099) (lf 1157560355573907498) (lf 102816619602099) (lf 102816619602099)) (node (lf 118211795902611) (lf 134151425392676) (lf 118211795902611) (lf 118211795902611)) (lf 139105067180221)) (node (node (lf 1253401) (lf 9150548944137946316878) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 1157559260223012968) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 130855172161606) (lf 1794139) (lf 1794139)) (lf 3359035)) (node (node (lf 11611218085) (lf 1157552656979132428) (lf 11611218085) (lf 11611218085)) (node (lf 12819292319) (lf 135249326424076) (lf 12819292319) (lf 12819292319)) (lf 1712289) (lf 7527055287578597376016)) (node (node (lf 95119232770189) (lf 1157562553255018518) (lf 95119232770189) (lf 95119232770189)) (node (lf 113263389532298) (lf 1044928579017981972) (lf 113263389532298) (lf 113263389532298)) (lf 2007157) (lf 9298239969427482083368)))) (node (node (node (node (lf 40133852274697) (lf 9298122878036193493036) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841409253391) (lf 1157560355171254308) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 6567779563046216957974) (lf 44535523139655) (lf 44535523139655)) (lf 69826975031351)) (node (node (lf 82209907429036952849055752) (lf 9298086856935755857978) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103915996995749) (lf 17248600134) (lf 103915996995749) (lf 103915996995749)) (node (lf 134154915848402) (lf 115459861659686) (lf 134154915848402) (lf 134154915848402)) (lf 1056895)) (node (node (lf 12550660243) (lf 9372062999808240975958) (lf 12550660243) (lf 12550660243)) (node (lf 11585104751533025091634) (lf 90169080578056) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8389369947) (lf 135255500439656) (lf 8389369947) (lf 8389369947)) (lf 3375445)) (node (node (lf 57727112241161) (lf 17248141326) (lf 57727112241161) (lf 57727112241161)) (node (lf 2105505) (lf 8707601871202370748430) (lf 2105505) (lf 2105505)) (lf 16712016041) (lf 7600770212876601507868))) (node (node (node (lf 1171595) (lf 9298086850338686091310) (lf 1171595) (lf 1171595)) (node (lf 7010555477762724118670) (lf 1044926381672955942) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491847) (lf 127553416003606) (lf 131406606491847) (lf 131406606491847)) (lf 66528440295481)) (node (node (lf 5704458261) (lf 9150512912042392404040) (lf 5704458261) (lf 5704458261)) (node (lf 65425170161715) (lf 17248977012) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804116164807) (lf 7305712387385840779306) (lf 135804116164807) (lf 135804116164807)) (lf 3375377)) (node (node (lf 12684861581) (lf 725157614459142152) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150620029098) (lf 8560235080896750436360) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376054815) (lf 9224444002425929318470) (lf 6376054815) (lf 6376054815)) (lf 3482023)) (node (node (lf 8560118009301034123400) (lf 93469293232148) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874311) (lf 130851414065166) (lf 57729796874311) (lf 57729796874311)) (lf 1957999) (lf 9371909846634584522782))) (node (node (node (lf 95118293082253) (lf 8855364995867386429492) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 1157522972178006058) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 7305712384087305895972) (lf 16174948559) (lf 16174948559)) (lf 139654890217690)) (node (node (lf 118207768879251) (lf 9150539935839179931724) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418967) (lf 1098989370558283850) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901705) (lf 127555295051826) (lf 8120901705) (lf 8120901705)) (lf 3522847)) (node (node (lf 270361) (lf 747686058225090572) (lf 270361) (lf 270361)) (node (lf 16980091037) (lf 8781397853597086302220) (lf 16980091037) (lf 16980091037)) (lf 1827033) (lf 3408255)) (node (node (lf 59926672416811) (lf 1157516373765963798) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 765703198936973332) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1974385) (lf 8855355982071061905448))) (node (node (node (lf 42884040736783) (lf 8855364996966898057270) (lf 42884040736783) (lf 42884040736783)) (node (lf 100067639189650) (lf 11946434610) (lf 100067639189650) (lf 100067639189650)) (node (lf 119860996235410) (lf 7748524313849688014884) (lf 119860996235410) (lf 119860996235410)) (lf 2089087)) (node (node (lf 84628054252200188107210760) (lf 9298140911126400680014) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416639157) (lf 1157559260491448428) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844770185298) (lf 115462277578826) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3522875)) (node (node (lf 1368103) (lf 1125988426924900364) (lf 1368103) (lf 1368103)) (node (lf 499745) (lf 8781541968785162420236) (lf 499745) (lf 499745)) (lf 1908901) (lf 7600977371862391160848)) (node (node (lf 97318390243469) (lf 801730896981164065) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162635) (lf 909824986230177812) (lf 59928820162635) (lf 59928820162635)) (lf 68727329169461) (lf 9372080988917983051816)))) (node (node (node (node (lf 110511187435657) (lf 9372080991117006307372) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 801732003941990438) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 8707601875600417259542) (lf 61028197556295) (lf 61028197556295)) (lf 69277219209270)) (node (node (lf 7674638256168252850312) (lf 9298122885732774887482) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9002857885867424759972) (lf 14094180434) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254355) (lf 134151559610406) (lf 65426915254355) (lf 65426915254355)) (lf 2105599)) (node (node (lf 14698373267) (lf 9372026973210245202010) (lf 14698373267) (lf 14698373267)) (node (lf 12685107379) (lf 93467615510536) (lf 12685107379) (lf 12685107379)) (node (lf 8389369885) (lf 135255768875116) (lf 8389369885) (lf 8389369885)) (lf 3391835)) (node (node (lf 89464347826477860678565896) (lf 1157540562485264398) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 47284235075655) (lf 8560036925811680657422) (lf 47284235075655) (lf 47284235075655)) (lf 1941613) (lf 7600842270470639566876))) (node (node (node (lf 1663115) (lf 9371927869829187059758) (lf 1663115) (lf 1663115)) (node (lf 3288719401) (lf 1062940780182470694) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297806) (lf 135249997512726) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9445854497302812229816)) (node (node (lf 1237015) (lf 9371909869724328706120) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 1157540566243360838) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 115460130095146) (lf 135804116066455) (lf 135804116066455)) (lf 3490065)) (node (node (lf 34636696838159) (lf 10805641224) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074909) (lf 9002650696090946486284) (lf 4094074909) (lf 4094074909)) (node (lf 17114587355) (lf 9224471026222716846154) (lf 17114587355) (lf 17114587355)) (lf 3424633)) (node (node (lf 31888924573739) (lf 1318932) (lf 31888924573739) (lf 31888924573739)) (node (lf 12101532535098593321030) (lf 8560181040999756775438) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 69826438094895) (lf 7379517376979811090472))) (node (node (node (lf 774704907479523466) (lf 9298239976024551850036) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879653521) (lf 1157533967294447658) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 8707664933691781955620) (lf 16174948553) (lf 16174948553)) (lf 139654822838458)) (node (node (lf 100615985488019) (lf 9298239989218691383372) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 1157552661676752978) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 135251876560946) (lf 16711885015) (lf 16711885015)) (lf 3375405)) (node (node (lf 1319065) (lf 801729253753634828) (lf 1319065) (lf 1319065)) (node (lf 8523341883) (lf 7305712370893166362636) (lf 8523341883) (lf 8523341883)) (lf 1810649) (lf 6420169578360718196752)) (node (node (lf 59926403964941) (lf 1157536164975558678) (lf 59926403964941) (lf 59926403964941)) (node (lf 49483258363979) (lf 945847186716147732) (lf 49483258363979) (lf 49483258363979)) (lf 111225898279995991998988336) (lf 8855364989270316662824))) (node (node (node (lf 927828394321764490) (lf 9150548930943806783542) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339638579237) (lf 909824992068845618) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369429) (lf 8781596025174830497828) (lf 48933972369429) (lf 48933972369429)) (lf 115457138711704186097745982)) (node (node (lf 828750302635278472) (lf 9372026966613175435342) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 1157560360137310318) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 134153975529546) (lf 14832853203) (lf 14832853203)) (lf 3473729)) (node (node (lf 3624206375) (lf 1157507577135939598) (lf 3624206375) (lf 3624206375)) (node (lf 1564849) (lf 9529622542) (lf 1564849) (lf 1564849)) (lf 134156258181284) (lf 9371909838938003128336)) (node (node (lf 130304812884109) (lf 11007172644) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 13288128532) (lf 114912724082829) (lf 114912724082829)) (lf 68177573347380) (lf 9297942734051098345516))))))
set_option maxRecDepth 524288 in
private def p26213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8435285b50b3e1a8c34f88e511ce238434a82f3049a161439980570f4a147c1a38e250cd215443a685e3111b1ab439a47338d461a7c47286a511c2161412682f30b3e1a542b4839707221de422885e30e661aac39f863d09b2222e083878e90f71a841c886a50b6a07f41c5886f8bde0a9a427c39107160a9a403c3950716082c0198202825f04bc0e985a3008e019c4b8478d8d4a1a8c5778a1503621672385c7370e15017602e878d0f8b15a42b1849a80bb15d402e47a3853a1dd62b4839707223554081405d8bde1a7c352888b0d46223470e886f0b06135c70b86a1111e15b42b18aeb0b46168440388730826010c02d805d0eea1e8c71982f305e21f14427816d1c351e36350869f111e1a8c446887b0be21a944458e1d10de160c70b856d0ac60e441c58e2110e6104c021878d0aea2bdc2d1880700b601743ba87a31c6a0bcc1788e190f891e362b1856d1c2e1a7c350888f0d4a222c70e886f1c4221cc2098043081200d4351888d0b0615a41cb839107162bac2d1880700b601743ba87a31c6a0bcc17a82f10f8a1e34427816d0006040c052829c9c4316845544e1d9c2e1a7c351888d0d4a222c350888f0ada15a471580131c3a21cc2d08e2110f617c457b857507b1388671580130ad215b41ea869f0d4a222c350888f1c3a21cc2d08e170ac60e5c1c889cb020e124c3c680f113ce029c25c80ea9c3b38ac009856d0ad2158c70e83d90aea126a70ec69f0d4a222c70e87c51c56004c350888f0ad20e5c1c88e2d0b4638844034e2d8d421a7c44786a3111a21ec2f886a5111638743e285851c2e2bac2ba8af69c3b38ac009856d0ad238742c083d89c3f028c0014e1d9c3a385c2cc8aea9c3b38ac0098e170d3e1a9444586a1111e15b42b485630b4638bc4038e1d0eea104c1ec804300ba16043d18e3510f6387c7168e329c3f38ac009869f0d4622342b483970722136470f4e338d421a7c44783470a3e0564351888d0d2a38ca71ac6a10d3e223c1a3851f02b21a8c44686950be21354719c63d1c661cf2718c03f000538ae70b869f0d4a222c350888f0ada158c71885a30b42201c43984130086016c02e87750f460564127851f068e38ac35c8e338d521b2c0994e2f8d3e1a8c4468569072e0e4417a8e2f1c3d38ae021805b0eea05647154e319c2e2aa2717c2f305ea1f14011878c9c5b17bc24d4e2b88a2025a714c24f08a2178a713c3410cd138961a3851f0c7a19a439e8e238e961d22710ce1d0eea005470fc1070f1938762b68397072a016c0504e1b941a003c4e44e199c32213a70bc5791c2e1a7c351888d0d42223c1c8838b0af60a7c4278e0b8be62a2c7058a149c2f385c1c8838b015a09dc2bd82a69c3305b41534e178af21a7c351888d0d42223c2b48563092221ec70ac5f1156d274e4e98633139136966d2873c9c2729a44b881d9141d38462b18397071604ea707c03d0005383605580029c170a1c4e84e09866637ba703cacf083e2c02702c0370259380e0908e01823e000a091c333024537fe350869f0a1a195a6fec2b9030137ee25c83b29bf302ac6fbc037000537d634d84d10a5e154a6ecc55b0d3e37626f9c577179937c601880629bdf02a413d4ded8002073a6e7c5531b9e122a340c5530d0237243914deb806a000a6f4c0ab0925044e08781130005379e12882069bcb00c4001412989c61252093c1290002049a2f6c6a508be17b24b2c96312ca0e626f1c55b0aba0e626f0c6a50bd9377e37d83789bbb129c1d04ddb8bb217126e5cdcb06f137662e784409baf00c402f4dd5862a09b26e9c6b30e5d37460c182de9b9f1c943a587188e571abc39585529b9b155c21e4dcb8df237263aa87529b8f1d2c3744dc5940627fc1cc4dc386560b3c13a4dc186560b3c13d495392aa254c1cc4dbf84b20d3c0b682009b7b057c082856907311b3609a82930d9a1bae3a086ea9b7715ec20440ff82be03fa6dcc421074526d64d989b50731295e52b8a55073136de34485ce9437286450d83989b6b0aa4106818a9b330aa46cc49b9936e26e41cc410582be04126d9c007180136c60028b409b5f001c5f34dad896e11e26d5c7550ddd36a619881d09b4f1a0c31746818d2e1a026d2c74b0d95368e34e85e106f21cd439b86fe9b431a6434e85aa8e631d2c398471d8aa61c743aa87229b3f00cc0f7805e9b3b1d543894d9b842e07026ccc30b04f5365e1858d8c9b2b085c0be4d938d4a1a8434f89030b7623f24c7c219043e263a6c8c56d072e0e5402d809c9b1f02b40014d8d842e07124b5c9c7001625aa6c5c41507c9361e35286a31b0d362621083e4910f1a9435185870b12221a6c3c5870b12243a6c2c0a70005360e25283a69b03003c4e748778b7e16ec43b4d7f893a11aa6bec21f030135ee0c7817e9af30f946bbc415076535d601c80029ae71a8c34f83910706189431384bb05bd35c605c89d09adf0fec1f14d6d857227b26b5c2bb04d935a6144826a9acf0a2c1354d65805e0202422c6171089358e30a89009ac306346afc1d302e93576351869f096e18926adc02f1ab302640404d57815a09ea6aac0a50005354e017800290431a8c3508821106a17cc41b4d5191f216ec47a4d4f8c4a0b5c2614d4d883e0e9a6a5c6a50d3e08b42e74d4985aa189a6a3c44d049a161c2f04d458ada15a46a1c3a907a5) (q (ReplayFast.packedGroup 6 0x2a5c1dd8aa4851f2a2c526839107060a3c4f546af8d5e055c36380f8851f0b7c14746bb8d4a1a7c35d85830d891aee352869f0d762312356c6ad0d791c8635987208f1f1d54367477981f221ec09a474d8552187a371c6a30d3e1b8a398c2bd00b91b8e25f86248ccb0e541c5820b100e0182085c6a50d421a7c085866512551b7e5438af907220e0c49846cd81421e02362c5890fe11aee2c287d2803300644a246ab89861892332c5a5103d1526350869f0d4a24ac2b68397072a0e2c050820b0f06207c02585a512e10d16173827682171a9434f810a80371a94351859d0d3e24a43c887f1118a162400d894486372a346b68a50821716842d3881c8127042c2ba809283fb0e441c180a305c5024e2a48345012607f434f86a511c21a84473831b0b46203c40386a311ca15a42b1839107160a9c3ba849510aa1e3c46c85e38be635c22a4c345012607f434f86a511c21a84473831b0b46203c4038d8e868b1a7c35088e701261a8c472839107160a7c7058854863707f40498249941e003c4e5412f812607f4352869f11c21a84473838b072a082c40782490ef204bc70887a4851f0ae402e4249812607f4352869f11c21a84473838b072a082c40785a31c2615b41cb809d0072000c34f81fd0d4a238435088e707160e54049820b101e168c5078391139602a41478a868217092404981fd02160c464038002849302a4351869f11ca1a9447082490fb616145428093141a0e441c589c9051f0a74147424981261a8c34f88e50d4a23840858395072206e412488b30b0628340fe838b100e000c05489c9053a2a14147c28710a909260fe838b072a024c10588070d3e000c02180131c2e080c0dd86a311ca1a8447386a511c21a541c883830042008c3bc80610f1e05641278451012e136417a86b70d761ad435586ef0d8a1cfc07b8639017e183c054811302220a74171889111b6215402e833b04ce192c18d410b812607f434f86a311ca1a8447386a511c20e541c8880f0b462bac2c1858511661f6c0dc80210ef204bc3d28df11c21024e0fe869f0d46239435088e70d4a238404987db0b0a042c40785a30aee2baa085c1730215079e0018271054104fe18581c282171a8c34f88e50d4a238404987db0b0a1a8447388550be615f42bb8aee8127199402181630d3e1a8c47286a111ce1a944708695012622cc2268583021605bc407410b8492168c1a281e70bc61cc437040938cca010c0b1869f0d42239c35288e10216004c010877902b2093c22880970d721aa4370809310aa05b440785a3068a079a049c69f0216008c3c780210ef21a8c47286a111ce17cc049410b8cca1a7c35188e50d42239c2b4856307220e2c08585ef0be617c442a88d9092a0a84086c0311b1d042e332804302c61a8c34f88e50d42239c2b68569072e0e541c8810b0ef2027c017810d0f4a019428f834702da2154178813f0162222a09fc1550d9904362b68395072e027c03486650086058c0fe869f0d42239c35288e10d2a15a41c88057101e09242d18345125e251c0f386df0dc61ad435686cf0e9a041c4e586690f1e03c42a489e7028a05343d8410b8cca021c085816d1be1042e34f8569072e0e4442a888b01271a8c34f88e505e21a8447383410d4a238412781590cca058c34a83910706136404980b10f4a00c409f86a90dd21d24147826502160de437e86ab0e7e18e4307811300062244051826705c60172085c69f0d42239c34a8dc70f62042c086889111b60c4428b86669b8f1a7c1ae8e1c827f1a8c34f88e505e21a8447383410d4a238412781590d2a1bec1bc811300062244084835d0f61024e351869f11ca136417886a111ce0d0435288e108a2093c0ac86650086058c34a855b072e0e0c14986e90d521ae436186fb012603d41bc8069017e04fc0a887b08ccb058c0fe86a30d3e239435088e70d4a23842b48563072e0e541c8838b0cca16042c1858511661f6c71687791c5e0564715820702da21541a0813b0f4a371c0db81070f1e352c05889cf0bb2272a6e3c2f10026008c3c784d9016203e41498dc70d8538ae34f86a311ca1a9447086650b0622cc2c287db1c5a1de40fe86a111ce158c1cb838b101e168c4b880471c5538be34f86a311ca1a9447086650b0622cc2c287db1c5a1de40fe86a111ce158c1cb838b0be621540b6880f025e38aa716c56d072e0e5401080a09c5704ec3d24e258d421a7c15d8b071c430cd432c4a418e8618f2332c5770cc924c652082e10e670aec02e466592de002c4e441fd8af207f435086a50d3e1a8c47288e711c215b42b485630cca17c446c87330ae6124449886330b0622cc1e98e199aba2ae2498c96f001a2832399c6a10e661a940b985b48ccb1ccc0fe86a10d4a16d40b986648e6707f4350869f0d46239447388550af217cc2bd866592ea003450a41fd8d421a942da859f0d3e1a8c47288e711c21a5402181fd03ea1ccc0098e170ae6386442a834105e215e45368aef1262160c2c288b30fb600843bc824f08a2025c35c86bd0d521ab43a486ff0cd219941bc851f06261e9470ec113112138662bc86a10d4a16d40fe884e9c2f1a8c34f88e50d42239c1c8838b0bde17cc153885490f71b2c3a586c28e671a8c34f88e50d42239c39985f310f62152399c6a10d4a16d40fe869f072a0e442b981b90fb6) (ReplayFast.packedGroup 6 0x1a9449583470d4624a4047886101a617bc06a81b10d461a7c2b4856307220e2c4d682a1092a274c25d82d70c51035635286a30d7616744e440d38d3e1a94350892b01161aa43518929068e1ba40b1808f10c205cc350869f0d4a24ac1a3808b0d521d2428f86950cd20554062810b111604ba047c5f305e20a4a00dc08b0d52006c2f786a50d3e02343e2890680371a9434f808b0d5215b43a486cb0d4224ac1a3851f0d2a15a4334859f01a6006c2bb83d880371a7c3528397072215a40838791016221842b68395018a02843c088c50036023c0b680471039034e34f86a50ada0e541cb80c501421e04350892b0a3e05542b180d2811b1a7c352856d072a0e5c06280a10f021d2436586a112560d1c28f81550d4624a434a85630be219a42cf808d01a704d40248413025d0236352869f0ad20e5c1c880b30119023e34f86a50ada0e541cb80c501421e042b48391126a005c046c1070f21022e34f86a502aa031435189290d2a15b42b48563072e0e54361873d01161e4426c82f501ee03d400980b30142241c3c08017118a0f6424d85ef0b0218f2045c569072e0e44081873d018a1a7c35186a512521a542b68397072a023c48984d101161e040508145003a007c3f8859d05e625bc046863a81171a7c35186a51252023c489808b05e6034c3f8408b8d3e1a940458861011e244c37d81550d421a7c352892b068e1a5439e80e106f21c941c8869f0d461a9449484d10d2a0e2c06c80030eea035415085ef0c71036634f86a30d4a24a426886a11256147c0aa80c50d2a03643dc8537051e154a06cc6a50d3e036402e8359023222a2069c397072215a4083869f0d461a9449484d10e4a1a84495851f02aa1a5401188c5089e154c6fa8537123e1ee4069811b0005038606286a50d3e0e441c5824b048e09043f8881d108605b46df81c90f45023e34f86a50df61a84495834702aa1a8c494869501b6035c06e87b900ba0bb41b183790d3e1a9404588610da20554062856d072e0e540478781013a01a40a1408f818a1a9434f824b048e09043f8881d108636fc0e4800281171bec36886c30d421a7c352892b068e055406286a312521a542b68397072a0bc40708791021a152c26884d71226231445980db01ba1ee402e836306f2052c034809d0f02023c352869f0ad20e441ba824b01161fc40a580230f72036c082408f8d3e1a943518929021a135c46284d11226152c36180e10f220bc437d86d10d4224ac1a38155018a1a544a880db01ba1ee402e836306f2052c125808f0fe2008c49a410d8d3e1a9435189290d8603843c882f10d4224ac2f9873d0d72055406286950ad20e5c1c886390c7a041c081801301aa000c08681450f020d044ba8271012d0d06062828f889622440974271818a1a9434f83950716091c120881d108607242be8200828b007400f86ba821b0e5c1c8869f0d4a1a8c49486c301c21e442b4810305e21a8449585f30d2a1cf431c86fb0da20d1c0aa80c50ada0e54046891301b603743dc805d06c6050c1bc806901160432046c7250da21a8434f86a51256147c0aa80c50d4624a434a856d072e0e5430a805d01b21ee429b8553028a01a4046810d813a1e0206ac69f0d461a9449480d701aa244c30a805c81c30bc40aa84d9016203d2062c6a10d3e1a9449586a31252010c470879102ae136417a827110c20434070810d0d3e1a9406287b911c21e440ab803102260a3c00188a90e8e04441ae86b5123e1b3c2998146851f1a8434f86a512561a8c494827110c217cc1a086950062044c00188a90222247c28b864b0ccd043634f86a504e223843c8810d0062000c05585e2821b1a9434f88e10f2203143dc80c3122602fc14785690ab62a3408684c484e309c42be89471bc909c6543869f0d4a03143dc88e10f222bac0188003014a09c44a289ea95d72a1c34f86a50d4224ac35189290ad2158c2f88907021a12524e9c9d313a12a36351869f1a911de60ab8778950f0e441c589e7853a15f4150413381c6000a062c031018a037e0548002818b00c41c88383018a04cc17180df000504ce01881330005178e35186a10ad2158c2f184930c1904ce34f86a50c1e1a8c49488e10f220bd426c815700861a844958695021202ac3d385e30a3e0d1c2f781331b4a18e2062c69f0d46189c06245e38d421a7c352892b0d4624a42b4856307220e2c15084950bc5031602e8031018a000a070c7a70a3e02c409a887b01e9031634f86a30d4a24a42b4855b018a185448980e101561312062c69f0d4a23843c885690ab6028c05589ed098a0312147c8db07220e2c018800313ce0a3c2be80a905410a3e352869f10c215f4350869f0d4a24ac35189290be60a3a4f3c69f0d4a00c400186a112561a8c494894710c217cc4f3828f81520a3a4f3c0310006251c35186a10ad2158c6f4860c818b0314489494787220e2c054829c928b030402e45e3920e178c430493181523792497c6a50d3e0e541c18069042e08dc42148e58d4a1a7c2b68dd90ba5238645988db8146379246cc0a311670e5c1c88569020522462b68563007e102a445c6950ada158c3658749026a19a4021859f0825215639686c6901f2ae42528aa28fb729745578219144d1f4e01d80028033161c00c47b185ba189a09ac34702691e962f98e268d8b0bc431e46bd9282))) (q (q (ReplayFast.packedGroup 6 0x1a8c496869500b21fdc01181b10f2613640a0863c80b7006c34a85e103ca2a5a02cc0430d421a7c2b68563072a0e2c0cf81630ae6104c10588e70096207a02bc69f0d42007c3c1801d048e09c407b80130d4624b400d86950db61ce42f085b7029605dc0d687f705e6067200fc01d01ee004c04586a10d3e1a8c49683970ada0e5404e8021003e010c3fb879305e6055c26c805900b624240aa881f00ae1ea4059828d01f20cfc36388630e5a213c36d8163033d055634f86a111ce006c35281d30b4a16d4554405b81161f1202cc6a10d3e1a8c49684d90086022c2b4856300b6016440f87a906860554146c0b30a361de2138c01301161a8434f86a3125a006c1cb856d0ad2158c1ca85510a9e1144224878311ce0274010801f00b6016402187f70f26207c3d482f306861de4125c0b302a9091e00e82418ada15a41e941c993920a9c146886281ef006c350869f049a093c3fb80210f05007600986a10d3e1a8c496801b0d2a232c22684d701ee1e4c0e489a1158a0f1c386872d0e7207942f08d47049e1fdc00e878283cb1a8434f856d0ab616dc21484411205072634f86a101ee1e4c351892d1196135c00d844d01161a9434a8391071616740d681b1003a0a9c3c18863049e0bc40a585b70bc21cd439b81411481052e2b6855b072a0e0c0a5414181161a8434f86a3125a15a42b1839107160a9c24d88630bea242207bc14100361a8434f88cb089a004c351892d09ae02fc0ab82f501ee1b24382870f078d0506350869f1196004c04583970ab60e0c0a887bb11661e4c0e48aef134205044f241c98d3e1a8445987931196004c35286a30b3a06c40f286a10d3e022c2b4856307220e2c15388630392274405c815483cb1a7c35088b30f26156c1c1839702a21eec465801301161e344ea814113090726350869f0ab60e0c1cb81510f760a344d6897d028305040a986a10d3e1a8c49684d70036160c226808b0d2a15a42b1855b05ea030c48c84c90c1e18ec39f87450e821cb439386c70aa603e42438155893624220a5c441047a1a8434f89030036211c2de86a10d3e240c35288470ba601bc4d241458d461a7c312414385e60bd43fb80230f2504be28583f08117022c09780a180623832045c6a10d3e0e5c2b1838b0142022c09d881f11ce024402787a8825f15f435086a30ad2158c1c8838b0926183414e8931025d006600d86a10d3e15b42b48395072206e41eb87f70032232a09ac4b901d1024635286a10122024a098c29d0c1904be05086a50d42022c04985b502162aa208cc46b15cd04360a6823c811715b42b1808a81b31a8434f8658818b1acc36b40a18afa0282057c01b0d461a7c45685850f9502861ca838b0af2082a047c6a50d3e1732046ca3915e20aec542401b8d4a1a7c2b183970716031400d813b0f4d006e062869f0d4a15b41cb839507220e2c1c1801b017e023c0508dbd0f021e440468093009224d4078894e812316d40858970811b15b4062808d0ac6102a047c69f0d4a004c06c87910d4224ac28f83470d4624a426c82f5015e0554086408d803602fc350869f0d4a24ac1a3851f0d4624a42b48397072202340098091120e023c26a815505ea02cc086c0f910f604c2048c6a50d3e024448f850b0ad2158c249408d8d4a1a7c048891f0a1615a42b1808d0926241a07ac06d1345023634f86a30d4a24a41ca838307160e4400d80bf1b7a1e4417a84d90ada0e5c06280a10f021a8449581550d2a15a42f880b3011a1aa4361873d01f218f400b858107b22312048c03f003602fc34f86a50ad2156c1cb8383012214c4299852f11fe1ee44898151086638342614091812202a4718409181ea006c05f80c50d4a1a7c2b483970722040c4a780910f2103d600d80bf0d4a1a7c2b4839707220e2c08187910162279c43040918d3e1a8c352892905ea1364350892b068e147c0aa80c50d2a15b41cb839502621b2c35486c30e4a03e42a9801301221b3206cc01b017e22ca047c1030f21022e2bc841280371a8434f86a512560d1c28f86a312521a541c8838b01161aa43a4801b011e167c3d2866910de2182047c08f018a15b42b18412811f006c06286a50d3e0e541c58093011e082c40e810b009e25c2047c01b01161aa43a486a10d3e1a94495851f0d4624a434a83910716167c2bc87a5054e218200dc57b018a15b42b18413011e006c04586a90ad2158c04980d9021a37a407a410d818a0e541c8838b07062592082c041000503d606286a50d3e15b41cb8395071601240278781103a02746ba820681b3024c350869f0d4a24ac3518929120e17c426a80d90e32147c24540d9818a1a9434f839507220e2c1c180b30f22007c3c0804912c9023e04586a90e921a8434f86a512560d1c28f80c50d4624a434a856d0ac6023c48385f10cd2167c209809302162adc306816d01b103862cf856d0ac60e541c5803d007e081c20780d38216024a047c01b02c6022c35487490dc21a8434f86a51256147c06286a312521a541ca838b011e03640d2817110c21e94058859f0f2223640018037007a034c103881c81b3006c06286a50d3e1a8c494856d072e0e5435d859d13ca00a404e80d5806e387a069c6a10d3e1a944958347018a15b41cb8395013a1e04023824712b207944a581bb125d023e00d816301161aa437486a10d3e) (ReplayFast.packedGroup 6 0x22ea28dc55b0ad213244d589a5134226a44cc897f0cf212ac24a43478d461a7c00d86bb068e161c464451789560e9a26cc38307220b844d2898d1352264c26ac6790e650bc61788af089a3028c0a680ec892b1a8c34f801b122e16143f34487960e2b3c35285690ab613244f784ab057a21f2228c0a3029a04b2227c2190301112e154826c8827129423543d78d4a1a8c1eb888710d61614436440f86360aec16089d887af1a9435187c10f86160c3df43d595b22af434f85690ab60a344ef84c9095620f21e2c64707c90dd63ef87e10b061f321a3c6a30d3e1aec3fa43438cf2171a1a0cacf0ad2156c26489ef09560af443a40bb8d461a7c05d433f8d4a1a8c41a88330b0620a2178caed13ca2a1414ec6790e610a4e2ad856909921a9434f8b01160e2b3c70389ef09560a3e47985bb11d902ee05d828f0c261844412428f8d3e1a8c05d805d0c2a20f2146c14d010902361c8838305c2023402e42718b061f9212dc2bb1501093e48586491219092e15d8180848f12741d34201924e1fbc2c488c283cb1a8402e88650c8e219a0e4c64d0c9600520aac14b11f2192447b414b8d421a7c44a88990c8e225a0a1c7fd0b721fea0a0c97303be2bd209dc97907f62bea094c5bf0b7a006a090c76f0eee01c43b3411182221da40388772822301b403787aa820f006c2de883e81ef1a8434f86590242195a07ac0930d4a1a8446785b91016168c46940e184b60272060c53f0d2502ee4138845107502e609684790a8a054204ac45b0a4615c2048c69d0bc1022e230809c80b7071c6f34059815a11e2029c0dd05f6006200fc14709ee1c8436b401989c2040a00ac69f0d42007c00a80190072014a00cc019003f005401780690d421a7c00d8059002602640018783003e05641278451012a1ea435b8113021204443aa88af0f762494367835d0a66052202cc08b07220e2c34f86a10ad2158c24d89090d4624b402c85f510c60a8400a802f01bd016634f86a1072e0e442b481070f26022c4a489d101e2236c4f540198ac615b400c840b002a00ec350869f00a738443d4801f81161a8434f85690ac60e441c5849b1212270c05d80b310c61e4c3ba82a080331a8434f83950716239c00c8207103e02440278e110f51006635086a5072a0e2c2da857b0401005e11581d0802b022c00b89a7002a050200bc0150032005c00f83cf00a5015e019800280a7022c350869f072e15a42b1839107160a9c08381410936218c3c9805713a1007e00b801501161a8434f86a3125a006c2b48563072a0e441c582a700a6218c2c287f7037206d4011801f09361e4c02bc0b9121100760c5803d0475005e00b801c80a7022c5778a0d0d421a7c1c8838b0391007600d86a10d3e232c22686a3125a135c00c839b0b060f14386872d0e8a0054045869507220e2c15381410d8a218a00bc6a10d3e232c1cb856d072a004c04f87830112005a00ac1630032022c350869f0d4624b400d83970ada0e5400a8783013e014c46585830f1a15dc00e405381161a8434f86a3125a006c1e78021003a1fdc2c28aee802b006404586a10d3e1a8c496801b072e15a42b1838b002a014c09d87a900ae0f3c24d801d12122bbc4e889750176161402388630fee05b440f40578d421a7c1cb801500a6004c00d8451010e00641cd86a3125a1a542b483911196009c2c184d702060f14051870d00061cb407087391c51014e009801b08a2093c0ac801907361a8434f86a3125a010c04b86c10e0a1c3c02988cb0b06135c1e240538032022c1e78ab7003b1a8434f86a3125a022c2b48563093624244e1848515462a943198e18802b0064350869f072e15a41c881070f260074029893b002a1fdc2bb808b13a21a8434f86a3125a15a42b1839507220e2c4e981b7151a0a8443185f51212357424a40538d421a7c021801700ae232a00bc69f0d420e5c1c88569020e1e4c351892d002e006a00ec69f0d420e5c1c88569020e1e4c0458563071604ec02c824b0f510066029869f0d4215b41ca8397003a027c3c1856907aa006446585770d7900662b686a10d3e158c00c8573082615244734059929e24ec044897c80ab00d403040538d421a7c02987a90ada0e541cb801d013e01543c1401789b2114412781590b06005c04b83c70d821c1438740558d3e1a841cb83910ad2041c3c9808b0ada158c1ea849b1196242400b80b31275014e350869f00aa01643dd8053000501661cb855b0706236c0a840558d421a7c02c88cb0ada0e541cb801d013e1e0c04586a10d3e0e5c2b485630ab60e44083879311b602ac0888017092a130c49289431212119448c40538d3e1a842b68395072e007404f878300361a942ad803500a6015421e881f0b6a239c48185a501e9016600e85690ada015c34f86a1072a0e5c04f87830ab60e441c18107127625f44e28793002a079446d80310fee273c0a889ad000623943dd80c101523744447405781161a8434f83970ad2158c1c8838b020e1e4c0188003015602a409482a1121202e4431401d8d421a7c351892d003615b42b4801d0b02160c1e988ca803f022c350869f0d4624b41c8838b13a6274415389af151a218c14489ba803b1a8434f86a3125a00740a1801d01ee091c138869f0d42007c3c181590026015c39686bf012a025c02d873b0e0a1b7439a87370e86)) (q (ReplayFast.packedGroup 6 0x156c1c8838309821ba41788041068e1e446f743478082038c3908af304622c040bb83950722090413881b5000615ec139874915f50bc611886ba81c705dc351869f01c60bc43138625055212741a38a7d1ae62afc2a7c26d039211aa071c6a30d3e1e941a380e300821b140e8820d0a9e08c435b46c5868e02ec05586c48f4b189c312849d05521e4c2a5c54b074d1e4e1188aae8d9b19e455c46c5820a038a1a3c0e301bf010406f40e382ee1a8c34f80e3157a0bc4312849d068e35cc55f845189ea11aa1a3c6a30d3e038c178862705520cbc01e86c485e32b141188ac90c8a05dc2b68569072a0e4456686cd0cf215ec0da83d3068d038e17884510d461a7c312862702ee35cc31680e31c1d11462b486a30d3e0bc4312855b0c4e0b5c26180ad093a0aa411883a70dba11442a5c12903010bc62a582310ee605dc1c1839105c215b42ad843b0c8a0e541788793074e0e8c24e8617076a134457f8af1047a136410f833e8f2700f42b682310ab610ec0bb86dd09b2153c106828c8a971dcc3228177046215a42b1855b0982144435980bb049e052c29b42f187060e44170856d0ab610ec35286a30ad20c6c264869505e2017433c82410a9621a443e858310fd02ee11886b7017511466ba89a482ab29f418587be81b30cd406c410d872a0e0c01e80a3025a04340e8414b8ac6156c32285110ada08c421d814b0dba107c4cd803908a1052e0a581c902a91b7e3318aee82ab1a8434f8154811b006c04685d90dbd153e0bb854f03011dce01e80de8d9b2b245668ac5159e1dcc33c801a8d6f05dc1c1839105c215a42ad84c1072a083411e84d102ee1e92354cd550a6d02ee0bb8231066a15a42ad84c109aa1acc01e838307220b8405d86b707e6047408f86a908521364268863d863618f2354c17709aa15a42ad84c10d661adc1c1839105c21aa407685368d6f05dc1c1839105c215a42ad84c10d4a15b46ec84d104b70c6c29b87a500ba16ec43e40bb82ee15a42ad84c109aa1acc1c1839105c215b421d80bb151e2c1c15d863c8177158c2ad851102ee1acc1c1839105c21adc36680bb00ba04a412d86a88463352c34f86a50b9e08c42b685cd0ab610f43c987bb0f711efe135828b13891eee0208397070635cc055850b065e09ec16b80b88e7b1a8434f873c8f73352c3c987b90c5a028c2b6869f0d4a17342ad85cf0462041421e47b98f261a8c34f85690ab60cbc0548d4f04f518b6351869f0ad2156c1c8838305be130c31647939a961e4c51347ab945a1ccc1d347938ada1a7c35285cd0ab6173c118843d008208346a587930f53387c3d247a78d421a7c19a850f0cb5096e252825a8f4b0c6c0c047a387220e2c2bb8575054e09e23c9c56d0d3e1a942e6855b0b9e08c421e8041065e352c0548391070609ec3c8cd5505cd04ce351869f07220e0c313862502660b7a3c6c28902d51e0e2e68415074d1e062bb82a68ef30e541c8817103691dde6a786268e431a8434f87208c2f1a8c34f86171ac6017230bc6110c2e21e23bac429155d1dce56485d9158d1dbe319861c86eb1a941ba876f0b12161445a476f8d4a1a8c47d8587116d0f5e1a385690ab60e441c184c905ce0f5c13847698a160fca3b3c5090cad0f5e30b83d68e93178c2ec85508e8f1a9435186a10d3e224c47688f311de23c43ee85850c922bca2f0c5e111e5147e28f8afe8d531a8434f88f311e20a3c57186a916011d16147873516010dd635286a306e91cfe0348383072a08f42ad856d088215a426084d50d6610a414746db8db629ba39ec50f0cad1cee0c6817c8dd32b3c3748b068e671ccc52847279c4a2a3a36ec7270dba2b2239ac6a10d3e23cc4788649065e224a399ca2d094a28ca36dca65094a297a138c6a304e21b6a398c66300291c9e213842915791c8619886588e1f198c56546fb945a0b044ee46e9894a2ba2370c55b0ada01a42208b0115922b5428f84210d81147e56484a515c509c6351851f1b0e09c236ec42115a91b6e28f88bd0b0a1f3a366c679148e2a245718ad505761b3236bc6a30d3e006c49185850fd91b462b1855b0156144226cc4d9135507960f281c90d4201740f2864911091b3e1c1839105c22c045238aff15122b5415d86cd01562b8a366c05d0d4613d4441861108d51b2e35286a10036247432488a28d9313bc23546c78cc6194a362c63903a11b0e2dd81808d831a8434f88f111e6191c475424f8d421a7c12781c91142191c44f46bf854e09da35bc6a50d3e2bfc56c8ae7083e13d435b46bb8d76381c56e46bb960e360c57446b98b42024a069cad915a619e406946b79aa220c2127c6a10d3e093c44d46b58d4a1a8c460891b0b121fa2359c38307220b843508b01148e2bfc5448ae30576129402e88810d53191c235469587060e44170831b15fe18f4528454f9b0a0c6a26ac38307220b845648acf159a28b426a8a7c8a972bfc25589e88a6f14dc2a78acc8a6f152c29b4629889618a231ec6a50c7919a62dd88fa851f1a9434f828f105d18f60c0887700b918e610681808bc71a8c34f801b122e160c45f45e190ea184c47745518d4a1a8c487861310f9153e55f84a913b9152e25284ab13c1147e352851e8a9308340e2440f882a08342e9431b881e275c18d82bd1441080635286a30d42080229bcae7094e27b228fc7e31b0e) (ReplayFast.packedGroup 6 0x13041c88383049e146c12d8b070bc200f4243425b8462093c2b1855b0a2215a426083d481bf052c08c80df0ab615b411884410ad213041cb856307061444127825b0a362c1c2f0803d065e02a416981510259093e2b1855b0a2215a42608aff0dc226920a5c55b046204642b484c102961acc26c873f0e66087c01e87a8829704641188383072a08f412780410295093e08c823107060e5411e855b0ada11042b484c1049e2c04374851b051d046601c811903fb0bc400b827303f904662b4855b098208c4352839107061aec35982e10232294c5478b070dd20aec02e86c310f904661c183910d760b8411885690ab6130435984d107060e4417085690ab61304350831b0a6e017444086790c8e046235dc08d01521ade19787a2849f158c2ad8511046215a4260824f0a6e0cbc0864345868a189a046c08d152d1aa65678abf0d3e158c2ad8abd0a221b7427a88f88c531adc4d286dd074d02ee01c822b010902362ad856d046202ec046862908821e4c351869f0c4a127435480410ed11aa611886b68c5300e470640178072005a19fc23d007a052e19781d08177023405d86a30d421a7c2b4855b0296195c313862509de127426182dd0d51052e04686a30d3e15a42ad814b067e18a235bc51b074d18a60a2808c867f1ec4261414b84620cfc046829301760e541c18a4714a62884316823d131a10a40a5830b048e1a8c34f86288297052c32ac04103a1178e25383a68a9f1a8c34f86270552153a19fc08d0d461a7c2b4855b067e104e178834585ba1aaa19fc039011a0a4c70f862c85271a8c34f85690ab61dda046c6a10d3e0a4c19f8767011a2aea19fc231068a178c19f8af115be26842148d82867f08c414980410caa0fcc27783450bc60cfc214899f082626a219fc2310caa0d1435b85e30ab615a42608ab904820cfa2f1caff15c626943ba8d82868b19542f183450d6f0a4c020865507e613bc05d87330d5311ac519465584620a4c2f1855b0ada110420a8655008207f2334c46b1545195605d87aa8bc70a4c0208d8f017602343908a5304622c04149856d0ab6178c22089ab08521aea2f1c04104560bc40e8827384e6000a149c08d017608c4350869f0ada156c21d86550d520a4c35b83450a361b1432b865909de0c2c36085e308e2000c277803307ca25aa2f1c5e10552090419f826d15090cfe2f086a50d460dd42f18183051e0cfc30886688d8b2c1c56e83e509de091c1c883830bc211e405382e28d6f0a4c35480bb011a19542b682310ab610ec350869f0d6e146c71086ba8d830f9456c46bb8ad2156c26086a50d462c1c57986e90bc223bc14788ed0b0a060c3ee46b78ada08c42ad843b06890a4e05d808d0caa15b4118855b087615a43908b0715ba1adc70380ad065e09ec16984c913de0a4c255882f03061d1a35bc08d0e422c1c35480bb0caa15b4118855b087615a426086b70a361ba43a285e103060cbc3a346b78ad2156c260856d046210ec01c822b1b522b743748e070e891aa605d808d0caa15b4118855b08761a8434f8b0115aa1c8432b84ef068a36244d2465584621a8434f8a471462294c20f86178cae13bc1f245e18c2e1a8c34f85e08bc71a8c34f801b1202160c45c408d811a152e0558e0e8a371b7420f899a87af1a8434f88f111261924479434587220e0c178851b05c50236046853707ae038e0208e1e811b038c1a2808d07ae01042b4855b098208c42b6863d03a208ac220854b0d3e23cc21489a10482178a31ec0410ab608c42b6830b03fa11041f984ef0caa152e33c89a9092b10a41d341fd85e207f4001408d8ad2156c26080bb072a0e4451c8a510e6619e404684950af606d21ebc3450ad2156c2608645017608c42b68563087614441eb83d587aa14dc01e8e1e8a3700f4115828c87ab15b4118855b08761b0436e8129083e266c56c803d045619e41ea43d78ac6156c32285110ad213043998a31083e1b021a2c0e3017608c45238ae30a3e0d14020839107060f5c243ce1f05c50f5e02082310ada156c1788441068f1b241f9434595c6114456a40e38f26038c12d80410d521e4c071825b008215a42ad84c10c8a08c42b6832f03a202a4115827b0882060c16987350852146a178c22b0315096e2b4855b0982093c29b82d3014a0cbc13d424f8ac6156c3228511065e093a071c5690ab6130405d8395072228e452887330cf2038c24a8633036a15f452640e38d461a8434f8915122e1924197889c81771a8434f80e30176388456740bb8176038c06c86a30d3e189c1548625093a08c42a58b008177038c0bb823107220e0c17882e1017637fc5808a8f0e4e096c1a280a7068e12742a543478a1611e21a2c05d0d86121a12dc05d16021a942b6855b087621dc0c040bb868a1e9c11882f10176096c2b4855b098205dc1c1839105c2038c268834684b715a42ad84c102ee0e0c1c882e10d4a096a1a2c0bb0ad2156c260817707060e4417882e101c608c42b6843b068a1adc2688347007a0cd40e843478dd21cfc26c434582ee0e0c1c882e10c7902ee17880e304621a8434f8b0101761962178c17705e202b40718721160e0d1c020834515e609046aa83d6868b0e441c187791aaa0d121a3c2310e42038c56e8e070ada156c21d80ad15e605dc1208375065e1de413c42f181c61c8458381770ad2)))) (q (q (ReplayFast.packedGroup 6 0x1b52349c7370e211a4639b86e48d1f1d2c38f468d8e961bc22a9c72f0aa519d639485528ce71c942a946718e46154a1bcc70106f1190e37f837880231ac4008414782a6051a0a4c1530291030634f80c081c30584070408b82c2022a00cc15f0031016e1a5805a8c8304a46c9409f82c2027a04ec161013905460ad81508bd71a942f545e98d4a17a2080c15f0201040e0af81028c7f1a8433a463d8d46190a316c69f0d2518a635186408bc31a8c31f451b8d3e1a4228cc69f0d1d136634f868c89ab1a8433944878d4219c2029c15f00a50a7e00e8a5e84ff037c1f0419d8ba20eac2eb83b50b15051651a8a37033a0de437e87410db1037e1fc829e8177076c136830b061a0c3c134827f05120a1c24384410176127425184a5093e12a451b8ca5028a2e7c06f83b3042213c420a829f07c1121e136830f061a0c2c2208a451486128c24f84a9184e037c27784f102962e841088379053e1c0c2d787050ea2199a06fc46907c6037c28c8211053d02ee185820d03b6110424e84a3094a127c2548145017613bc278865f0cee186c34d8b9b04220a7c2d683e1089b175c20a85d0853f0fdc4d8816786f2154c6e98702817708341f183e501760fdc20a87190e9600240b387090782092e2c785d70ba1051603480df09de052c0998c22822f045c0a28c59001e2fda0a2c24b053e085c15d8c7b18f22e4c6b5830b028a110630f846b07af19dc277865e828b1274252813318e9045e08b814518be003c5fe4145828a316c0078bf8828b05141eb841383b607021ebc9f713f207040e281d703ba060415f82af07a9051610a814503b6070c1eb82af02f205ac007800917f60ce4209846b09e60c5c37b86ef0e0a1d543ac86e7052218cc2c686190d3a19fa209c4a5093e18542c8858d089a0f0438387550dde0c5a1ebcd7b19ad0f561bc83171b561be20a2c217042a083c1068c5d18c22e340a2846b07aa0aa41608c1701460534268808d01ce13842a0843909810f564fc89f70c3e187431b833e8683023460b433f8cee13bc279865f0cfe0c2c3a981c30eaa0774177c6f906f1051624e84a50266315a08bc117028a0a7e15d810c853b0de43828702851f0aec6bd4145857631f40c08217172e083415d8d6b06160514277814b183e12a430f828d8cee197a0a2c46b07ca12a420a808d183d045e15d810d022e051463f8d6b03020c2c10b8b95051a13bc0a5865f183a19dc30f849d095604cc63b428d842e2e5401b820d07c60f941fd8415169e05fc0cb8d591635051615d8d6b028a09ce0de818084b700bc04c8062828b35ac18582bb04d204340e0814509de197c33b861b02fe1614127c5ab0463198432e419f8bae173a0aacc1b0297028c0a68e04828b085c235846907c60f9425184a508860fec21587130eaa1a9c0bf8197017a0042099c4390765045e15d810d1ad60c3418782690302083c08b817e823b10e404641179412282c17783790dfa1d0436c819f000e2f52086c17f02ce09a206fc3e308d60f9405d8443094612942158d9d0e2d02ee1f1846b08d20fe424f848a811b00dc146401d952e037c046801d0aea15a42b180ab0a16043200ec01d023a15b4118855b0876051424e8629002e02ec08b8d74823b037c00e81331ae5007606f8dff011a08c412d801d0082037c2ad856d04620554127401d84e608c40aa83910706007417187930a36091c06f80a7011a15a42b18575051d00761188155023a0e541c1801d029509ce06f80ad0ab6047404685690ac615d413982d309920a3e24d847484e7023406f8575015a15dc1c8838b0d7d055608e80df07220e0c01c82f102aa361417141558072055208ec08d0462047412dcac9159e2b3433c80150ae615d43878ac6849f11043b441fd841a074208ec11d0082052a0aacd8f01bd0476118815503fa136436e8247046215b42ad843b07060e440aa81fd05c2136436e80df072a08f4127803d03a2047436885e101da1a52127c0ab048e11e20fec23107060e5419f41558072052e70680de8267023405686b6821b126c23b4107835a0622071c50f07e5037e06c808d04621a94350856d0ab60e441c580df15922b3c083829314fa15dc50280e3088215d42b98acb053e2b1c1448663002a217c2dc885881c7038c0a5810681c7041c149810d01c618b2086c107052618b406f85630ab61444118808d0aea2b2c0aa810c820f037c56782311592023434f83970ada15a42ad8383159a130433c8015003604cc083804103fa11044cc83ef0ae62b1c70f85a30a6e054440c88f30f6e3644036877e820f04cc06f8acf04622b245668679157e1a7c2b685630ab610ec55e85110d5213d44cc88f90456041a099c23101be13545678ac9159a19e412780a5020a04ca127cacd07220e0c17386fb00b904ce06f823109aa2b3c5648acd0cf215a42ad84c1157e1a7c2b6856308762af428886a909ea24344cc85370072355206fc6a301be1a7c09987b10ab6037c351869f0ad21aaa0a5c6a30d3e15a42ad84128267037c149803d026504666bf814481bf08c42b6855b07220e0c08c84410296037c12780411c3e0b8c12d8b01151e2c1c4d584290681096e11880410ab615b422083f309de096c2b484c107220e0c17185370c7a0f5c214899313520a744bf425b95c6147c235424f8ab615b411884410ad2) (q (ReplayFast.packedGroup 6 0x3c19c854d0c3e1874233846b0c6618d4245c4f309e2122c33f8dc90e2d153624e849f09460ec41d983b5082a16442c783e50c6e17742ed84f1139a059a0ccc6d91901042e37786f1021615340cc8705041a08d40e286dd05520d640c4818d0e1218dc31a81dd03ae11ac34d84f309e2318c4fe8b8f02ce10841db83a08e1318642c686770bae1694383c5df0b991c160c581870552187c33b85d50b9e1bf622b86fc8333042c0cc46ff882a187c37cc6770ba91536377810b0de21be437f820d0a9a0712380c61d055206240c685910b1a0ed42d285df075d15360ee81d70c8a1c042a682a91c1231522a6c61f0c3a1a5c1af8637062e36ac34682ef0eae153433f4701861607740eb830f08d613cc27887008e0712145e6470188d613bc11a844105520ab40c4818d0cbe083433b85cb0c320ebc34d8635076a163c2ed816702a6056403989808dff062c0c382a90c3e19dc2ea85cf085e1bf61308de08df3070c0e0830b041a1be2085c6f1094a318c25184a9093e127437883b107660ed420a842f086e0f941f084f108ca0fdc37e81d30b4a169c2c5858f0c6618440c6810b030e172c2e489071256138c2948607142615c237ec1c303823684185820d06b6062c0c386c10552063433b861b0b1e18dc2ee86fd18aa0b4c60c46fd861a27f40b346f18de21bee0ed81988df31b040c586f78cee1d32378c1db038607041ad820d0de1067e30d858d0cee067a378c4a50de21bce0078bfe8de3128c24f849d0616368430783b10d820ecc0c58187076a19dc34484150552063417c861b07ca0f842c7800d02d618dc27883f70bba09f419c837705c6236c4b081668333070c0e0830b041a0662377c6c518d106660cc818a8dd712942548c428dcb0f9424e8d768db3003c60846c5801e3012335c235030d11360e083e10b5a08342264643890a119a224c20d03810cfe335865c851b08d4046424d85a6382206fc18d041a061a05dc0bb1932037c627824d08ce0a342be8cb0851b12145f1424d947628fc24e84a5093e128c653857d07660ec46588415076a18cc2c8858b07ca0f84224824d09e20a3206fcc9901be1b1215bc6450c3a186415b82ad067d08fe2ee81d70b59037e36c80df0c86323c11f837705520a6c30e86331965190e06f86d90c86309c15e861d0c6615f4659464391b62d5c0058be481bf1b6406f86430dca18cc30e82a91c12321a372c57d193d1b7618584408c8715f46108c9f04430af43b740df8db2037c11086e50dba0f8c1f084ef082a10843488b990c86382431986e985521872348c08d0296083418581c48c872e645d1833d85360dda110c8db0afa1b9c1f183e109de10541d783b50dd218cc6488b59066608c436d40df8db2119c23584f309e2037c36e83e1082a1bac136826b0386071415b82ad067a075c106808d0442108420d8a2b14521bbc14e847d0aa508864c5898704421a4432146ef8afa32aa375c3e108d613bc185830d061e052c37546ed8cc2196a375c46b09e213cc27786ed0842105c4c589870dd51bb623584f109e613bc5158a29173a106c375c65d0cbe11043308677055a16a430c85dd0c6a059a36ec46b07ba0e9c36e40df88d613c427788db0afa1b9c1f08415075e0ed4374863316b2077c36d81c306760c2c187814b01bd1ba630c858b0cee175c2e640df8c8a292c5ac8ba31492077c06f82ad08811b9e1fd8b508dcb32241bb827d053632ac5ed86330dc312142fe46d98952308425286d919251b761fd88db16a51b6e0ef83fb0b5d1b6624e857d07660ec420a83b507ca0f8423283fb11b62d6436ac6330bf216842c546c581763132361c3b30bbf10541f0437786661aaa1b0c5f704d50b0e05e8268828b0fec1f040df838208446ef8e230cce16ba05dc0bb01be32340a2827f866638240ccc2a90881051624e84a50952329c61280a5076610541f284ef08ca0ccc13c865d04fa198430485ff1961037e05d81db04fe0aa40e081c31b4208341b081450332037c11f42918b0e16b206fc30b041a191436080df0cee186211fce09191d037e3198637052218dc0b5800f047e11ac27980de85230ce418b86f30dd6003c14841999c12322a0a2c30b0552129424f84a9094618540a283770332323c613819d814a09ea0ccc49d033a10542ef83e507c205ac27883f7001e06644d8872b0dda0b0a13fc1db0176070c185814504fe1102360c65f0baa1afe2778d8a84ff12941bb827f001e2f921bbc00f17b509fe251849f093a076c0e081c306b608346d086450bbe05ac007823f0332037c0ce861b04fe10541bb833f07c9037e06f8585067616aa2efc30b0c8a09f419c85df0d5702a413c45df943a0ecc20a83e507c213c41fb83170d56154a05dc0bb0bbd1aee21083a68bbf003c5f1428d8bbe223433a40bb83b602ec0e04145801e2f8205dc0bb055a0adc0ed820d038636841858267061a05ac11f800f0012051435d846b09de13cc146861901bf36842c2863501be16b235dc4a5093e128c30a8be517b609fe24e819d082a09fa05dc1db0c8a02ec0e040b9815602e200fc153003d1ade00e87da8d6700fc3b446b1803a1b6a2a8c551003518ee34d863a8cff1a5c33f409782b2025a07cc15701f1199e34c86668bbf1a742ef40118e0a0042355c7050ded1aa639687148d4f1cb438646958e5a) (ReplayFast.packedGroup 6 0x18de30f846b0cee16ec251c4ef0cb619842d543d18bb2163a0acc11d0b3e042c0ac86fa867700245974215824a057409c8570832306b41e783af076200ac21b84e10989056624e84a509521bcc006815587620f3c0048b1511b62c2208ec1910e520854322811d18da08640aa83e307c207040e284ef03ae077418586d90b72056430f4155893a1b0c0aa41918e52047410a8c6d0d2a27f45008219093a129424f84a318c6109463483b1079e064458b40d18582034210ac729023a19140ed81c10386368410c8215041e0c2c1e883e30b5e13bc330833b0cb619dc31b861f05760abc18b8dab15560bba31bc72907a20f840ed84150382086408e849d094a0ecc67743d183b61ca40e08219042e0834004811d08c6167c0dd83f507f62dac5db8b2f005e026403e806300c20d4c101838d04b218dc0148025029a0f4408146678b5a16a40ee86668dd31294397415584320f8420f82f507c20f8c0e2842709de0c2c0aa8b90832b17642e183e3038a16a433b84ef06161bb20c8c17d032207040ee81948db316a42e186610cee196a34ac2190382169439685c48cfb119408b463783b6070410c859f07b61914307811708ca1b6229cc21d03811476279842307c910962ec82130782075c0ee819b87f2066a1e0c21b0cfa170a109c5d9038607042d585ad06b6084c28e833b03370fdc0b386750c6e1c2c2c5858d03360f021eac41f07410de61f085bd0b590a760ed829c80e7085c0398d8c85eb0b040c04273857609ca08ec6e90e520bd408e81dd03ae1cd432281c50302056615d82bf055e0c5c6d58a0113fa0bba039c3630302109415d82bf055e0c5c37a868d0d2a1d5c0a3867f00e618640ac869b1bbd0bd608e81dd03ae1cd410b82150e8a0f5416080cf01a2187c30e815705ea14e40a486970d2a0de21eac735023a1d1410681dd03ae1d2432283d50dfe0aa470447498e6a085c1068c630e820ebc3a3c5930ba11d1610b849d094a1d14631411d823a0b04254813e8683175426e8687098904fe09f8440823b1cd408e81c1042e083425286ff074e0aa420a8e090681047639a81c118c6085c1068c19023a2e3a3a2c3b30e8310e45c743d5874e10542108341041a06040e282bb057e0abc4fc89f707a909ce139826c8683175433b861f05760d0237fc6ff074d0d061a08b8c86c701dc0c083e506c60aec16084f3062e051c39fc6950de91cde10b8180832b0fe41fb8737030205fc10a819502cd1cde15f82af02cd1cd60ed81c303820c2c1068217089a1cd439b873f0e821c7c0a547418d820ebc33b84390c3e0aa415d8e09174d1cfe10683b50e7e0e940a5cbad1862052c35f808c8e7f083436083cf0cee187c15d817902d6002413e837716411cde16084408e6b076c22683f707f2070410b81c3061636842db849d094a127c25484a30e6e1cd41d84737975a2a4461886711b3a10ac1f284ef02951cd624e83b3079e10e4399c00916151cbe1d38c928e5b0f742354729989a1c9e0078bd88e4b1a346ef472380122c72377c28904d11ba62db859f01761bbc2db859f07b6118c3078645022e1194374857f1c120ddc19982a90c12187c33b86588dd312742528c630b3e0ecc20a857f07ca13bc1bb83330c121972232c18f03b635ec0b581c305520d9613e830b04e90ab60ef83fb053b1c3427783e2847f19142be8d230c6608fc23281dd0c3a1864154869706ca19fc0c581890eae1d64106818d0d1a07142c683170b460ab4133829d0bf62bf2232c1c10b5a119410685830dd2062a390ccef0e3f11ac1ee83a68e331294677470f87760e92386c1c30b5e0c2c11847098bb6191436a83e307c213cc2788415075e0ed42be84650e0218cc69146d587f60fe41fb8b6b15562ab446d80311876000c60480a908ce11ac66d847f09e60af4338861f04da37241af867e8bb7127425483b3082a0f841fd8b6b11b630ea232c23f1b4207040e185ad0b5e08341ad85db0676061c0c685910c6618d431b8afd02cd0c3e0cc810b08ca1c1410681c1061e1c243198705046a15f436a47098c3a1c24154818d03111b5667886bb17710c3e382820d038a070430787010d3618cc31a863703ba077c0eb857d0bba118c5588ab3156e2db422e88db19ba1c3418784150e1d11962ee8465094a15f436a4713834a05d236accf1152e2a4c319845d19a22ffc24286d48dd718cc2fe46d5851617f2232c4a9093a15f41d883b3076a10541f283e108ca0fec36a8c3d11b62db220dc42107c106660cc8d1284230c8413c41998216066410881990e0a08d420d83a719d5106e38c8cea8423129424f84a30dd62b0c56080a30e2637941f180d516ea13c41f08bbf03be106c0e085ad0cea084444680908e3310845d94715864e1c52378c4a519d506660cc86f08e2f0a2c13441998952066461b445d9c120ddc16282cf052e0e6204fc45d013d1c5619683988e270fec6f28b748e2300c400180a919ca12145fd470f87c20f941fc83f709e6059a378c57d0de11c361d983af09ba17b426286870b991bc668a864318091776113854d8342061a245c27d02e9066624e83b3082a236c1f083fb16cd042e085819918da19140ed8da103860704106835b0a9a17740c582a90c3e18743198635001e119c245846a8bbb12942548c45001a236c5bb454d8316061c154818d02d6))) (q (q (ReplayFast.packedGroup 6 0x325c1068213030e12740c6800907620ed40aa83d11a090d4e00f81db03820de41fd821d01e62ec46a98b648677108428b401f803e0d4c636424f897237ec1d88455049d007e0bc80ab003e05e41a982ad0676318a175c2eb1695067e319819e803f007c0bc83530c1e0d542ba83a103210d560bc80ab0b3e007c0bc857f06aa181c1eb865d08f20c2c24e81c5041a1c121aac50d08ed093e1d884790796093a1a9c353001e3022060c65d0cb20dc4060435382f2007c1a9857503b60d52232c65f0cae0d3431f444d86a218fa1ebc4ef08da35e21d0c3cf035a0ebc1d88187031212b42e4859d06af0bf42f042b1856201821aac00903860704185820d030e06340d6816b166209f414482e916410d4e00f817903b6167c0e181c106160834382849d0afe0d4c303850d0cb90d4e2868472867f105421783a907ca0f6427784e308e50ba6056827882f303cc147817885cb0ecc1d88415076a0f842d2858a851f003c601419f830e062c0c682a9033d023e174837d05c9007e00f808f051e318c05582ad06772d2c07c82eb9aa62e3a158c35304050a761858d6a851f023c0bc4243857a09b208bc30b0cbd007e08b808f003d083e35f8478803f05e463680f30c8a007c6fd83b31832127416081810c3e083437c401f882a1d041f083e5042e0fe40c08077057e0b04299801e82f303cc6334117811e313207cc4211b120e9c048c4ef093a11e2047c0f3011e045c0bc81db048607041068217001a024419d8b6b176e33bc6ad8415074e0f9428b849d09de30ec05384788123076c0e181c1041e0c2c004829d07ee0a3c286820d0b02167c307865f0cba19dc34386890cc214a42d585d70122174439c841510aa1a9c1588479014e02b42ba82e9093618fc26684e309ce0d441ab8355078e1e1c3cd8803100a0bac05880f8851f076c0e1830b0a1a197c33b828e848703cc047811702f216040ed8a231926070c0e0829d055a0c2c1ad83f716a202ac08e84790cbe197424e86770cc2186430f85ab05da0aa4121827b1b460c34643411d83b6070410684ef023a1c8a0bcc58103b607046d0820d1a120f0454e8ce900121134594800d07f20fdc5b28d5b082a0f941d383a3099e14bc1e3870b0ce9045e08b81790a1a076c0e1830b0b3e197c33b828f0cba181c2bf42b18c1e127426d861f09920aa415d819d074e3342147c47708e6029c056849d0c3e0b0415d8c2c849f13f4282857082f3076c04781c1041a070c1858117053a0ab464c8c9316a2002458e811d09de0f7432f865d0a2e19dc3308c210b56029c23c849d0c32160c1d0411d87ca362420a8d5b1735045e04781db01e60704106859f07b61914307811d022e002410b8465166e2f0c1568b791a6202640178d651aaa105428b8c48823b003c5ef408f823a0ac40ed80f3011e05e468484b9193a0cec61d83cf05820ebc20a81c307ca187c18583d682f3093c25c81db03860704185820d051e1b0433b861f05520b040bc82bb02d609f413a8c2c851f0c2c25c84b5095a0a3c1d7842f08722894513857109fa197c32e86890a5a0544093428f87521d1a127c1db038200240aa83af08720f020aac3cf1651023e147811d056205541d784dd011e076c2cf81c303820c2c10685d10baa175c2f6845f0cee1a1c1c98571067e13f4127433f89ba03cc2cf83db0c8a183c262861f0552067408b8c9682ab10e4217854103b6070c0e0830b041a055425684b90d8219dc30f8619067e085c1608b86867f3264319833e82ab076c0e080f3078104760ed80f307660ec422a84a307620ecc20a82b107ca13bc0aa841507ca13bc0ed81c103860c2c32f86770c320474239865d09c6181c294849a823b10e418580f3023a18cc5e1821719590ac60ed80f3093a0ac41d983b108aa128e1e583cf0676070c0e0830b086e10e41e084a3144a289c2b884fd08e614a432e44a3842e1cca19fcc9f144a289c2b884fd067d0f0664b821717610a3e64e8d1308ca0a3a158c49d0766127415885ef0b3e15fa158c41507ca13bc0ed81c306160704079811d02ab055423c80ad051f336c64e828f1a250556079859f07b619143078caf0cfa350208ec41507ca13bc21c8155042e2ee432e811d1761055664f865d192e0476303847282170ed41d740f382aa0474079810b07c2105420f8c63075e0ed42518c69079e06465e68007162d042e36180f302aa0474636810b18c6106c5c7823503160aa437f410b82aa047436180f318da167c085860f032218dc5a540f382aa03cc63186c30e3d03ce0aa811d0d8628044fe86c5179a1a5460c80cd87ee0fe410981d703ba169428e83c108ce11ac23f83dd0ce2059c2e2878f056203cc10e814901991a560aa86948d8b04740aa83fb1696167c307810b18da06462318bcd11b6001c0c88b168d8712940aa8c630d8a127436146c582aa12a460c869587f6236c5a5463783be0562251c5d9032a037c2c7449f8c661c02109c1c103860834185818b0552187c33b85bf0b76128c1f2415987c607040e185af09de0834185866103161bdc32d4155823a076c0ac81c10386083410e830b06f20fec109849f0616127425284a902aa052a109c1db0382070c1858213093f08340c582a90c6d084e0ed81c1041a368428e849d094a127c34a8a91042633aa34ac3b1030e0ed40c683d10d89) (ReplayFast.packedGroup 6 0xbaa0bcc073003e0d8c0bc821909ee07041a0827d1ac105e603982e5003e15f40bc844b883e324a1b1c073089606341b1807305ca007c2be8179082a0ebc1da83d11931112e039801f0896086427b81c104fa357a225c07305ca007c2cf860f0afa0ab40bc841507660ebc24e84dd08d613bc1ee8b510e1a236c0e984c502ea15542a1844d0cad05e61f08c9f02f20baa215c2f705c50f5e1b682e2874312946a6436384320d0219fc21902f90bd6018803705ea2ce42ec858d067a18cc59f430f8bb2162c30885c085eb00dc59e42e5884e087415fc24f038105662258188827f077c0e140db8896062a039c0db00e614340558df9014211e45db8b6b093a077c1fd81c102b2085c64e40db803e15dc06d8073027e007c0e081c506160b94156857d057d0b960e9863305ca13bc1f185a50b4e16341b1839c85cb18cc32f865d0cee198430c85f9093a11ec23942bf81422db20cec50d015611e206dc07301b6085c156819c81b70ab406d819c856f06940c3419d9bf2028459d40db841a036c15680ab014203e45b040db855a007c2cf80db033909ce1c3838d054106760508b50827f01cc15680a116cd036e0c38705034a036c24e833f0761036e2e883a1075d02161a78251073101ce04280731a11021603980db010a0714185818105520b0415d8c35033a335206dc01f0aee01cc042801f04e6070464b81a501b63414674813f033e108411a8bb081b715f468280db1a1509ce0398085003e07040e281d30616167c0ba857d192e06241548d05033219dc30d86331a15066632f86590a4a113206dc49f0c66127417240bb846636da039c08501b60f5c05d81c104e6071467781dd03ae19142ed86d507c60f8427784f308560bd403940bb803e15dc2cf80bb033211b40e081c503ae0c2c00f87190afa1b74154818902e209d45558aad1a46336c3908633056e0f8a06dc01f0aee0c3c06d808504e50abe305865c84e71294322817d0382071426683a70302075c0ee82730616107415482bf05820abc18b8dab0d1a1d5c33f86190d36162417789e3033a2a0a187c3d7061d0d0615d817a861f036c042801f061e0d040e081d30e7612866758cf10c6605d45ff827d0dc111160e985a70b4a33ac67886330b1a17ec1b1c18d09150d0604280db061e19140e081c503ae07741b1873b03ba0d041f083e3082a13bc27983b3093a10ae18586450cbe197433b86610c3e16a415f82bb088a0c5c21586a90de90d060e982ad003e169c1a083b3093a09fc24584a109ef0aec1344363838a0d8c0c0841505820ecc24e80728943337466b839d8c6617ea187c57d003d036e00f857701b50a762b2856f02ba058420480608497077c0e0423f87f62d720a7c2970421036e2cf830f0175021600f857701b602140a78d08827f167c3828187031a069409f819f96520eec1d1414f841a007c32282ad19d2067c10b8bb11a0a053c20a808d047e0e941dd8b651ab62ca211fc4ab1869053e1f083e5074e2a8454e83f907ee14bc250871d09ed04fe20a839d049503463a78666810b04fc106859f029e08fc05d821719de0e9c20a8bb7006e0234042813d01a230ea11fc01f0b3e066439083e309e613c411f414f8e3204fe2cf830f0176085c1068505003e183c01b829d0a2e0e9c09f8415010a023409e814f01a230b41bb8e09052a0b9a28bc29d04fe04fc668429d894a12a40a58333095212940a5829d19a114162cf830f0176085c282813f04fe2e9a09fc2bb04e604fa282c217094a2eb2267c2a9057638245d540d189520342266c4a50749036e1eb80da8947115c1d743d78aee007a1a0c4390239036e1a080db1a110f066e5867e81b708342cf860f07ae05dc06d83c087af007c0cfc57d192e34140cf8d0a8683167c1eb834108db007c2cf870903310f5e2cf830f06830d0405d429b853609da06dc439075e0ecc2e885d509ba17b422f868707b2098413184c5004a036c0414341842e0834322860f06822edc01b85db0daa11ac1f084ef082a1a441d783b3010a13741eb4341803e183c2be8341055a04721a0c439011a0ebc1a083b2823b2cec5dc88db170e04745bf43d78a8a13121d0c2610bd90bae1fd8b511aa62e6a0bcc0a317b2308408ec4a90c8503ce1da849d0761007e00f811d02f203cc055820f18c5093e1f085a50b89047608e817901e6007c0e2830b049e0f841f1841509de37ec1d986d9093a16e430f82a918320af46ab8c54849f07040ef85a50156171421382ea823b0474106818b0552007c127801f023a08340c3818d01e628044fe835318d206b40c84353873617641e8858d076a135c1d78425082a19ec2e0424f87c2055620a85bf0766127430f411d82f203cc00f811d07c20f8c2778155038a0c2c36c85b9189a02ac23c849d0972187c15482c1057609ec60b41558432313208ec01f02f203cc62689ff140602ac10c81c10b4a171420a8423023a31a412782f5183104764fe8a0107360472085c6350216162a08ec3af084a0ed431a858a81e703cc055801f01e604740ed8213093a143423c411d82aa076c0e0837907f608645a88c93023a107c23c849d0e5d055605581db038208640aa8726841f107c1f284ef08f212746a641558426127410783b281e7007c079835302aa33a420f851706ab028c61a4155803e076c0e080f30432)) (q (ReplayFast.packedGroup 6 0x1b3400d454f839e0fc418584ef0ca5112e2c385bf061e176400d86791572176400d864702310c3e2c385bf0bd215d41878663156d0c3e2c380150cf22ae42f485770b0e16bc2df80b90d461a7c1ca839107160e0c312849d0a9e0c3c00e829314ae076c4fd430f8b0e1a7c3518625093a153c31382a90bd215d42d781d3061e2a2c54685e10bde0602187c5870d3e1a8c312849d0a9e29e42d781d3151a17bc225830f077a010419781ce861f005435286a1061e20da225c5af03a617bc2b185750ad202e424885b70d420e541c18433047a112c41c45ef841a1904219827f008207322f4c5870b7e02e4351869f0c1617bc33185e90cf22bc43128627093a0aa42a78a85151a0a4c51c8d7d0302268421986408c1716bc0e985870b7e2bbc2be8a0d03b6299c02081cf0c16005433c8af10d3e1a8c312849d0a9e0cbc542460b8d461a7c2d1801b0cf2191c31a8af08b5f161c2df85af0c16161c2df85af002a198c30c45af817216bc55145e1947215d452645af8bc218a42c385bf0232191c2d746359afe1892314c69f0d461784312849d07ea1b2401f83f08bc3161c2df85e10d9a186e00d85a1002917862f08679002a198c30586198aea2ada30bc3b50b39182e00d85d90bd217ee2be8e1a8bd3006c00a85d90dbd178608e8af10b5e15d43318b028b0f1a7c35085870cae2aea2c3c58709de02e401f873d15d22c1c23584a91c3e27ba2c3c4ef01721a8c34f8625093a1cf42358ae8817337e405c412f843a071205cc0b9025d0fa61d089a3135626a433c801b002a176433189a10aea269a1cbc5cf155d04be01f812e81731acc1f380ab07d2161c1cb855b0706054405c81130249097e1d08a6914d6097c2f0801b0aea176453345e194e2097c3988a6c8bb7191c55d45bf87422aa22dec3ed0005161e0538e3086eb080c02f42418482107c54b42418b6e0f6c2b6855b087617642c083a10bde1a9435186a111fa23ec2f9885704820dd40b8857e83931a8434f840f09de070c18581c90cb62aea299c4a508cd084e1d08395071608340cd8203040e0adc6ad8212873f18441cf44258d421a7c212452d857a187206bc0d70205078e70981e313ea077c4aa41e383b6078c4ae451d8ada156c6a5822b087d145e0d2802a881f07041f2840f02522aba282c17d14990bd617a840f8d4a1a7c0e0840f07c9133e18a81c489431a8434f8616893f1ab4369446d831e05f222ec3b50d461a8410085870b061fca0fac1f50815113655b844b954612144e144458306189a212c3330cb102be21280af03921b5a212c6a50d461a8421281c90c8e229c45585850f91109635086cb084a16143f586490f8d109635186a112421924452442387160e0c054833684bf097c53543bd8d4a1a7c1ca8383047208dc21a85cc8757069435e43a18af6280c00789c286c71a9434f84310b990d4e10f817c8033035c00c4341815237da18bc3170682298c2278a3086830d04538844f14a50d062288a33089e299218bcad516021144571430f8b72210217ac1c903850bb6319861a85d70f3c156ca030012250213fc39507220e2c1c1898f0426286a12fca710cf229ba127ca07001e271a10dcaf30cf22bc2040c0370101084e10e82191319075e352869f03ad077610c81c083af066c0a18800833f0e541c8838b070637120cdc1290d4a1a7c40885bb102905e61ca8391037202640308003021201f20aac2fd0c51052e27184db075504762ec85ac821726544cb857081b714340558476819b007c2bb80db00e6033400f8d0515422a742ec811d0b8a065420a841f084610940858ce8823b2a74550820d023a33a420f82b7033d0476106818b030e0aa40c6815506a60f8206dc073019a0b946828aa1153a325c5d885d90432170c2e28195038219ec20f83f507f610940e98b650c6a00bc031858d0132065c59440cd82f2036c039801f019a052c08e824f083e066c0ca8ce30de209fa08ec0cd029607740eb81d300e60b9400f820d043604741f08415083e04a46688bad15260cf401b808108ba097c250419b99a20cf4222411d8a3a061c0c681a50742066a066c0730c8a04740eb81dd019a0714127830b082a0ecc24e872d07c6065427786d90d3a16e430f861905520d641768e09062e2a0c39240cd823a077c03982e50b6e007c2cf860f041a06f40c3818b031a068c0d082f50bd2000c05480a305c60cb41b880cd07c216fc2de88a8819b01cc6168a7314ee2fcc25480cc81b705e415680da8337169454a8ceb15222c941e883bd0335036e039801f0afa052c06d824f083e0baa0a5c07305ca07040e18213041a0c2c25284a902950ab60bc80730b6e183c08e80db038a093c185841507661274235844109de0aa432f818b0a860dcc31640db841a06f406d411d80e60ab400f857d05ca084c24e84a907660ec408e8415076a03541878c3685d711140ca8cea82f305e403982e505d608640e0824f083e0d045d6803700e60704127841f003e15f4001844501520654671434180e608640e0824f082a071418582e507660ebc24e84dd06821b2432f4341893a16dc30786770a8618b42e1861f098a0dcc2ec808d099d0bae03982eb08961ba464942eb803e01cc17282eb082a15f41d983af055a12741da846716a200c438880030bb2162c054863319210bae1f08c870152) (ReplayFast.packedGroup 6 0x8ac0bc40f5802a0e541c881b5037201041d086a50ada156c1c18109101a078c12d843f047603d4094882c81272a9455783a115522adc00a809302e215b402085631b761a9435186a10ad217641208119033e217c49385f50936241208cc6a50d461a8446f88dd0be6214a05cc6a50d420e541c8838b07062aec4b2866307f6237a049c015072a0e440da81b9074201042b6855b0716024c5078a11142a283412083af082a10fc05c89f50212046410540b98742283c1ca839107160e0c15f83e1041a0fd41fd8953005e05e2049c015072a0e440da83a10126074c08480b914d6076c57a40b9802a024c1ca8391036a074c08480b9001e0e840f181b90232272c12089c8823301042b685690ab60e441d783b1087e02646a980d781ae009a084c0410ada156c00e83af087e147401c81cc81730e8457b81db14d9024e0078d8113a200540c6816b001e0e844e589c90bb216342f985aa802b1a943518aaf0172079c00a85d90126167470d409383ce005455785d9033602e41758e1a802b024c084819b073601041d086a50d461a8434f856d0ac6249c47e87ef05e6005430786250752230c10084d70c761d0c38581190812237a08cc447077d005635086a50126042447e86a3124e00540cd80b9023215d455c8611122235141008aa482331a8435186a5124e00541d0857f1572167430883a91221042e02083a10ada158c20440938212066c0f380b9155e0e8435286a3037e093c2bf859d0126006c0858ab90cf2128455d410b8d4a1a8c34f85690ac618946ae83a9092223ec70a88e8812715b402085630742102435186a10d3e15a41ca838b0b42024c2dd810b0c4a35741d48491105603d446888cd0406071c2f8865902322c12085c5a10ada01042b183a10812024c3668abb0d421a7c085424f83ce093c08481bf0b420f82127c24f037e0424250424f803604240cd8aaf049e1b3455d424f8aea2a942b180410ab63574288869f0d46189400d85db0d4a23d41d486b4823319e43238b031aba0464572410b8cae13bc1ef4109955e01041d086a50d4215b42b184090212024c12785b911bd042612f856d0082158c1d08409155e06fc21384150336079c05c85690ab60e541c8838b07060fec0858965075e00bc1ec80030132018c03f81090cc9093e55781e70ada01042b183a10812093c05c825f037e109c09486a5072a0e441c583830fae20b470d8dc50ada01042b183a108121a942b4855b072a0e2c0c7810b144e08ac1018a5d03b6203212fc19b01721a9435182eb0b39093e2dc86b8837f010405c824e8337079c05c8041155e1a8434f819b0cb20c2c12f812904e20a4c0ed81be85270074531841f053d09c6503841f1409097e05c838b072a0e8400e8203008215b42ad843b03ce1a94350856304be204c47e85a50812234a12fc0b907160e541d0801d040601042b6855b0876079c5578563052602e41c583950742007410180410ada156c21d81e7155e1a942b188110b4209c20cdc041153602e40f38aaf033604a420f829f082628120cdc0b907160e541d0801d040601042b6855b0876079c557856304be066c32082938b4e09c620480f484bf00740f38aaf0d4a1a8c34f82bf04be0a7c3128ddb093a299c30b83d483cf0e8412480b98b7e010405c8a9a8283010454d40b98aee2abc552857d00821a9435186a10ac6156c2ec80b9156e09040cf89270c662ae46ae814115462aec28884f51239067e1c8839507060e2c1fd89650afa2adc35286a30d421a7c2d386631576195c2778141157218cc207881b03de29720a0c69f0d42195c27786a30c4a357424e8668817317642b680410ac636ec2bb857d0d4a1a8c2b480b911ba1f5c2c488b107a62adc35286a311ba15a42b186330282386424841418d4a1a8c46e85f111a902e635286a30d42237c3ec858511c50106020819f00390106020814107160e541d082030aee05bc2b480b9040e1a9434f856d0ab62abc1b185cd0b9e0f4c20a83bd068a130446d853704e20e9c562414181721a9434f814108960d8c2e685cf003a0a7c20a83bd068a1ac41d341418282067e1b1844a82832a5c02086a50d3e0e5c0dd80b9077a0d14407804107421a9434f81410f062bd20a0c0b903760ef41a28ab9033e11242d186a50ab615a405c81bb077a0d1426081db0d3e15440c1878300820e841c8838b0282284401a857d03ce05d20cfc04101721a9434f819f05260c3c2e7429383761a841c58383073e0a4c39e8a89066e2c0418a8808873f1a842b4855b0982147c40b430f8892067e187819f0aee2a921a2c6a30d3e15a42ad8344861f1a9434f830f089617342e78415073e067e1d0819f03b62aa21cfc1bb077a16042b6856907a60e7c2c083ab08b90e7e00a86a30d421a7c463839f0b0a2ae422287d088970104557430f80820e8435286a10d3e112c2e7884115ea076c508830f0d6d112e2c081bb0ada15a41de830f0896060c1e9820088971a8435186a5124e00541d0869f0c4e22243098af903b6285a187c5810d4a1a842b6856907a6230c1d582008083010405c8aa2808316bc0e985870b7e0e8418785d9089616a41fa85e1008211342be854e889b16fc225830f0bb202e4226454f83c600d41f884ef0231113635086a50ad2158c248844d12090106020854e8bc316fc18785d90b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c13a86271b4e0c0c26f86050f0218f2190c2d50d06189c6d384df0b2e18f213ac32107aa0d4413a444d85ee0b9a225c4a50c850dd61c9838902ba05841ba44458e0631ba21dc31d1bda09e21a5c413069510960ab8153094e032a211c21d0b89104e1d88455076510461f8845307e5103e054827905ee09ea087c10f00c90806229819f08f2080423b440d86ba0c6439f8148824702a4091401b871e056c1c0815f01ce006c07443e98d0617321f3c16102b610cc03f43df82c2056c0ae806107ce01fa09ac15b02be029c09a43d58642196204ec45901390bfe17f82f7031108261e783ae81c30094015846101c10816102838704110e161c6838505ee05d41e2c57b040d0efe015802509ba11840a143bd8996155c26343ab89c6136c1d843a18c5e189c259863c83ef07dc0fd8140873f0dc42a186230c590e6601d843307dd0e5e2f684a31bc10b6616c818a872b129c233439186c60e2e17d8188870700cc1b7c1ef039d0d8e012808b0a2d0d5e243863f0aaa1494316865e86970f641d843458e260bdc07b433589d2189204ec25500f60272192c54706e2146218dc5cd062f175412b8de086230ebc1d980958a760252187c6630bfd0bd610681cc85e7160c2d442eb89b61322156c4e90c790a9611a818a854712fc075429f8822158420642938c4e18bc26f863c83730c1c2cb81b8849f13d41f24017849e005a13fc1d106960732138c22d0399025626e809484bf0c940e74249830e09240e8424f830e09260e6836705f2086a072c36f01ca15140a84241884e0f9210dc2590696050210ac3a90879084e0b0815f042503d60ad815f01e9084e0d28024840705840ad822b00f9080626d81eb8a82050a0f3c6830c4907962e785d50dfa061a0f1c50907e1075e31083568393029c25d8474838f150c1b886230a3106fe26e84eb01d506d62768102836716cc2c98de0835713b431e419f8a46149c23b419b835602161658188802b00540424179802a08520b5c0150e29025600a8094828700542b84141802a0e6209dc2a5070a0a8a098c015039a061c0c581eb05f20e62094c1db0f1904661068dda822710541f9410b857235f2084c31504d503de0d2818881b3121423440d7893a190a069c099004d02e619a81ce815f12a423340938c8e21c202ec3e5082a35fc1d940418386169c329401d857209a200dc4bf05c100560a0801b002a1a7c35086591575006e02083a10ada158c20480b8802b00740498033008215b42b180151b7607bc05c81ce802b006c322801d012600546a586a30d3e0e541c8838301720174069862501ae0b9c0f2831b04ea213c2ba81b5015e2a9206bc093003a00cc70f40d3803a024c0198003002a352c06b40b9803a024c01986a50d3e00542e781c70226019200dc3f50035024e34f86a5002a173420a84a1003a0e8400d8abb01260f9427a80a115c1024e34f86a5002a173420a8a5d09422aec00e805d0d42186c1e28093123a169417a4093803a13d40508aa280bb01043688de4803b006c1ca839107160e0c2df83fb12c9006e34f86a50e0e005602086a30d3e15b42b4839507220e0c00a801b0b32042c00e857d02de0f6401081a50126042406c803d039a073c001823d06160cbc08c80d701460b7c312831b0d9e0174069821b04da2a2c2df85d90171036606c80938ada0104350869f0ab603dc21f80930cae196408cc0371c01024e34f86a3003615a42b680150b3200741e980f707521894020855b087e105404983d9034a0e0c0b7810b07420e4408c800308461b4405486cf05c2034c06a831b07c2079409d41198ada156c01b843e81ef007400a8569003616642b683d9034a0e541c18239004202042b4856d003600542cc801d07a60ecc1ec81a501ae000c07b801b002a15a42cc856d003a0f640208171034a15f408c8395070608e40b7810b031a2abc1f4827f01a6109c41085048233006c00a85690b3215b400e83d9008206941e983b30dc60e441c186a30d3e189c16f8d5d084a1274154831681af1a8c34f85690ab60e441c180ab014602a426282df0c4d024e00e80150ad2006c2cc856d07b200840b7810b1be100761c5839507420074101801b002a0e442cc81b90042042c02086a30d4215a42b1857f155e37c40f180931bf200dc06b8002803b152c00e40d38742034c56e40f585a6039a00ec03d00360e4400a83950b32007407a81b500821a8c34f85690ab60734001851d03060ecc31380a309890426019806281eb005400d8599074215fc1c883950d461a842b485630716082c18880a101af02a424981308037010400d8a9a812715b42ad8395070610fc11d81d68037006c2bb80d7012629741c8838b072a0e0c6e281db0391035e0208015031a15b42ad801d075e10fc01c80d7039a0834115817d144d035e2b680410ab6006c2bb8015003a0ebc21f83b1072a0e4406b80f50365035e1d0838b072a082c2b483910132035c18840f5835a15dc15640938742006c2bb824880370e84049857d04922abc07a85d9003503d62fd8092803700541ca8391012615f40da856d0082158c1d08409023204240dc86a50ab60e2c1c1801b01ea0fec6e28a5d12ca076c12d843f0476084c0a14119802a01041d0856d0ab60e541c582030232007421f83ae82330e841c583950416201c1018391036a) (q (ReplayFast.packedGroup 6 0x7040ea81670d3a1a6c2c641e985e60edc55a8579154d07466038573180904c6098861117b104c6253820b02c6353435d822b000225ec5c2822d04fe07a40e8818b06ce04c20f0c4a70d75076e007820b0d320a241e38269055200740ed81e1025206340c480ab17bd078618c869904160f1c0ed828904d2007414882a903c208340c58bd686331a6410583c703b635a4185828904d2007400081bb03a208340f0829181561a420f0c4210d76031c03b41db851209a415582b51ad2129c1d2846b0bc61aec1dc83bb09ea13cc1ee829103b6078418c840d0dea1abc065429185221e321e3c00f0d320a2400e85e917b2129c10583c707ee00246a68b0f16fe30240d6866a87ef0f1c25383f70416058c5f78d4d08d613d42cf8b831822305411a801f03ca1a0c60943c7841610846ee83e5072a134c27884f3078d0fde2f4861117b2129c10586990b3e058c1158d4d072a11ac240847d09e60f1c4bd81e9176d0f1e2128421001237741f083f7078e1c2c4e086748417003c1054699801e02ac10585b9180616a625383b70d3a1a642d4846b07ba178a105c201180107a60f4820a876f129c233842508d60e942f185310a260ee41db8dce8d4b1c2c38d420181560802351cb6d0016302a12fcc6b0af231ba100c25f04021a865b2800b18051a7e0058bd28bf717ec6854695801e2d12123c415048d1a465f68b8104562f7a346cc190afa30f2344c4ef0d0f1a0c32f467f96ba002c5f9467d8af619ee3388665801a1992338c647169519a62bd8c548c8f00343234667969619960078b408cb7301c5ec8b0f0496194e10682b68c8f002c5e6464180162f9a100c20104be028c31b463b894a1dba31bcb4700162f2a31acb690016301a314cb710016303a16fc2fd05bd188e012808b0055082e000820a8c4311a41a38d668c3f31341158b8e8c1709746f045f18b5e15ec68845eb96fe08ac5ec420b845a09fc0e6818704b2082a12fc0ab04be182c05585eb04be342c2f8861b8146300c61a800705162ca413482a9057203dc64b4619842e37f230bc5ef18a9184e0db81748c230ae4276460b81523352276c00109d918162ec84228be317c412f8c668bf715f463345f580122c822f9c0ab18cd17c612f828e8bdf003c5f9428f81560a3a2f5c25f015617a42be800f18cd17a60558c0284bf028c12f45e58c62178632e862b1a59176e5dc822b193d0d1e185823189de08c42ff422b800208aa179c2f31a3a15cc68a42f38aea15e4688425f868e00042ed857b0aee15f41798201187630e461b8c3d0bb2121423484ef07e60fc420a83f50b8216a433b866304be3102179c5db0afa15dc2bd83470002080461c8c37187a121423380d9094a13bc61f83f307e214dc20a83f518820e8c33182f30bf1176e1a382010b93003c60c45bf801e3142245c17d031a122c13541e983d208b40c582f9030d080625380010402178a2ddc009161d0d1e00083468b73302c2ba8c048b67069433542f18d06173a115c203002f08ac00b82f08b63002459645af98d215cc63545a785ba06222d2c28b0039168e2c481908b43003c0048b1081a70264069459d8012003c58944c78662073a069c0d3098e00a22ccc0ff0049164e12a81408b1300240078b0e862f1a0c18b83e88b0f129c23543479796129c1a343a5894e0e92275cb8f080f003c5bf40ff81fe040c275802884af101c0a141d7841206b40c3818903ae095a04fc4b90761017e02f809f00c90c0e181863c8b0705740b0805e8937136c24d434f839e0d3c153457f815a04ea00ac36d002907a6000827f045a07a40c581d10ae30d9c0a0441186ce0da40c543ab895a0eac23a41eb87e610440f5456d82820b2c0d445578aaa155c24d45698ac2159c24d45638d06195a0d4c1a90311157e2e685b10cad156e2e685b10cb10bee17d810281871e2c06187ac8a9f11d42a78478820304043c54551885e17942e842578752095c1d4859d08ae17242f5454f8a42126a0f8c03303e115361b9851a84af095c2ce427f845a09fa0ffc43d0a7a150402c41f983fe07e40a04547815a151a2a5c6830c4d151e16a82768a8b10c41f9831107dd128e16984a28a6f1a0c12f4527815a09da216c5210a4e0fc21ffc035085a0ffc1f74347874e080620a834683c714240f1820107e5148e29081428a3f0f3c1d8451d8512007224cc32f0d55125e24c855f092d145e154849d1b4d141627a846889db09b40fec181061607f226fc5fd0803127415483d58c6218aa12fc3d5006a10041f841f183e2097a26bc09507e51006200846483d307a411281cc86c706941b14179806205e21c8c1a507210926124818a870b0be41c243df80020f7a087c001021d0f9e111854c840700e410140f5814a03d20d9c45f03650c2601d83e683570c240d541d789be075a05cc03d0171132e0568474836b0c240da40278006009c05184c7860a040a260c37f071a0b7a251c0a504ed02c641187a101621e22250c2dd03151246128823688c3094c1b68183046d117625f83b088b305840ad87b30ef601ac41844538cf2187a1eac03508060fc2190c4f507c509d60ad815d024d06e60b0815f004d006616a86831b4e189c13a84df07aa370c13b80ad014a062c0c48227060e165c0a08de300320c840b084c30afa15e40dc8397004e0ea42e643d585aa) (ReplayFast.packedGroup 6 0x56c0d680a50bee0122090c08903b21daa024c1ad02be056c052804900df0aa40734049835a048c0528deb078a06b40528393070203d411b8123009226244ab85bd014a011c1f58002809306b40528393070203d411b812309de000c1f583ed009211ac4ce4049808e1cdc4ad404782c2056c0ae8049024201bc3fc80470f3901be035806f0f5d048e0d680f50aba056c0ae856503fe14440918e09006e00c41548a250be6265439b85ea8be70e3c1c48393070225ec39b89b883ff2a642f9815b02be06b405281ff01ce0aa427781610c72362c04145f383fe081c0d680f50be6255c01785828be706b407a82e1801626ca0ffc135035a081c07a856f07260e040ff82370be60b822fbc49d01d117ce09a84ef02c205742f983e307ea012403389668be713bc6c442e1835a03d44c480a502b6057c4bd80e7000e0aa40368936835b29d4038c56f0ad601c409a81ad07a606e42f3429d800e26fa0d6c1ad0aee0a720d6c071014e09941c7816102b60e040af80e7004a03a40d682e08be325ec00789828bb717dc49c42e189760b8226ac16102b6057c0738025055217c214ec5db127d01c630489bf153e2acc051815b02be035c074406d82c2057c2f88024809f056c0af85f2809715941c484d5040e29845178ad115ae2b6c4b4821703be198c3ff404982c2056c14e80490096013c3b280710ed5012e0b0815b02ba1d7c038875c8093056c0ae804b00da01243ca429d8c3e012414e461f82c205743b6804f0ec10cde2ae815b02ba159419b85110152186e01b81248c1315f42f145f7801624ca2f9c2d701cd17c60c6817e8bdf28bc50c8a3d00e6293a2f6c0a302490a760ad815d0f3e01ac3cb42078bc615ec1c48393040e00c414e43c58bc60e241c983c4866f15741c4856507020cdc28882748bd7002c4ad45e7937e001c49f44598afa18f2088c16102b6044422c45e393fe003c4df45db801227fa0fac56f0aca07d420445af886a08e20bcc56b0aba056c2b781788b53068c0c444fd89c2040a243c4870c7e13f4294842c8b2713242a742538312094c0c5458d844e061c13085d089cf173c21b851886030c0429344e189c2139c23a458b89ba350a28ac4db0a52050a215c26f085513e61ee85150ce61a3c27c45718022000a2b6c2550ba5131e1b6859285b30bdc2b8401585ee131c00a8da8845f08cc16c4203845e080a2a9c0ad08f2126c216c0ad08ed07ae21681ea8aa30a54163852689b30b5c076444d9aae113417444d7992e327c2428bd8897b00442008c9288730ef426284dd075d0fc60008da883d7136c0f543d98a7a050a1c8ccc5043e320a191c38d0721089601f83f081c700fc071409d807a0272101c225028100e615c8038804312f4335802104c20e5a01cc26d09ae060200bc2030072005a100c03b0401055e0d3818882a7054c0ab80c883e7129c6a6409d83e60c8c0e74029813a00a211ac54309b1008621c8133046a00841d784dd0aa20f620fec1fd1ad5040615d873681e302fc00980f10201143e27a850e8a5b0ae4227450f8dca1142278c3c9081204e46eb422d845a092226bc20d06161952187c28b061d12f621c82350ba1112625f862a877307bc1dc407b80f60eca202c42707ed0c6e18d83170a86131212bc40504ad009e01380288867074c2244425897a10dc1d943f18a1e0fc220bc6830abe195c21b842f0cda050a111c223045215b2206c6090cb11006000820087ef087c6ed43cb88c603320ebc4151bb502060eb851e804310e411a866b010200841d743c78872356a1dcc63903990ede25983cd07610e6631984a90a590806184820086df162c2e083598c6219dc31242c3879612cc1d84201873210cc1d784d70765004600882910152004410082b581563352100c0a9094e08042be801119ba119c2428bf2840302a4100801118a90aae17e863c854b003c5e542918152028c616420b986602946694201815200442f741d5801e3002098c0a919a502de63380a71831004605b81310156004430d4131802204c405585fa8197001c59840b7826217cc008c131002202dc1ac8354818b15ec66140b7894e004405b857b0afa301c3218d1c816f08040988011054a0bca00ec3e9062e179c2f6401180220754100820a80230a44152857d0aee129c155813108ce178c1d286bb084a11ac20b841d09a6144c05b848517ce30141dd859f1382154c00886db0cb617dc00e40b7884a129c68a8ab50b52154c05b82c3018a032c15a8148854b04c42538bcd08ce02f41618d4d0d7600741548c6d171e0a9462643598af6028c61c43198b5e15dc2f842f399f615ec63242ab85e60aac0eac13103aa0d64242828b01b20c6422584670bfa09a427a84011a590d66051868c86ab028c60c43198516121431042f3840204c40008c6505e63002186c00b16c50bce2be8cff1ace0c2c005836f16c50aae25382910c2204c423386bb0bd6187c242857d0bb50a46253813104023194600827f8afa190c67f422b81560d52105c0a3186504c6007813103a907a661480a7197d076e5e580a7180507560518bca8263003c09841d18156341a0b3cc9b0af2327a098c5e9001e04c40ed8bd90a3a07a2098c13103b607a40e88be70512129c1058d6908ce09a41ac830d090211f415482ab084a11ac2f1818b031213cc20b820d031a))) (q (q (ReplayFast.packedGroup 6 0x15d40078c0a8927003c37785b888bf11142bb8c67032215d42bb8c6f0022318c28f849d0c862f3222bcc6d02223192222c0a919ae028c61b8c05088a001c595800f18d209a415482b901ee3262013c00104b602641db84f1004d111614582871a2a15f4634442b9a0a34246ed8d06812b0ebc00083b307e602541f743eb801e303a1c8c00f17cd0d9e05580a919aa334c2878ce086b30d641f58b9a86b30e4410b821d19390be627d807e83ef07dc13d42158a820852158c2f906b10126183804884bb0d9c21540b185f202c20e4c0ab03910296053823880c3029403041b384ba06ca12cc62b0a86189a102c20504b20ac221bcc95028232f221ac2bd194105060008140882f37cc6024411801e19c2206c5410a861732205c4570ba9100e341829287d70fac5db43ed801e2dea1f5c21917490fa65f9848519a90f7e21a80e287b300345b543c58cba14fc32c43818a8e0b541c043c188ba0b742d3859b08910b6e16d82cb00f90abe28680db06ee0ccc15743bf87f604721d5c485179503ae05180ea87531a5c3404197962e31a40cb8c4c87271a5c1e041b18362331a1c7c5590ace130a1c4c527070307dc6ab40df81be376a0fbc25303160bfc0fb403b807604821b0c6610d06158c32c84ef06160d8423440fd814e12c407e80ea837310dc0dc437b9b2e09e21bac68b05b60a4a1b5cdb503890da616e8da6848f023412384d0825b00c4096435d86ba36c4587435d8016001c584435985ce068403e434b9652001c6014349800e2ca2060c189018205d219bcbb517762ebc1e58bb08623109c6ed43098c822d6a170cb6100162ffa16cc2c50b510a762b38dcc808b011403a4275896e01ba137c4b70a9d051e2ba8de0812f025c24f814684270dcc109415b8692056a12bc0350241092614584f6847b11dc23a84fb095e01fa0dfc6330b21030613780c0825706fc1a54125824a05440954093812621ca11dc4bf05ba03ac0d5862a846f0c2c1c141c98a1608dc23c406b897601ac0e44239897201ba11bc50b007e057423b406f80de11e2116c50908ed088e137840c802b00f470480150931086e13082f900f9084e28d862d047608f40f88134840f0dec1c3823a840714f421f40b186ce02c20ffc2630ad907e667a8315197505261ae81488093165c024415186d605420fbc34906d201f20fac03d028107ae0ef86db0c96070a0f1c4e908aa01fa0dcc42f00fd06de2228c66836332fc2428be6835b341c68e8485180d060e298844309f10146028802482f717642e141798842093a0b6c45508be0fa20b5c27b04ee10441a4807c8037006c26341618036080a0afc01b0a29057600d81ea802b006c00a415b80360b620a1c01b04ad050600d822c826b006c11141238036105a090c01b03c5044600d854481eb006c0fc40e980360c42073c01b03ed02ce00d83be812b006c04a40b18036086a044c01b0491020e00d816a80ff006c0a1407d80360502038c19904f101be00d83b30a7a104c23a83ab0a4501b633185f906b2193a035c2dd031218ac2cb83070c06139431e406185ae09ea02ac01b0a42124c25b841307b20eca027c0a509b1012e341854b0306173a00dc0550ade159400d806f0815006e0b0815d00360184036401b80da006c27782750616296c01a858303a6070a00dc04f12c6006c54f805502c20574025806b1bad006e027805512c6006c037c06b02c205746eb406b83ea081a00dc96300de118c00d815d02b61e640af87850ad615944df849301661ed200dc29d127e057c0b0802500de118c2b5815d0aca26fc249801b0eb61d8c059877c803700d414e893f0b06006c4ca806f02c205741c9838102be01ac00789ff1b3e084c0b682370161006e00d83090b0e2a4a037c06f132a0f7c6a9406f806a160c0e98055080601bc52d83750bce084c6cd8a2480df05840ae80619b3e178a02ac16102ba0184027805512c50186036816102ba019c0308033040d01b64b1804f801626fa025c0ab02b60574025401b8036276a025c50b007e0492024c6010c79011e198827a803706b4052815b02be01bc14e81ad014a006c00180330bb606b407a806d05c2255a00dc0710092028c023801b02f2257a00dc0f500360e3c1c483930702012c4f8800f1369012e00d804b13e6003c4db404b8036387c0248275009600bc6cb85f08097011c00d838f07120e4c1c08953001e2532023c0490146011c0ad815d0c35011e00d807d040e0e4c1c081ad01ea08dc023899502c2296c512893f13fe085c0904047803617c40af815b00fa028c07481ad07260e0407a82370aca15bc021840b040e1574023843d075206e200dc071003603d453a401b80fa081c051804904ea15ac0b0815b02ba15bc2b283930702057c00d80e7037200940d880e90552162c0c6807f07a6013c09a8dbb0af615f4033808300d208dc1998111008e012c4bb84f512d9020e0b0815b07260e044ca8083066e083411c85b702f617ba00dc07d040e028c0248275071e056c1c9815f0036039c13785770c25006e03e80a3009201c42ae81610ade0e4c1c08a5514fe05e450f801b127a03544af843d14f6264411b8421042e02243b8407f80e20e3c1c98a1f09aa06da03ec04902b6057401f85ec809305840ad8393070206b407a8123009200ec03e85af00fd0126091850b02be) (ReplayFast.packedGroup 6 0x8ac15c87170161041e0548082816b03c405a40c998c615ec67640b58022038c05a8c630afa02a467880b10b4a076a05ac0e3028616040bb80a90162076c15c861102fe06040c9820d016a15f46288197089e10441e38c6c816b00e415c826d03020d6c0a9826905020ce438b8069156a0bbc02e80b50f1e13cc0a480c881c70a44051868d01620eac38b828b0492119c15485fd187e12741ea40818022028c6184039807210040718cfd00d230040078131014630cc04080ab19ee300408382f30afa33fc242871701be0ae464a40e3807210040348133093a02ac6008cf7001e190c083809d8afa33fa01cc01119ce03c40088c630aee33ac2bd8ced0afa33c405180a9186202c40ed809d1976005c01c84bc813b0a2c0848cf501c608941ef841507ea33bc6ed811d037a359a024c0a9009211142bb81fc8093020c0088bad000201245d78095022203c408c8415176e2e3c2be857b17722ed405580b1176212146ed80df06b101260f88bb7009215f404e8b8e83e307c45da857b03fb03c45c741f18b6e00445d681f1174a07f41ac81c502f6133c1858677177a02ac32f8bb109de01720fec011175a02ac0588bb1001e037c5c784850afa2ee20f8c5d900222eb400081f11736022410685c502f6105433b83af076a0f440c68189055209b418581cf03a616ac33086490cb22ef208cc011175a000404a811101e210545db8b8f0af62ed40518119170e020c3088b9a83e318440518b8680932ee42c080a301562e1c0588bb107322eec0088bad000204445d78485000e2c2c1db80d90e2e141427782b9177a01245cd41198232022204ec00f01390796000845683c7003c631408381e20044668800118aa15f42bd857719ba33642228291017e02ac1f48cd503c6321c06f8cdb022217741cb8083082a0ecc1d785cd09ba1034262868306cd020e0088cd1000231542bd8cd90aee1114055857d19ba0fa466a81e3190e037c66d811119a6050465a85dd0162093c67083cb19be03642778687064e020c16d85a881bf119c24e83b107660ed420a80df07a1078e62a8577088a15ec66c81db174e0044668800103c604c404a8111082a0fdc66d41e398aa15dc2228177015633542be8cdd07d20a4405f857b19b2076c5d3801119a21414234846719c213bc24e84a90766337c20a83f719b61a1c6d381e7065a0b7a0edc01119a2076c66c82b508c603c462a857d0aee3374222829107d2119c24e84a902660ec41d98cdf19b60ed420a85d906dd076e2bd80f118a906a60ef83be81d700440754191801e050e222857706aa02040548c5482531114087c5750ae615dc00880f10252318a07ac007161503c600780b081d733440568ce8816303ac04ec5e900222ffc04e8c0901e2303421280b107660ec407a8c0f1b4e079c27482fd0b2a078c31e86010a02158a07ac09d181200445ff80b1076610540008111049e3002058c01117fe000404e8c09022230040788c0d097e12cc5e580810b0202c45ec804b0a1e303a025c4250092140403f842f02da0eba024c68302461a1c2b181e50616089c0ac83970092012a058c01117fe000404e8c09022230040588be701e2303415c8dd504da303c185868900b902c60088bff01e2303404e8c0902822f6405884bf03e102c6058801117fe000404e8c09022230041d9841501ea093c60740f5813a30240a08bd901e230346d382a909d902c604e8c0902822f6430881da813b17a40088bff000203c4606819117b2387c5e580810b0216dc04e8be70162301c2bd8579179a302c0048d690dde0034587831505522d041db81a9181e094c0c583a10d0a0dcc0a1821301ea096a058c01117fe17640fe8c0100ba13bc27a8c0f016210541ee83af032a0ed410683d1031a061a058c1fd18020f8415f81450b820fd41068b410cee062c0c3865f0162043a0fec01117fe0254200841508462dfa04ec01117fe00040c88bd91c3e2f2c04085810112005c1068b7f013a301c6ed8415084e0254600409d81e20274606419183222f9c05181f18c222f2a0c8c0a30a5a2f2a078c191181203ac05180ab1796300c25482bd08a603c4136419180222ffc0008111180203ac05180ab1796300c25482bd04861144078c30b01e104d615d81fc81e3110460740eb81522fca04ec5790af62f3400080eb17b2022404e81350b7503ae605801117fe14745e584bf0dde0aa422481ab01d502062228191010200443794081888a064404083cf0b11023e0078c0c810311140c8858901e20ec42378471096e11140c885770aea15fc23180bf04ca15cc040808f0336127c00980110512212c4268849001e134c28984890d4a0f0a0cdc2b9086906462bb857518de2f340c885a5189906462ba85770022318c2b9812981020642083cb8f08023192078c4450aea15dc0838c6f01e20a2c20b40f1820e11142bb845f057231340088c63057a31c416185730aea020458b849304ca31bc20b84850276125c078410788be0ae415484450aee04a40838728825311142b985b108be0af415c82a9088a04a40048b1d166606240c582530282066c2cb82290c4e096403e854d03e20034584412988be0ae415484450aea04a40048b3082531c8c0c4818d025212be0048b1e8927117c15c84450aea15cc2bb801119d2319c64b80810b39117e249845e893f)) (q (ReplayFast.packedGroup 6 0x44464a80a3184202c424b84d707320a2c0038ca1163a10941db805d09de13d4651807b0d0e130417d81510c86056c061405d8022324c0008039193a044402e8c94810302042be82b9002e012413486110e6e331c14580b08103058c071802680f7035c6d3404b897e11746d381e7059a0ab2013c019192e041c07881188033041c00c8039004e01ec0258d09002e06ec05f80390162003c63680b50732001c6928b2f034a0adc1db8189040e0bec165801b0049012e03d80270032160404080b101063434007804b18ce343c18a8159034a0d22041c2bd001e1c5c2fd408181120064218807b004e02542c080b1001e02040418099016e031e25482bd04d202f423340b798e215f46944099801e03641cc84ef09ea001c6388d2d1666069415b81590b96045a041cd0107320272040c0b1001e10c4040809d0516012c0848d02810302c4007804b0102062c0c485cb049e18bc3138c7309660c1c22c40818552375415480b1001e31cc2be87171a5501ee0138019011202540bb807b028210c465f80d10162003c628857d0bba331c1cc80d9000e093c66484ef163e332c0d28687064e0b6c0c4407b8072342403d80b0804f00e401380d280f700e4007807b0169009e0518095011200640138c390af6172405840278456160401c80a3187610c46198081187e009c025c683009612cc19a83b081030f2c013c24f188100660408011007233bc67480c70152020c04c8cf301e2318c2be8cf101620a2c0138643021213bc24e800b19ea006429b8b60813302a4041801101e2318c2be839919e1025620a8089811208342c0810701e2004401c8187013202c41458094813302d40a485d10b3e09841cb8c630afa33c204ac18b055209a2044c0390022022404a8cef0766127407580b0812b160404480b7017e00440008095093a12a41d98cf300320fcc277809880330044673801919ea13d404cc0b1004f036401340198022369c00c86830c4a0aa4041826d06161a1c32c84ef0c0202c406c8cf0812b00440588643004e0ecc04a801101320ebc67383bd071e114467a8683062e156c08f855e8133137404c838f07a5026605880390132042c2be812308a207540f24123801e31ca085c46b08ce121467f84f51a55026626e8099087205b418b807f0a02048a075c00f0c8602d205bc039016e034e0698141014630ea069c0a31851034601c843719f9031e01c801119de050465d40b7814602041d783b309ba0a442c080391876133c620804b087202662ac85430a76157c18d40898456004467483af0766137424e80b10112003c2fd40898152020c0088ce9007234240a08cbf0b020884686804b099e343a01cc039002e01240088089013203ac6748c93014e042c6184099811203c401c80990af6319c62680b7015a034404140998112026407880390b6e005c02480c7010602b46338c970aee087c21540c7811200e400b80490456042c06940998072005c0248415084e0ecc04a8c9519ee087c05680a7096e020c619819b030102260788039002e012400880010156050c6748c67011215ec0e881d7012a0c4467b4089841a08740448cbe807302a404180b100f602c406381290072005c02480990bb2054c2e28415084e0254007809c82a7031c00b80490002083410e8089198e15f42df4099813202c204ec09d18c9044e14586ea821f001458b40c7818e041a06fc00b16a1031e06380b081a3005c0858048818f01ec0638c9f0afa1ca2063c0170092042c00780e28133003c0a4407b8e2e0aa4242828b01b2119c277849d04d617fc2fe830b0cc2192c31886150bc100e600880a9010600e467880b1051601ec64982690572020203dc01100f632ec00b8049043a00e467880b1090a02a4041828b000204a40a980d9010209a42338ce709de031c089807680f7004401c8cf10152020c058828b000201ec649871704d6003c154830b18c606240b781ce80f702a40418611010100e6008857d01e2318a013ccf10afa078a00bc107002e00440788c630afa33c40138577088a00e40a980b0804f004400b80ab19d100860038b24802f009c07880a3015202ac0a1810f0162076c010801718da342461d80b5073234940038b2f056e06941db818905f6190c012849d00f5005e05481db016203c40558027002e17ec63387170552001c0c481a51651005e0788143007202a40ed80b1004e005c00081530292167c2ec80df08fe120c0ca857d140227f4628805d000e13d42798b1701a2376c1f08145041a0fd45a5818704b6026410240d18832060c39580d0832b02c401380f10152050c01c81db02a6052406f847f002e331c55a8ab118de017400384f5166234ac15b820d1bb6060c0ca415385161c5c24280d904d61bac15484670a0a17fc2fe84ef0616127433085e4821f043c013413198da15ec68d40b598da15f46914027816a009c069c0ab192d009e05a80b1004e001c58e4027807202d40088c9301e231342bb84450152028c61080b108c615f424b84d7193e076c1458399194204c42bd83db076e009c04c80d302de05cc0d980250f7a216c0da858510b904c62bd8c9b0aee15f41ed829f0dce2144003827302e22c741cb87d5076e2354181858511ad02d609880b5051d04c605581308293097c2be857b1a3903160628c508263041c05a81198bf6) (ReplayFast.packedGroup 6 0x340202ac00f00fe01bc04f8c95001e05ac1c480b1093a0aa402a409f801e01fc00c806f0af602b40908c9505b206d2049c0a5185d01be00780190afa0004052806f093a334c04f8c3280ff003c0598093192a003c00c816b07121274154857d00fe114c30e8d390c6634f2049c0a5012502ce007860f0372024c64a8019015a053c16c816b071237042bd807d073e0ac40c3825102ea097408840938126003c619800f04061274669809f99f2088467f40938afa006203fcd3b0ede34fa02accf90ede33fa028c54901e500ae18a812e80330064012c0011c6100660078c6503aa003e050800f015a0f6c0f18019036601441ae805500b601bc25684b5029206843b984ff085a14ac0598329063e14640c58277052a01f40d78025005608540ff4019801e02b40f1857d07b6006402c84cb0a9e141c2b48169087e0eb200cc0a107b6003c0f18051032e0d7402d87730c5202b42be809f0c6e05b425684b5046a052400c807f0272067c27f842d0a5602cc1858329063e062c13b829500fa06bc01280e104c616d431a80df01ca363404986c7198d039606f82c1023d024e04986e707f636345ad40b381ca09ea00cc00f015a078c2be80a1013e12b40a484b506ba016c0b685610ad202cc216818d09de380c0eb801881cb0394093405183a2003a00cc2411939003e078805105122e9c5f98cdf001e002c62a8b5d03e2006465a8c8702a2029461640518142014405286368557002c604405181420a2433d80bf01de014406fc0df17b100660528018854f0e446284027804e2e32152cc4d001a2d4214cc03307710a4e1f58c72851f36bc58f417f8bea31520b6cb3b00162dfa077c019051d033e590800717e5014615c816d02fe09a424e818d04fa033c0ba80ef01c100660d282b7016e06241b682e3068a0064028428f834a0c8c15b83d703110a26050835c84eb0a9460c41e383c6090e050867083c702843324135807a04d2047c08f18e106e625c819c81af15dc06b41978afa090a04fc0ad0972132c2a784e3013d055660381451681035e00084b703c6065a069c3e700fa0a5c18e82e8816315e40568275016205ac2568155058a0b3c06980d7070e0a641cb82e9069a183424781b881af09d406b41b58bba06d2121c0ad02950746121857b03a1062e1c282e681e7062c0c382a9031a03ca142c2890dd5036e06d80ab0935080e1d98413087e080c2ab8472832f065c000847483a30cf4286833301d619720dcc1b90b99012e0e8804a84770f0411d41398aaa04e202dc57b00b5085622a821485070df41ba415f850e2f6209cc52502be10b2092cb2b000e3012055c0310156155409c84ff0249064e15d826904da1dbc176817f050a0a0c1af853503260e4a129c00104a50a0613e837684a7094c006800f1aa62d02138c4a5094e30fa137cb2d07962cca129c001080e059412942619bca2daa0b2c21702c909666f28b6284a7383c6f281fc8487143415783771c120ccc32e82f7054e19bc075423d80122c8a0a5c4b71b5a09bc23a85670406052a11cc68308160bc202acdad096e0edc02a847482230444174416582ca05f2118c6590a4a18fa115c00f17e105860b081ca8077000401d42298002095a0d5c1530cf5041e341854b052606ac083421382a6084a112c1df1b35088e2bc81b6843f1a7c5a742138ce2199410980350ae1086e2a184648427081c0a986f303fa0804074800d16762dac19f816582ca366a108c0010fa5081e0008104840b003434a41fd801a2d6a08cc00d0231075e0eb827a83ef12ac3b741f1806602da0f3c31506d637520f2c3150245070e25484508247048c0e140918842125404883e483c711d430181e683b7107c15f41d7855205fa0e8c4bf08ba16540f341cf801a045a0e3c4a508a1071620f8219038a0f9432685c6837f000402341bd85a603da0dac14f00f906ce056823882f712340bd41a180fe06e41e483ae832f1a0c0f384e50305065618a8d8c82bb11dc0ae84788323078c5ff41838c4a0aac317417b847a140c23b416f8002354a0b6c00100dd05ae056806e82d3138c26e84ca82b3116c1e94153800237aa0a8c2c10e6d052617d83010205050e21483a281eb03d45bf41418a060be2074c43101d200fc1f940e9886203a4218803f07dd047e5b7800b1819043e08f800d021d047e08f8b4a825306840d1807c81e706fc079876e824705a413541118222355a090c32b1aae0ba41b881118446066207fcca309ea325a044c67902f5016e04482c5016a000405b82b7034a044402d8297003603fa02dc71300b609e208fc009161104660078b42822f18d42bd866682230adc0d2808a821712ec2a74107871a188a078c00104e9022e015802500f2095404540eb815a121c1a8821081c736346cc873681a7071c06940d780fa163411381870436139a069c325076503462108d82818700fc0558120816f000400140b585a60222058c1f704ed026601981ef04e1025616a808984a600040b582ff04ed01ee03d8bce81070c2c00b4081800e2c6203dc00b1699017614584850e2e137c3214049801e2fd201cc00f1619009e0078b7c80330c141c54017846211a2000c0ab01620644083801900021ca400080b1002e012400783550572184439b8c50800302042be802704ca006401c8017002200046498c9f193a)))) (q (q (ReplayFast.packedGroup 6 0x3624277868706161aec28b826c80930f6c024405580120152024c04918e502d6319839d017a17e2047c00f18c60024047409f8a1208b400686070ac5023e0138054807313d406c4009801202a409340098c2e13ac0818039001231cc0f38c508013002408181f5012101260bc8c64801b1a0c0068476807300e402480090206004407c8c648093002401c801104ae19ea01cc1ab0012040c0488c6718ca10840f083a71b06306424e836918e1009e00080f8803f0344047401d8842051200ac3bb19f100362b1852908c9002600e800918ae027c07480148013002400e80488013003400e800907b6008c01c400d803a0034074801e801b0074013801d003e003400e8cdb01a6054c5ae401f804608f200ec01f003a318a014c0db0339007e379801d800238c400e8028801b0004006801f196e015c057cb5f00162fd200fc00d196a041404f400d80020034628801f040e007402b810e801b00340578cbb003a12ba057c00d02a607f2006c105015e007400685a0815f015c08c4037878200da04fc02302fd005600a8c608127107c0a24081802a31b203dc0230b4500562db80910126005200fc05700f500562db8081003e00542db8106803f319c153809f0b6e041c0d5801f18ca02045c78001022219c204fc001013d007e62885b70102007c04a8728803f31340d58c650b6e020405a8c71183202bc11185b7020e007c6354111884e08641f284ef00ee04f4199812c820f319c083811118e613d41208b8e82230094632410786820202049c00f18c5020604880810b460f6c0118c62810302440128c7517a2008c040403d807a0cbc24c840f069d02460088c6d0222041c0498091171d016621682eb00b104466368c670222041c0f982748223236c33d41079c623192022c429043a011429c40178516121400b40e5890a0c3a052c4290c0900d601a83ff02ba05ec0a0409f9aa619c204ec0e318a101566328213189901061dd8142806f028c22e84bf05ba04aa006c00107b6099400680299bca043a011c0010052015401180410006379401b8b5d174e08942bd8cd880ab000401480230082321c6f282b716ba15ec106824b19b101060018023007a32d2014c61700470004006801d000600dc011802902c609640208bae805300040524023803a00340008de501ca01546f2857702c6069404f802903120f3417d802319f202746008d0101e3121408940e5801e33da052c003007a32f2020c22505e500760068c6503aa0036006801d01ae003c05280e5009618a418a84f50afa15ec2828321008206b2072c00f01bb012c35040a58cf6236c14983150246029460c40d780960c24062c03d016d012e01880b6803b00740068253001e00046f2804b0632167c06285771a0a2d9c1e581df07f6345c0ee83b71a26109409a81a0818b31a45a58209082a0512025c0011bca0074006800f01ba15f42bd8003006e0314072804b01ae08940d486db17720d845db40d78b02094c5da82170e6e05f408882a9031a041c098404b800237940dd81171676035c39b804b05722d1a072c3370202085c68f824b16dd03165b28d07044a2ec200ec00d04a600740008de50632167c14f80c50aee000c01e8cc0818b0c640008de5001e2d2c63483fb0aea31bc5e681b70276125c1458850803b00046f282530c8a160406e857d0af6000c01b803d174a29640628b5b198e0fec1f08405082a064c66283af003a332206ec2530241034e0ec8538801b003407280ef01a600046f286e70b3e0edc0078b9b01e231342bb8003007a320c1728c9d084a068406e81358ac2177c18b40e581de0392093cde50cf50396081800101c20edc6f280e5024300046f286708223109c29c804d07c1040e0008de50cc9003600680ef800237da069c001193637942bd82a4801b000400680d31bca1b9c0078ca101de03fe7078c8281e3058c6f282a481df033406ec0ff07c5034e0078ca11936059c2bd85790ae6313464c84d7050900360008de5001a15f42bd81a501de027c0c480dd076618d420a81a503120aa41f0826902aa0fec1458b6c801b000470780d3001e00340788c5118e2079c0668c7281e3003c635831918e2097c2bc81b702262f32006c0011bca073c0068b5b16de0f2c0f28b7081af2d6c13082e51675034e00080d71bee003c0698c97000237942be83b70476039604f8323020500a601483ae81a700040078de501a6087a070c45d0047169c16e80230545035e0008df701a600040078de501ae325c007857b000203bc0d2809f031203741d9841516ca05146834029856e069401440d7801e087a069c0011bca003c10240b396c6002c60040b185b20b3c06940a585723752007cdf9001d027e15b81a50116000a049cd530cf501fe02d835c80df08a40b6401980320d0c68b8ddb1a3d006668c8ddb1a41003e0e4800f00322eba02acb5500162f7200cc0190aee0152036cdb3164d0156007801902c601bc02a8d010af612dc0008dad09de11d423d8d0319f601b404e406f801e015400c806f01ae3402037c00f00aa340400c80010afa052a02ac055001e01bc05681b30ee601fc07182c1185501fe39b8cbc80df003c037809300aa0aec00c857d001e33fc38b8c0080df0154007806f026a334a037c00f00aa00642be82c10e6e32e4667871717d5015602a800f01e2) (q (ReplayFast.packedGroup 6 0x15dc5d9857d177200442bd800d08f22eec24e876f0e1e0aa407b8b0a808f00042be857b008d019e5cd80618006094c00f40598bba08bc03e82c900b101762bd800880b308bc094818880ab00242bb857d017a089c02a80090346034a02ac57700aa15f404286830806039c0ba815b033101561bf823301760a0c11c8146809f000c10940498af6015a023c509001e11e411684db0992155410d403382c6015a016c003054d004e0098003003e0594014c00309d5004e0008d530025005e1548080802719ec001c57d0006081c00181f1002600b41cd80488027005c001803303de004c1c181cd06160834014800303de122a014c02d17e5005e00b8013000600046ba82e1180215ec31a8b41003a2dfa009c013002f081c0014013802633fc01680130006011c00b8cd28027004c023804f00060a6401981ef0051013e0168cdc8027011c009800303de00b402784850a0a005c05c8ce0809f00b466a80178516005a023c30d008e1a8a026ccd100f62c82024c35d00460b82023c00b002600b45ae828b0d4212142348d67068e026a009c00303e21a8c009828b04d20aec15c82a906ba18dc08f80a701fa042a014c01704ce0bd42454017846e09aa009c00303e20122001c57b002e0004009802d1bd6000a00bc01307b600b400080e101b1004e0098cbd00262f9c0098029002e331c65f824900ba3322014c01317ce005c0098061198e0a2c13482b9001e118c65d81e901f1005e009802d1969004e2bd80130052005c6008cf719fe33ec24280e50516359c0418d02805301840098047009a2ebc0ca80291a050136016801319a5005e0168cd28027011c021802d009e000402680130046354c02a80590002040c6748cf117fe0c2c00b81f880b315dc02c82171b361cdc6c486bb0842106c6dc8d9505720acc297807500ee111c122809680b32ecc5d88b7f177203c402e8bba80ab00b45d382171b36074c6688421083601d41fa80871be101360278047009a01841a580f502021cdc15c805900aa2cc402e8b3280c300046a9804680b3001c02ac8db1795013e023804f0002354c46d80290209013e0008d53001e00b45d3802719a100a646d8028809b00b40674049805a19fa023c02d000619fa016c57b0afa0134016804906620274023804f00aa18b41ab83c480ab0134016833100920274023838300c200040df8279058e05c40b9807d039609542cc835c809f0124198800104f20a540b98160808f0dc41b983f1008d012614b81ed087500b62bb857d005a0124027804d036233046648cc705021baa024c04f000201340718e09009203bc154867717762ee41768bb2809f013c0268e0901de0aa40bb83590301013e0268683009101363b9804d009e02a46f5404f861200040268deb009a08440008058809b0134665857d005a32fc0d88505197901362be89310166013c03380ab181e2d04190804d08a2366c0ee849d16fe04cc604404f80ce023402a8ce719fe300424282650a66119c680849d094e082c619804f01b5015605a8bff138226f46078c0b008603b423e848109ea0714190824f088610742288675094a1a4c02a83fc81db141460740b5816a33c4695800716620c84127817907ea10545dc825b0866356a05ac485016a141467a40b5890a00e4132853308ce34b424e84a70522310407182d709a22ef2046c067016602ac5ff8b41181e05e4190824f16fe105402684510382129c106808d179502ae3518485013714143144067926200b4350404f829a013a016c7730059018e1fd81eb07c500b601680630611019633180b480c700b40568df900b1005600a8b2680b3038c0b6402d8ee615f403180ad00ca354c46d802d00b2142c0078cbb199232f4614833b17490196147806380c602b46f540638af603ec056857d11b6354c05585530a0e00b40838577001e0a742b3850d006206ec0bb84090136113428c831f022a019c03282950c161244293837b0ba60aa4031409b815a003c1bf83291bc2355c154837106da174c0718063830208645e08113022100b62be88db015a354c05585530062003c2a884fd01da039c2bb811705d20a5c03e81710136018c087802c822f0c7c08a807d0136375a076c0ad05a203b2033c0e700fa026c0334113971612ac5e4411197922f1c3b78bc4821f05a40ac402180422ffa02cc42d0aae016207dc0ad1aa603ea083c00f0b2503ee05680e301e903b6194827a80070c241ae857b0c6a15f400080ef02da085c6cd81951b1a1cdc0be824b03a618a418582a9057206340ba863704e6188c00180fb05420d4432e84ef0a1a046c076849d08d62d92051c0a31c6103e607c8ba4820b04146208619177904160ca8dd505722e1a081ccbb1b1a354c5d640e999a603a466d40db997a038c5d740d98002036c06c40e18fa6334a06dcdeb19a5036665a8cd9174e08945ae40d388c2100a05ec6830472175414e843d0a82060a04ec2310cbd02061068246809302a40244059801e016201bc081006d023e1b180088103028c070407b87b6008a038c5770011015e0778008803f007c27540558cc61b1c1f183e50c9e0c4c1fc841d0751007e0048729003e318c04080550002015c338405581d201ec000809c80930ccc038401f811e319c02a801f00aa012404880bd1b1213bc343833318a902f602a80490122) (ReplayFast.packedGroup 6 0xe52007c00901ae335c66a815316ba092c10684a119be03cc00b863b094a0aa43878185034a2c82002c0250146035c012857719f233fc67d800519fa176400780371a0203cc46d820d04962d8a007c00919f233dc00b800f164e005401e84cd031a169c680400f803e035a002c0d70056005c00e8059164e00541d18005082a2d8c146800e8057008c46d808a804b15dc0128c330056008c036402b8012035c67b8017074a007400a4029812a340467f8cf91802121423386eb095209f42518c32804f15ec090401980fe19fa001c1210006019a00bc19102c6032400c804b16c2005c0ef83fb00c604fc12581450db616b41f1830b041a0de420a86610bae13bc2e8865d1a6d0086169815680330084043801919cd007e02b801d81ee0aa415b820d00890066649805702a6016c02b8153056e03dc10682a9002e02bc0228056802f031465d4011979600dc6064009801200440b180ac8013004c00440119bf2007c00180098012019a007c031070e07ec09b805e8013015c02580090bba15f4077800d034a023c0c4805301090036025835c8013003406280a9008e0022006c5770013005c007800d19a2003c00e80290032003400b8ceb001205bc04c4009801e0e046798cef002233b4034821d001202240138cf48053006400680170022003c077809919da33bc5b081df0a71007600b80b08033005c00e400d809e005c00c8061005203140078cbb001a00440078ced043a003c172824b0186012c5b94029806a005c00880c5001e33346998ca900d634d403980c31a5d006600b800f018a00646668d3703ce004c6544019802e006400ec0c5001e32ea00cc019001e00ac5d64019801e33d200bc01d005e005c0068495093a067200bc02d005e0074014801700d600d41c08011174e33640528cd6802f00b401780090afa00bc00e8029002200640538bb917762ed400b8bbc803308742148018805f00740148011005e05bc019804f19b2335c5ae8ce103be00ec669823f023900ce016802f0052004401981e719b100ce017816f003a00a40198cd716ba06a41088cd2806700a40f3802c805f00b40178033012100be016816f00fd00b60338013005100760148d13005e0074048800902de0f6200ec02f003a336c0168d250022346c1558b6b0afa009c6918d2700ca302200ec0111a3600d400e80d5176d007605b804b007e2dac00e8cfc805f004c64e402d870201ac01a8cda805303140168091000600a40088cc3198a320c2ec802f174a10a402086530b8900be0628cc5018a05bc5ad80111986024c1088cbc805b00a40b18057018a08ac0168075018a063c1a983ec805b03140b781fc80530314660402785b215f41c08011010203ac04180e70252030200bc663062a01f2008c67d0086004400b816f0051005e0168013002e009c0178c948087010c1088153005a004c02e8b508087010c108802d0026017406f402d818a00b40248c82802f02742bd806f002e05bc004402f802215ec004802f1b1d005e00782e0802315ec04d8049012e00d404680110af602ac626801718e5025e334808d811a025c00980c51969025e0468035012e03142b981c9198232f46bd846d004e0aa410682471749025e009808d811a058c02b8c870022328c0af8108811b058c02b8074802f000c00f8dd5002e133a008c57b0c8e0484129805716a208a464a800f19260044013800c81172d8c0028b26809f035401ac0a1006901066628041163d00d601a826500ae013c062835d00e3069415b8189070a0f5a027c03506ba015c0d28189059602dc15b808d01150116134827d008a0702023c57700ad01160e98712806b011c0278035054a0314641857b008e01140618ca2808b00d418a8c9b027e2d4201ac0c51906011c1148ca302de2e6c18a812f008a32741148ca3062a2f646b38dd5193e00d40cd406f801e324a023c047001e324c0098047018a003c642800f018a000c6298045057201bc5f4402d818a00b2023c045008e027c0018242808f32540138df91735011605c804504ea30ec00180b5184230cc2bd8071012e011a038c265004a01c2022c0b50166009405c80ef01422e240228b48817302cc01380ef170d02d60628c288167003c61840b1818a003c65d8013192502b606282a680e301c461740ab818a00b462540a9854e004c39440a780522e9a04fc2b902190276001809b801e064204cc00f00522ea2043c003032102160438084802305bc15240018002004204bc001013d00d60008034811b000427e408780021382042c0010a9d020e000814e810300046e0407d8cf2194202cc05900ad01de006833680eb000407f407183ce311a037c28704d1019e00080671bca2d42033c00b17b101560658c0a80370b640d28055052e166407b82d90036061a02ac1a505b20624389805b059e039a01ec3bb0b1d00a6033802900e22e6c00180550079019e014807100cd01562be84ea805300a45cd800900aa03dc07a405580de00a45cd805517720aa416982d517662e1c0fb8bba80df003c5d64055801202b402a80b10535015602a80679736000c00f801307d90046169829a801b003c5d6800d0002083c008400d801a2eda02ac57d001100460378bae801b019c004857b00de003c00684ef176a2ebc2db80091ade2cec04c8ba500e601545dd400d8012))) (q (q (ReplayFast.packedGroup 4 0x127459781e71b4e2cd2005c00b01aa035c00283db00ee079c5de400b800a034400588db16dd00660008005000e013459081a50b4e03bc66f80d1174d003e00380d70242000c0138001000a0f6c00780190036008c0d280b7056e03dc00b82cb0d76007c2cc8079174d006e321857d1661006600080190096002c584401981ae00141ed8023002e129c00f8c2c801f04840018027000200140078271002e01ec287801580322cd2007c1210006009c000800507b6003c00c8023002a005a00cc26f01ad005606280d7000a0f6c038816f0d7601da007c1210006009c000800f19c234b40638c40801f0484001802708a20012000c0d7000a0254000801b001e00545968b33162a0f2c0e18b34802b035c0078001012a00140038c07181a2f2c1e581c3181d003e004800100360d2a000c0d70012025400280011a0e34340668d0f00c6012c5b24001804206f40928095000200140078d29181a025401c824d1a59003e00081bd00aa035c1698005001e301c1e58c0f00c6012c5a0400f81ae112c24280170dd60d940284005801215dc0028095001e33dc6808015000200a200ac009180233dc61984a904fd003e002826502a60062002c57d01ae00142bb8cd319b233740078c2d002a03a40a98b5d03be14e41008ba6802b002466a801707d2) (ReplayFast.packedGroup 2 0x1ec006400b81ae002405f800b002e004428780cd181d002e00480d70016303406681c7181d002e06b85a709420b740d281a7041a2c3c60281db0e1e079c604849d1b4e303a003c1210006009c007800700020014005801700f6143c01b80148017035c00c80050016169c25082dd034a0834596801b03b6)) (q (ReplayFast.packedGroup 1 0x35a000c06700ae058c000800901b900060908003004e0004002800717e6301c0058bcb001a005c2bb84a7180a1c3c0f986bb161e30242d98b7e801b) (ReplayFast.packedGroup 0 0x10026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26213 : (runProg 6 (evenMask 217) (s26213,get4 s26213 0) p26213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h53 h57 h67 h74 h77 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s26213 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5430,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,(R (R Z6363 u34 34) u98 98),Z1142,Z1142⟩,⟨Z1959,(R (R (R Z7249 u34 34) u74 74) u98 98),Z1959,Z1959⟩,(R u114 Z2983 114)⟩,⟨⟨(R Z349 u67 67),Z5696,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1310,Z6508,Z1310,Z1310⟩,⟨Z2142,Z7553,Z2142,Z2142⟩,Z3236⟩,⟨⟨(R Z613 u74 74),Z5836,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1451 96),Z6700,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u77 Z2331 77),(R (R Z7746 u34 34) u98 98),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3618⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6113,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1646 96),(R Z7046 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2628,Z4900⟩⟩,⟨⟨⟨Z186,Z5513,Z186,Z186⟩,⟨Z1173,Z6408,Z1173,Z1173⟩,⟨Z1990,(R (R Z7322 u34 34) u98 98),Z1990,Z1990⟩,Z3035⟩,⟨⟨Z405,Z5742,Z405,Z405⟩,⟨(R Z1356 u74 74),(R (R Z6543 u34 34) u98 98),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2197,(R (R Z7595 u34 34) u98 98),Z2197,Z2197⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u77 Z664 77),Z5866,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1499,(R (R Z6829 u34 34) u98 98),Z1499,Z1499⟩,⟨(R u112 Z2375 112),(R (R Z7762 u34 34) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3741⟩,⟨⟨Z1016,Z6148,Z1016,Z1016⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7103,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,Z2748,Z5110⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5582,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1209 32),Z6432,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2028,(R (R Z7361 u34 34) u98 98),Z2028,Z2028⟩,Z3103⟩,⟨⟨Z518,Z5779,Z518,Z518⟩,⟨Z1380,Z6577,Z1380,Z1380⟩,⟨Z2236,(R (R Z7646 u34 34) u98 98),Z2236,Z2236⟩,Z3399⟩,⟨⟨Z742,(R (R Z5992 u34 34) u98 98),Z742,Z742⟩,⟨(R u32 Z1532 32),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2432 112),Z7819,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3861⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R Z6195 u34 34) u74 74) u98 98),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1840 u34 34),Z7141,(R Z1840 u34 34),(R Z1840 u34 34)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5359⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5649,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1245 96),Z6462,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z7518,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3158⟩,⟨⟨Z551,Z5813,Z551,Z551⟩,⟨Z1408,Z6636,Z1408,Z1408⟩,⟨(R u112 Z2275 112),(R (R Z7696 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3528⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6061 u34 34) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1577 32),(R (R Z6992 u34 34) u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2478 112),Z4760⟩,⟨⟨Z1113,Z6268,Z1113,Z1113⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7221 u74 74),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2865,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5462,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1146,Z6377,Z1146,Z1146⟩,⟨(R Z1971 u98 98),(R (R (R Z7253 u34 34) u74 74) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u114 Z2990 114)⟩,⟨⟨Z354,Z5703,Z354,Z354⟩,⟨Z1316,Z6520,Z1316,Z1316⟩,⟨(R Z2158 u34 34),Z7579,(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3252⟩,⟨⟨(R u77 Z645 77),Z5852,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1458 96),(R (R Z6721 u34 34) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2338,(R (R Z7750 u34 34) u98 98),Z2338,Z2338⟩,Z3653⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6118,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z7060,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2648,Z4974⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5543,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1185,Z6413,Z1185,Z1185⟩,⟨Z1996,(R (R Z7333 u34 34) u98 98),Z1996,Z1996⟩,(R Z3048 u121 121)⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5749,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1360,(R (R Z6552 u34 34) u98 98),Z1360,Z1360⟩,⟨Z2205,Z7601,Z2205,Z2205⟩,Z3331⟩,⟨⟨(R u77 Z668 77),Z5870,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u77 Z1504 77),(R (R Z6841 u34 34) u98 98),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2386 112),(R (R Z7766 u34 34) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3761⟩,⟨⟨Z1023,Z6164,Z1023,Z1023⟩,⟨Z1796,Z7119,Z1796,Z1796⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5192⟩⟩,⟨⟨⟨Z262,Z5588,Z262,Z262⟩,⟨(R u32 Z1216 32),Z6437,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z7377,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3109⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5787,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1394,Z6588,Z1394,Z1394⟩,⟨Z2240,(R (R Z7650 u34 34) u98 98),Z2240,Z2240⟩,Z3439⟩,⟨⟨(R Z748 u13 13),Z6020,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1546 96),Z6924,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2456 48),Z3874⟩,⟨⟨Z1071,(R Z6212 u74 74),Z1071,Z1071⟩,⟨Z1851,Z7168,Z1851,Z1851⟩,Z2823,Z5371⟩⟩,⟨⟨⟨Z300,Z5666,Z300,Z300⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6476,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z7525 u34 34) u98 98),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3184⟩,⟨⟨(R Z560 u67 67),Z5819,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1412,Z6652,Z1412,Z1412⟩,⟨(R u112 Z2285 112),(R (R Z7734 u34 34) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3564⟩,⟨⟨(R u2 Z900 2),Z6070,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u96 Z1600 96),(R (R Z6996 u34 34) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2482 112),Z4779⟩,⟨⟨Z1124,Z6280,Z1124,Z1124⟩,⟨Z1901,(R Z7229 u74 74),Z1901,Z1901⟩,Z2888,Z5408⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u34 34),Z5484,(R (R u2 Z61 2) u34 34),(R (R u2 Z61 2) u34 34)⟩,⟨Z1151,Z6388,Z1151,Z1151⟩,⟨(R Z1975 u98 98),(R Z7279 u74 74),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3005⟩,⟨⟨Z366,Z5724,Z366,Z366⟩,⟨Z1330,(R (R Z6533 u34 34) u98 98),Z1330,Z1330⟩,⟨(R Z2183 u98 98),Z7585,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3261⟩,⟨⟨(R u77 Z651 77),Z5858,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1479,(R Z6756 u74 74),Z1479,Z1479⟩,⟨Z2342,(R (R Z7754 u34 34) u98 98),Z2342,Z2342⟩,Z3675⟩,⟨⟨Z995,Z6126,Z995,Z995⟩,⟨(R u96 Z1654 96),Z7086,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5053⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5561,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1190,Z6420,Z1190,Z1190⟩,⟨Z2015,(R (R Z7353 u34 34) u98 98),Z2015,Z2015⟩,Z3052⟩,⟨⟨Z471,Z5757,Z471,Z471⟩,⟨Z1370,(R (R Z6557 u34 34) u98 98),Z1370,Z1370⟩,⟨Z2219,Z7624,Z2219,Z2219⟩,Z3338⟩,⟨⟨(R Z694 u13 13),Z5942,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1510,(R (R Z6845 u34 34) u98 98),Z1510,Z1510⟩,⟨(R u48 Z2403 48),Z7776,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3827⟩,⟨⟨Z1031,(R Z6181 u74 74),Z1031,Z1031⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7130 u34 34) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u114 Z2771 114),Z5284⟩⟩,⟨⟨⟨Z276,Z5618,Z276,Z276⟩,⟨(R u96 Z1229 96),Z6444,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R (R Z7502 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5793,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1399,Z6610,Z1399,Z1399⟩,⟨(R u48 Z2248 48),(R (R Z7688 u34 34) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3462⟩,⟨⟨Z775,Z6040,Z775,Z775⟩,⟨(R u96 Z1558 96),(R (R Z6961 u34 34) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2465 48),Z3879⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z6224 u74 74),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1864,(R Z7207 u74 74),Z1864,Z1864⟩,(R (R Z2836 u115 115) u117 117),Z5380⟩⟩,⟨⟨⟨Z320,Z5678,Z320,Z320⟩,⟨Z1283,Z6492,Z1283,Z1283⟩,⟨Z2122,(R (R Z7529 u34 34) u98 98),Z2122,Z2122⟩,Z3206⟩,⟨⟨Z567,Z5826,Z567,Z567⟩,⟨(R u32 Z1426 32),Z6668,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2300,(R (R Z7738 u34 34) u98 98),Z2300,Z2300⟩,Z3591⟩,⟨⟨(R u114 Z924 114),Z6084,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u96 Z1605 96),(R (R Z7000 u34 34) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2487 112),Z4818⟩,⟨⟨Z1129,Z6350,Z1129,Z1129⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7234 u74 74),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2958,Z5414⟩⟩⟩,⟨⟨⟨⟨Z160,Z5498,Z160,Z160⟩,⟨Z1161,Z6402,Z1161,Z1161⟩,⟨Z1980,(R (R Z7310 u34 34) u98 98),Z1980,Z1980⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨Z380,Z5731,Z380,Z380⟩,⟨Z1340,(R (R Z6538 u34 34) u98 98),Z1340,Z1340⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z7591 u34 34) u98 98),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 Z658 77),Z5862,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R Z1490 u13 13),Z6798,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2359 48),(R (R Z7758 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3708⟩,⟨⟨Z1004,Z6136,Z1004,Z1004⟩,⟨(R u96 Z1658 96),Z7096,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u114 Z2670 114),Z5068⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5570,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1196,Z6428,Z1196,Z1196⟩,⟨Z2022,(R (R Z7357 u34 34) u98 98),Z2022,Z2022⟩,Z3075⟩,⟨⟨Z475,Z5767,Z475,Z475⟩,⟨Z1374,(R (R Z6564 u34 34) u98 98),Z1374,Z1374⟩,⟨Z2230,Z7635,Z2230,Z2230⟩,Z3393⟩,⟨⟨(R u77 Z706 77),(R Z5962 u74 74),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1520 32),Z6890,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2411 48),Z7804,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3831⟩,⟨⟨Z1041,(R Z6188 u74 74),Z1041,Z1041⟩,⟨Z1826,(R (R Z7134 u34 34) u98 98),Z1826,Z1826⟩,Z2795,Z5309⟩⟩,⟨⟨⟨Z288,Z5630,Z288,Z288⟩,⟨(R u96 Z1238 96),(R (R Z6453 u34 34) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z7514,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z544,Z5801,Z544,Z544⟩,⟨Z1403,Z6624,Z1403,Z1403⟩,⟨(R u48 Z2261 48),(R (R Z7692 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3510⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6052,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),Z6968,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2474 112),Z3886⟩,⟨⟨Z1101,Z6252,Z1101,Z1101⟩,⟨(R Z1870 u98 98),(R (R (R Z7217 u34 34) u74 74) u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2841,Z5388⟩⟩,⟨⟨⟨Z329,Z5684,Z329,Z329⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R Z6496 u34 34) u98 98),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2135 u97 97) u121 121),Z7539,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3222⟩,⟨⟨Z591,Z5831,Z591,Z591⟩,⟨(R u96 Z1444 96),Z6684,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2319 u13 13),(R (R Z7742 u34 34) u98 98),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3614⟩,⟨⟨Z941,Z6100,Z941,Z941⟩,⟨(R u32 Z1642 32),Z7016,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u114 (R u113 Z2553 113) 114),Z4875⟩,⟨⟨Z1137,Z6359,Z1137,Z1137⟩,⟨Z1932,(R Z7241 u74 74),Z1932,Z1932⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5433,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1143,(R (R Z6364 u34 34) u98 98),Z1143,Z1143⟩,⟨Z1960,(R (R (R Z7250 u34 34) u74 74) u98 98),Z1960,Z1960⟩,(R u114 Z2986 114)⟩,⟨⟨(R Z351 u67 67),Z5699,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1311,Z6509,Z1311,Z1311⟩,⟨Z2143,(R (R Z7568 u34 34) u98 98),Z2143,Z2143⟩,Z3248⟩,⟨⟨(R Z614 u74 74),Z5837,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1452 96),Z6704,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2332,(R (R Z7747 u34 34) u98 98),Z2332,Z2332⟩,Z3619⟩,⟨⟨Z967,Z6114,Z967,Z967⟩,⟨(R u96 Z1647 96),(R Z7047 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2645,Z4903⟩⟩,⟨⟨⟨Z187,Z5516,Z187,Z187⟩,⟨Z1175,(R (R Z6409 u34 34) u98 98),Z1175,Z1175⟩,⟨Z1991,Z7323,Z1991,Z1991⟩,Z3044⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5743,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R Z1357 u74 74),(R (R Z6544 u34 34) u98 98),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2201,(R (R Z7596 u34 34) u98 98),Z2201,Z2201⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u77 Z665 77),Z5867,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u77 Z1500 77),Z6831,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2376 112),(R (R Z7763 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3758⟩,⟨⟨Z1017,Z6152,Z1017,Z1017⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7104,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2749,Z5137⟩⟩,⟨⟨⟨Z247,Z5583,Z247,Z247⟩,⟨(R u32 Z1210 32),Z6433,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),Z7364,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3104⟩,⟨⟨Z519,Z5784,Z519,Z519⟩,⟨Z1381,Z6579,Z1381,Z1381⟩,⟨Z2237,(R (R Z7647 u34 34) u98 98),Z2237,Z2237⟩,Z3433⟩,⟨⟨(R Z745 u13 13),Z6004,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u32 Z1533 32),(R Z6908 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2433 112),Z3862⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R Z6196 u34 34) u74 74) u98 98),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1842 u34 34),Z7152,(R Z1842 u34 34),(R Z1842 u34 34)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5360⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5652,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1247 96),Z6464,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,(R (R Z7522 u34 34) u98 98),Z2083,Z2083⟩,Z3163⟩,⟨⟨Z554,Z5814,Z554,Z554⟩,⟨Z1409,Z6640,Z1409,Z1409⟩,⟨(R u112 Z2279 112),Z7699,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3531⟩,⟨⟨Z883,(R (R Z6062 u34 34) u98 98),Z883,Z883⟩,⟨(R u32 Z1578 32),(R (R Z6993 u34 34) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2479 112),Z4763⟩,⟨⟨Z1114,Z6269,Z1114,Z1114⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7222 u74 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2866,Z5404⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5473,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1147,Z6379,Z1147,Z1147⟩,⟨(R Z1972 u98 98),(R (R (R Z7254 u34 34) u74 74) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2991⟩,⟨⟨Z356,Z5704,Z356,Z356⟩,⟨Z1317,Z6524,Z1317,Z1317⟩,⟨(R Z2162 u34 34),Z7582,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3255⟩,⟨⟨(R u77 Z647 77),Z5855,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1466,(R (R Z6738 u34 34) u98 98),Z1466,Z1466⟩,⟨(R u77 Z2339 77),(R (R Z7751 u34 34) u98 98),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3656⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6119,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1651 96),Z7064,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z4984⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5551,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1186,Z6415,Z1186,Z1186⟩,⟨Z2002,Z7335,Z2002,Z2002⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z5750,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1363,(R (R Z6553 u34 34) u98 98),Z1363,Z1363⟩,⟨Z2209,Z7602,Z2209,Z2209⟩,Z3333⟩,⟨⟨(R u77 Z669 77),Z5871,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨Z1505,(R (R Z6842 u34 34) u98 98),Z1505,Z1505⟩,⟨(R u112 Z2387 112),(R (R Z7767 u34 34) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3762⟩,⟨⟨Z1024,Z6168,Z1024,Z1024⟩,⟨(R (R Z1812 u97 97) u115 115),Z7122,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5230⟩⟩,⟨⟨⟨Z263,Z5591,Z263,Z263⟩,⟨(R u32 Z1218 32),Z6439,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z7489,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3115⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5788,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1395,Z6592,Z1395,Z1395⟩,⟨Z2241,(R (R Z7651 u34 34) u98 98),Z2241,Z2241⟩,Z3452⟩,⟨⟨Z749,Z6032,Z749,Z749⟩,⟨(R u96 Z1547 96),(R (R Z6949 u34 34) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2457 48),Z3875⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6216 u74 74),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1852,(R (R (R Z7178 u34 34) u74 74) u98 98),Z1852,Z1852⟩,Z2833,Z5372⟩⟩,⟨⟨⟨Z308,Z5668,Z308,Z308⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6480,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z7526 u34 34) u98 98),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3190⟩,⟨⟨(R Z562 u67 67),Z5823,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1419 32),Z6656,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),(R (R Z7735 u34 34) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3566⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z6072,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1601 96),(R (R Z6997 u34 34) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2483 112),Z4799⟩,⟨⟨Z1125,Z6284,Z1125,Z1125⟩,⟨Z1906,(R Z7230 u74 74),Z1906,Z1906⟩,Z2890,Z5410⟩⟩⟩,⟨⟨⟨⟨Z141,Z5486,Z141,Z141⟩,⟨Z1152,Z6390,Z1152,Z1152⟩,⟨(R Z1976 u98 98),(R Z7281 u74 74),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z3006⟩,⟨⟨Z377,Z5726,Z377,Z377⟩,⟨Z1333,(R (R Z6534 u34 34) u98 98),Z1333,Z1333⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z7588 u34 34) u98 98),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3262⟩,⟨⟨(R u77 Z652 77),Z5859,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1481,(R Z6757 u74 74),Z1481,Z1481⟩,⟨(R u48 Z2349 48),(R (R Z7755 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3680⟩,⟨⟨Z996,Z6128,Z996,Z996⟩,⟨(R u96 Z1655 96),Z7087,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u114 Z2666 114),Z5056⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5562,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1192,Z6424,Z1192,Z1192⟩,⟨Z2016,(R (R Z7354 u34 34) u98 98),Z2016,Z2016⟩,Z3054⟩,⟨⟨Z472,Z5760,Z472,Z472⟩,⟨Z1371,(R (R Z6558 u34 34) u98 98),Z1371,Z1371⟩,⟨Z2223,Z7627,Z2223,Z2223⟩,Z3339⟩,⟨⟨(R Z695 u13 13),Z5954,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u77 Z1511 77),(R (R Z6846 u34 34) u98 98),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2405 48),Z7787,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3828⟩,⟨⟨Z1036,(R Z6182 u74 74),Z1036,Z1036⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7131 u34 34) u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u114 Z2773 114),Z5287⟩⟩,⟨⟨⟨Z281,Z5621,Z281,Z281⟩,⟨(R u96 Z1232 96),Z6448,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z7503,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨Z539,Z5794,Z539,Z539⟩,⟨Z1400,Z6612,Z1400,Z1400⟩,⟨(R u48 Z2253 48),(R (R Z7689 u34 34) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3464⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6046,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1559 96),Z6962,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2471 48),Z3880⟩,⟨⟨Z1095,(R Z6228 u74 74),Z1095,Z1095⟩,⟨(R Z1865 u98 98),(R Z7208 u74 74),(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R Z2838 u115 115),Z5381⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5679,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1292,(R (R Z6493 u34 34) u98 98),Z1292,Z1292⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7530 u34 34) u98 98),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3208⟩,⟨⟨Z568,Z5827,Z568,Z568⟩,⟨(R u32 Z1431 32),Z6672,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2306,(R (R Z7739 u34 34) u98 98),Z2306,Z2306⟩,Z3593⟩,⟨⟨(R u114 Z927 114),Z6088,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u96 Z1607 96),Z7001,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u114 (R u113 Z2549 113) 114),Z4821⟩,⟨⟨Z1130,Z6354,Z1130,Z1130⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R (R Z7238 u34 34) u74 74) u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2959,Z5415⟩⟩⟩,⟨⟨⟨⟨Z161,Z5503,Z161,Z161⟩,⟨Z1163,Z6404,Z1163,Z1163⟩,⟨Z1981,Z7311,Z1981,Z1981⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨Z391,Z5738,Z391,Z391⟩,⟨Z1342,(R (R Z6540 u34 34) u98 98),Z1342,Z1342⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z7592 u34 34) u98 98),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 Z659 77),Z5863,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R Z1491 u13 13),Z6799,(R Z1491 u13 13),(R Z1491 u13 13)⟩,⟨(R u48 Z2361 48),(R (R Z7759 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3712⟩,⟨⟨Z1009,Z6140,Z1009,Z1009⟩,⟨Z1765,(R (R Z7097 u34 34) u98 98),Z1765,Z1765⟩,Z2674,Z5092⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5574,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1198,Z6429,Z1198,Z1198⟩,⟨Z2024,(R (R Z7358 u34 34) u98 98),Z2024,Z2024⟩,Z3077⟩,⟨⟨Z478,Z5775,Z478,Z478⟩,⟨Z1375,(R (R Z6568 u34 34) u98 98),Z1375,Z1375⟩,⟨Z2231,(R (R Z7643 u34 34) u98 98),Z2231,Z2231⟩,Z3394⟩,⟨⟨(R Z723 u74 74),(R Z5964 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1523 32),(R (R Z6891 u34 34) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2428 112),Z7807,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3832⟩,⟨⟨Z1042,(R Z6192 u74 74),Z1042,Z1042⟩,⟨Z1828,(R (R Z7135 u34 34) u98 98),Z1828,Z1828⟩,Z2796,Z5312⟩⟩,⟨⟨⟨Z289,Z5634,Z289,Z289⟩,⟨(R u96 Z1241 96),(R (R Z6454 u34 34) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z7515,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3155 u117 117)⟩,⟨⟨Z545,Z5810,Z545,Z545⟩,⟨Z1404,Z6626,Z1404,Z1404⟩,⟨(R u112 Z2269 112),(R (R Z7693 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3514⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6054,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1574 32),(R (R Z6972 u34 34) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2475 112),Z4746⟩,⟨⟨Z1102,(R (R Z6254 u34 34) u98 98),Z1102,Z1102⟩,⟨Z1871,(R Z7218 u74 74),Z1871,Z1871⟩,Z2852,Z5389⟩⟩,⟨⟨⟨Z336,Z5692,Z336,Z336⟩,⟨(R (R Z1306 u81 81) u121 121),Z6498,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2136,Z7542,Z2136,Z2136⟩,Z3228⟩,⟨⟨Z599,Z5832,Z599,Z599⟩,⟨(R u96 Z1445 96),Z6688,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2326,(R (R Z7743 u34 34) u98 98),Z2326,Z2326⟩,Z3615⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6102 u74 74),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1643 96),(R Z7041 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u114 (R u113 Z2555 113) 114),Z4878⟩,⟨⟨Z1138,Z6360,Z1138,Z1138⟩,⟨Z1934,(R Z7242 u74 74),Z1934,Z1934⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5423⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5444,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1144,Z6368,Z1144,Z1144⟩,⟨Z1966,(R (R (R Z7251 u34 34) u74 74) u98 98),Z1966,Z1966⟩,(R u114 Z2987 114)⟩,⟨⟨(R Z352 u67 67),Z5700,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1314,Z6512,Z1314,Z1314⟩,⟨Z2146,Z7569,Z2146,Z2146⟩,Z3249⟩,⟨⟨Z616,Z5848,Z616,Z616⟩,⟨(R u96 Z1456 96),Z6708,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2333,(R (R Z7748 u34 34) u98 98),Z2333,Z2333⟩,Z3620⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6116,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1648 96),(R Z7049 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2646,Z4932⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5526,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1178,(R (R Z6410 u34 34) u98 98),Z1178,Z1178⟩,⟨Z1992,Z7327,Z1992,Z1992⟩,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨(R u65 Z446 65),Z5744,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1358 u74 74),(R (R Z6548 u34 34) u98 98),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2203,Z7599,Z2203,Z2203⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u77 Z666 77),Z5868,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨Z1501,(R (R Z6839 u34 34) u98 98),Z1501,Z1501⟩,⟨(R u112 Z2377 112),(R (R Z7764 u34 34) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3759⟩,⟨⟨Z1018,Z6156,Z1018,Z1018⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z7108 u34 34) u98 98),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2750,Z5164⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5585,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u32 Z1212 32),Z6435,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),Z7366,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3105⟩,⟨⟨Z522,Z5785,Z522,Z522⟩,⟨Z1388,Z6580,Z1388,Z1388⟩,⟨Z2238,(R (R Z7648 u34 34) u98 98),Z2238,Z2238⟩,Z3434⟩,⟨⟨(R Z746 u13 13),Z6008,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u32 Z1534 32),(R Z6910 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2434 112),Z3863⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6200 u74 74),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1843,Z7159,Z1843,Z1843⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5362⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5658,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1254,Z6468,Z1254,Z1254⟩,⟨Z2084,(R (R Z7523 u34 34) u98 98),Z2084,Z2084⟩,Z3180⟩,⟨⟨Z557,Z5815,Z557,Z557⟩,⟨Z1410,Z6644,Z1410,Z1410⟩,⟨(R u112 Z2280 112),Z7720,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3540⟩,⟨⟨(R u2 Z895 2),(R (R Z6064 u34 34) u98 98),(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u32 Z1579 32),(R (R Z6994 u34 34) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2480 112),Z4769⟩,⟨⟨Z1116,Z6272,Z1116,Z1116⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7223 u74 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2869,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5477,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1148,Z6380,Z1148,Z1148⟩,⟨(R Z1973 u98 98),(R (R (R Z7255 u34 34) u74 74) u98 98),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R Z2995 u121 121)⟩,⟨⟨Z357,Z5706,Z357,Z357⟩,⟨Z1327,Z6528,Z1327,Z1327⟩,⟨Z2165,Z7583,Z2165,Z2165⟩,Z3258⟩,⟨⟨(R u77 Z648 77),Z5856,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1471,(R Z6753 u74 74),Z1471,Z1471⟩,⟨(R u77 Z2340 77),(R (R Z7752 u34 34) u98 98),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3658⟩,⟨⟨Z989,Z6120,Z989,Z989⟩,⟨(R u96 Z1652 96),Z7084,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5001⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5555,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1187,Z6416,Z1187,Z1187⟩,⟨Z2006,(R (R Z7343 u34 34) u98 98),Z2006,Z2006⟩,(R Z3050 u115 115)⟩,⟨⟨(R u65 Z452 65),Z5751,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R (R Z6555 u34 34) u98 98),Z1364,Z1364⟩,⟨Z2217,Z7612,Z2217,Z2217⟩,Z3335⟩,⟨⟨(R u77 Z670 77),Z5872,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u77 Z1508 77),(R (R Z6843 u34 34) u98 98),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2390 112),(R (R Z7768 u34 34) u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3763⟩,⟨⟨Z1025,(R Z6172 u74 74),Z1025,Z1025⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7128 u34 34) u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5240⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5593,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨(R u32 Z1219 32),Z6440,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R (R Z7491 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3121⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z5789,(R (R Z535 u9 9) u139 139),(R (R Z535 u9 9) u139 139)⟩,⟨Z1396,Z6596,Z1396,Z1396⟩,⟨Z2242,Z7656,Z2242,Z2242⟩,Z3454⟩,⟨⟨(R u77 Z761 77),(R Z6034 u74 74),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1549 96),Z6950,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2460 48),Z3877⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z6217 u74 74),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1853,(R (R (R Z7205 u34 34) u74 74) u98 98),Z1853,Z1853⟩,(R (R Z2834 u115 115) u117 117),Z5374⟩⟩,⟨⟨⟨Z309,Z5669,Z309,Z309⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6484,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2110,(R (R Z7527 u34 34) u98 98),Z2110,Z2110⟩,Z3192⟩,⟨⟨(R Z564 u67 67),Z5824,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1420 32),Z6660,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),(R (R Z7736 u34 34) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3578⟩,⟨⟨Z920,Z6074,Z920,Z920⟩,⟨(R u96 Z1603 96),(R (R Z6998 u34 34) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2484 112),Z4805⟩,⟨⟨Z1126,Z6288,Z1126,Z1126⟩,⟨Z1912,(R Z7231 u74 74),Z1912,Z1912⟩,Z2892,Z5411⟩⟩⟩,⟨⟨⟨⟨Z158,Z5487,Z158,Z158⟩,⟨Z1159,Z6392,Z1159,Z1159⟩,⟨Z1977,(R Z7282 u74 74),Z1977,Z1977⟩,Z3009⟩,⟨⟨Z378,Z5727,Z378,Z378⟩,⟨Z1335,(R (R Z6535 u34 34) u98 98),Z1335,Z1335⟩,⟨(R Z2185 u74 74),(R (R Z7589 u34 34) u98 98),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3264⟩,⟨⟨(R u77 Z654 77),Z5860,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1484,(R (R Z6769 u34 34) u98 98),Z1484,Z1484⟩,⟨(R u48 Z2350 48),(R (R Z7756 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3686⟩,⟨⟨Z997,(R (R Z6130 u34 34) u98 98),Z997,Z997⟩,⟨(R u96 Z1656 96),Z7088,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u114 Z2668 114),Z5058⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5563,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,Z6425,Z1193,Z1193⟩,⟨Z2019,(R (R Z7355 u34 34) u98 98),Z2019,Z2019⟩,Z3060⟩,⟨⟨(R u2 Z473 2),Z5764,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1372,(R (R Z6559 u34 34) u98 98),Z1372,Z1372⟩,⟨Z2226,(R (R Z7633 u34 34) u98 98),Z2226,Z2226⟩,Z3341⟩,⟨⟨Z697,Z5956,Z697,Z697⟩,⟨(R u77 Z1512 77),(R (R Z6847 u34 34) u98 98),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2407 48),Z7792,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3829⟩,⟨⟨Z1037,(R Z6184 u74 74),Z1037,Z1037⟩,⟨Z1818,(R (R Z7132 u34 34) u98 98),Z1818,Z1818⟩,(R Z2784 u117 117),Z5293⟩⟩,⟨⟨⟨Z282,Z5624,Z282,Z282⟩,⟨(R u96 Z1235 96),Z6450,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),(R (R Z7512 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z541,Z5798,Z541,Z541⟩,⟨Z1401,Z6616,Z1401,Z1401⟩,⟨(R u48 Z2254 48),(R (R Z7690 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3465⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6048,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1560 96),Z6963,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2472 112),Z3881⟩,⟨⟨Z1096,Z6240,Z1096,Z1096⟩,⟨(R Z1866 u98 98),(R Z7209 u74 74),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R (R Z2839 u115 115) u117 117),Z5383⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5681,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z6494 u34 34) u98 98),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7531,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3210⟩,⟨⟨Z588,Z5828,Z588,Z588⟩,⟨(R u32 Z1432 32),Z6676,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,(R (R Z7740 u34 34) u98 98),Z2312,Z2312⟩,Z3595⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6092,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1629 32),Z7003,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u114 (R u113 Z2550 113) 114),Z4848⟩,⟨⟨Z1131,Z6356,Z1131,Z1131⟩,⟨Z1924,(R Z7239 u74 74),Z1924,Z1924⟩,Z2962,Z5416⟩⟩⟩,⟨⟨⟨⟨Z184,Z5505,Z184,Z184⟩,⟨Z1164,Z6405,Z1164,Z1164⟩,⟨Z1988,Z7313,Z1988,Z1988⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z403,Z5740,Z403,Z403⟩,⟨(R Z1354 u74 74),(R (R Z6541 u34 34) u98 98),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2189,(R (R Z7593 u34 34) u98 98),Z2189,Z2189⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 Z660 77),Z5864,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1497,(R (R Z6808 u34 34) u98 98),Z1497,Z1497⟩,⟨(R u48 Z2362 48),(R (R Z7760 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3733⟩,⟨⟨Z1014,Z6142,Z1014,Z1014⟩,⟨Z1770,Z7098,Z1770,Z1770⟩,(R Z2679 u115 115),Z5106⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z5576,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1199,Z6430,Z1199,Z1199⟩,⟨Z2025,(R (R Z7359 u34 34) u98 98),Z2025,Z2025⟩,Z3078⟩,⟨⟨(R u2 Z479 2),Z5776,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1376,Z6572,Z1376,Z1376⟩,⟨Z2232,(R (R Z7644 u34 34) u98 98),Z2232,Z2232⟩,Z3395⟩,⟨⟨Z724,Z5986,Z724,Z724⟩,⟨(R u32 Z1530 32),Z6895,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2429 112),Z7812,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3859⟩,⟨⟨Z1044,(R (R (R Z6193 u34 34) u74 74) u98 98),Z1044,Z1044⟩,⟨Z1838,(R (R Z7136 u34 34) u98 98),Z1838,Z1838⟩,Z2797,Z5345⟩⟩,⟨⟨⟨Z293,Z5635,Z293,Z293⟩,⟨(R u96 Z1242 96),(R (R Z6456 u34 34) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z7516,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z548,Z5811,Z548,Z548⟩,⟨Z1406,Z6628,Z1406,Z1406⟩,⟨(R u112 Z2273 112),(R (R Z7694 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3515⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6056,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1575 32),(R (R Z6982 u34 34) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2476 112),Z4751⟩,⟨⟨Z1104,Z6260,Z1104,Z1104⟩,⟨Z1873,(R Z7219 u74 74),Z1873,Z1873⟩,Z2853,Z5391⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5694,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1307,Z6500,Z1307,Z1307⟩,⟨Z2139,Z7547,Z2139,Z2139⟩,Z3229⟩,⟨⟨Z600,Z5833,Z600,Z600⟩,⟨(R u96 Z1446 96),Z6689,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2327,(R (R Z7744 u34 34) u98 98),Z2327,Z2327⟩,Z3616⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6104 u74 74),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1644 96),(R Z7042 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u114 (R u113 Z2557 113) 114),Z4884⟩,⟨⟨Z1140,(R (R Z6361 u34 34) u98 98),Z1140,Z1140⟩,⟨(R Z1950 u34 34),(R Z7243 u74 74),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5453,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1145,Z6372,Z1145,Z1145⟩,⟨Z1970,(R (R (R Z7252 u34 34) u74 74) u98 98),Z1970,Z1970⟩,(R u114 Z2989 114)⟩,⟨⟨Z353,Z5702,Z353,Z353⟩,⟨Z1315,Z6516,Z1315,Z1315⟩,⟨Z2155,(R (R Z7578 u34 34) u98 98),Z2155,Z2155⟩,Z3251⟩,⟨⟨(R Z617 u74 74),Z5849,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1457 96),Z6712,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u77 Z2334 77),(R (R Z7749 u34 34) u98 98),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3652⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6117,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1649 96),(R (R Z7058 u34 34) u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2647,Z4956⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5529,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1181,(R (R Z6412 u34 34) u98 98),Z1181,Z1181⟩,⟨Z1993,Z7328,Z1993,Z1993⟩,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨(R u65 Z447 65),Z5748,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1359 u74 74),(R (R Z6551 u34 34) u98 98),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2204,Z7600,Z2204,Z2204⟩,Z3329⟩,⟨⟨(R u77 Z667 77),Z5869,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u77 Z1502 77),(R (R Z6840 u34 34) u98 98),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2385 112),(R (R Z7765 u34 34) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3760⟩,⟨⟨Z1019,Z6160,Z1019,Z1019⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z7118 u34 34) u98 98),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z2754,Z5189⟩⟩,⟨⟨⟨Z261,Z5586,Z261,Z261⟩,⟨(R u32 Z1215 32),Z6436,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),Z7376,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3108⟩,⟨⟨Z531,Z5786,Z531,Z531⟩,⟨Z1390,Z6584,Z1390,Z1390⟩,⟨Z2239,(R (R Z7649 u34 34) u98 98),Z2239,Z2239⟩,Z3437⟩,⟨⟨(R Z747 u13 13),Z6012,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u32 Z1535 32),(R (R Z6922 u34 34) u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2435 112),Z3873⟩,⟨⟨Z1070,(R Z6204 u74 74),Z1070,Z1070⟩,⟨(R Z1844 u34 34),Z7167,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5368⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5661,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1255,Z6472,Z1255,Z1255⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7524 u34 34) u98 98),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3181⟩,⟨⟨(R Z559 u67 67),Z5816,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1411,Z6648,Z1411,Z1411⟩,⟨(R u112 Z2281 112),(R (R Z7733 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3563⟩,⟨⟨(R u2 Z897 2),Z6066,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u96 Z1599 96),(R (R Z6995 u34 34) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2481 112),Z4775⟩,⟨⟨Z1121,Z6276,Z1121,Z1121⟩,⟨Z1899,(R (R (R Z7228 u34 34) u74 74) u98 98),Z1899,Z1899⟩,Z2876,Z5407⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5480,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1149,Z6384,Z1149,Z1149⟩,⟨Z1974,(R (R (R Z7256 u34 34) u74 74) u98 98),Z1974,Z1974⟩,Z2999⟩,⟨⟨Z359,Z5707,Z359,Z359⟩,⟨Z1329,Z6532,Z1329,Z1329⟩,⟨Z2168,Z7584,Z2168,Z2168⟩,Z3260⟩,⟨⟨(R u77 Z650 77),Z5857,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1477,(R (R (R Z6754 u34 34) u74 74) u98 98),Z1477,Z1477⟩,⟨(R u77 Z2341 77),(R (R Z7753 u34 34) u98 98),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3660⟩,⟨⟨Z993,Z6124,Z993,Z993⟩,⟨(R u96 Z1653 96),(R (R Z7085 u34 34) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5028⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5560,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1189,Z6418,Z1189,Z1189⟩,⟨Z2009,Z7345,Z2009,Z2009⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨(R u2 Z470 2),Z5752,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1369,(R (R Z6556 u34 34) u98 98),Z1369,Z1369⟩,⟨Z2218,Z7614,Z2218,Z2218⟩,Z3337⟩,⟨⟨Z671,Z5934,Z671,Z671⟩,⟨(R u77 Z1509 77),(R (R Z6844 u34 34) u98 98),(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u48 Z2402 48),Z7772,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3764⟩,⟨⟨Z1027,(R Z6180 u74 74),Z1027,Z1027⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7129 u34 34) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5277⟩⟩,⟨⟨⟨Z267,Z5597,Z267,Z267⟩,⟨(R u32 Z1221 32),Z6442,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z7496,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5792,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1397,Z6600,Z1397,Z1397⟩,⟨(R u48 Z2247 48),Z7664,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3460⟩,⟨⟨(R u77 Z764 77),(R Z6036 u74 74),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1556 96),Z6952,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2462 48),Z3878⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z6220 u74 74),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1854,(R Z7206 u74 74),Z1854,Z1854⟩,(R (R Z2835 u115 115) u117 117),Z5376⟩⟩,⟨⟨⟨Z310,Z5671,Z310,Z310⟩,⟨Z1281,Z6488,Z1281,Z1281⟩,⟨Z2113,(R (R Z7528 u34 34) u98 98),Z2113,Z2113⟩,Z3193⟩,⟨⟨Z565,Z5825,Z565,Z565⟩,⟨(R u32 Z1424 32),Z6664,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2295,(R (R Z7737 u34 34) u98 98),Z2295,Z2295⟩,Z3589⟩,⟨⟨(R u114 Z922 114),Z6080,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u96 Z1604 96),(R (R Z6999 u34 34) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2485 112),Z4817⟩,⟨⟨Z1127,Z6292,Z1127,Z1127⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7232 u74 74),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2946,Z5413⟩⟩⟩,⟨⟨⟨⟨Z159,Z5497,Z159,Z159⟩,⟨Z1160,Z6396,Z1160,Z1160⟩,⟨Z1978,Z7309,Z1978,Z1978⟩,Z3018⟩,⟨⟨Z379,Z5730,Z379,Z379⟩,⟨Z1338,(R (R Z6536 u34 34) u98 98),Z1338,Z1338⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z7590 u34 34) u98 98),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u77 Z656 77),Z5861,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R Z1489 u13 13),(R (R Z6796 u34 34) u98 98),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2351 48),(R (R Z7757 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3707⟩,⟨⟨Z999,(R (R Z6132 u34 34) u98 98),Z999,Z999⟩,⟨(R u96 Z1657 96),Z7090,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u114 Z2669 114),Z5065⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5564,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1195,Z6427,Z1195,Z1195⟩,⟨Z2020,(R (R Z7356 u34 34) u98 98),Z2020,Z2020⟩,Z3061⟩,⟨⟨(R u2 Z474 2),Z5765,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨Z1373,(R (R Z6560 u34 34) u98 98),Z1373,Z1373⟩,⟨Z2229,Z7634,Z2229,Z2229⟩,Z3392⟩,⟨⟨(R u77 Z705 77),Z5958,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1514,Z6863,Z1514,Z1514⟩,⟨(R u48 Z2408 48),Z7793,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3830⟩,⟨⟨Z1040,(R Z6186 u74 74),Z1040,Z1040⟩,⟨Z1824,(R (R Z7133 u34 34) u98 98),Z1824,Z1824⟩,Z2787,Z5302⟩⟩,⟨⟨⟨Z287,Z5628,Z287,Z287⟩,⟨(R u96 Z1236 96),Z6452,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z7513,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z542,Z5799,Z542,Z542⟩,⟨Z1402,Z6618,Z1402,Z1402⟩,⟨(R u48 Z2259 48),(R (R Z7691 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3467⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6050,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1561 96),Z6967,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2473 112),Z3882⟩,⟨⟨Z1099,Z6244,Z1099,Z1099⟩,⟨Z1869,(R Z7215 u74 74),Z1869,Z1869⟩,Z2840,Z5386⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5683,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z6495 u34 34) u98 98),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R (R Z2134 u97 97) u121 121),Z7532,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3211⟩,⟨⟨Z590,Z5830,Z590,Z590⟩,⟨(R u96 Z1440 96),Z6680,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2318 u13 13),(R (R Z7741 u34 34) u98 98),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3596⟩,⟨⟨Z936,Z6098,Z936,Z936⟩,⟨(R u32 Z1634 32),Z7005,(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u114 (R u113 Z2552 113) 114),Z4868⟩,⟨⟨Z1133,Z6357,Z1133,Z1133⟩,⟨Z1927,(R Z7240 u74 74),Z1927,Z1927⟩,Z2965,Z5417⟩⟩⟩,⟨⟨⟨⟨Z185,Z5508,Z185,Z185⟩,⟨Z1167,Z6406,Z1167,Z1167⟩,⟨Z1989,Z7315,Z1989,Z1989⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z404,Z5741,Z404,Z404⟩,⟨Z1355,(R (R Z6542 u34 34) u98 98),Z1355,Z1355⟩,⟨Z2192,(R (R Z7594 u34 34) u98 98),Z2192,Z2192⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u77 Z663 77),Z5865,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u77 Z1498 77),(R (R Z6819 u34 34) u98 98),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2364 48),(R (R Z7761 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3735⟩,⟨⟨Z1015,Z6144,Z1015,Z1015⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z7101,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,Z2734,Z5107⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5580,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1206 32),Z6431,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2027,(R (R Z7360 u34 34) u98 98),Z2027,Z2027⟩,Z3101⟩,⟨⟨Z512,Z5778,Z512,Z512⟩,⟨Z1378,Z6576,Z1378,Z1378⟩,⟨Z2235,(R (R Z7645 u34 34) u98 98),Z2235,Z2235⟩,Z3397⟩,⟨⟨Z741,(R (R Z5990 u34 34) u98 98),Z741,Z741⟩,⟨(R u32 Z1531 32),Z6898,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2430 112),Z7816,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3860⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z6194 u34 34) u74 74) u98 98),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R Z1839 u34 34),Z7139,(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z2807,Z5353⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5648,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1244 96),Z6460,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z7517,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z550,Z5812,Z550,Z550⟩,⟨Z1407,Z6632,Z1407,Z1407⟩,⟨(R u112 Z2274 112),(R (R Z7695 u34 34) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3527⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6058,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1576 32),Z6983,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2477 112),Z4754⟩,⟨⟨Z1105,Z6264,Z1105,Z1105⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7220 u74 74),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z2864,Z5393⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5695,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1309,Z6502,Z1309,Z1309⟩,⟨Z2140,Z7548,Z2140,Z2140⟩,Z3235⟩,⟨⟨(R Z612 u74 74),Z5834,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1450 96),Z6696,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u77 Z2328 77),(R (R Z7745 u34 34) u98 98),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3617⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6108,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1645 96),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u114 (R Z2574 u98 98) 114),Z4893⟩,⟨⟨Z1141,(R (R Z6362 u34 34) u98 98),Z1141,Z1141⟩,⟨Z1954,(R (R (R Z7248 u34 34) u74 74) u98 98),Z1954,Z1954⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5429⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26213 ok26213)
