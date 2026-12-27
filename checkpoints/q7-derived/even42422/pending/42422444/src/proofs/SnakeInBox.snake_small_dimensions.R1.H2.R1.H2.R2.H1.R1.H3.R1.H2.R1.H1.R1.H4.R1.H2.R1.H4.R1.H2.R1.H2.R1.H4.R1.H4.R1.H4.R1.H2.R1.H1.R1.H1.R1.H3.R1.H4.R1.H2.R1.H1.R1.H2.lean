import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s18440 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 9298276037806919712880) (lf 319503) (lf 319503)) (node (lf 17114325175) (lf 1071965570347876388) (lf 17114325175) (lf 17114325175)) (lf 136904835899561) (lf 3342675)) (node (node (lf 1270064574955225115) (lf 1125991177113255974) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 6241755205) (lf 137454926381166) (lf 6241755205) (lf 6241755205)) (lf 16846315731) (lf 6862891436130552741904)) (node (node (lf 12617908397) (lf 10334978060) (lf 12617908397) (lf 12617908397)) (lf 1761367) (lf 13946306041455445884986) (lf 9371783744745506291740)) (node (node (lf 9076653869361651925158) (lf 134148203511828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832853205) (lf 3326221) (lf 8855355984270085161004))) (node (node (node (lf 42334217707533) (lf 141301337702412) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548449) (lf 801731997700866086) (lf 1548449) (lf 1548449)) (lf 8255266891) (lf 3342691)) (node (node (lf 85837127663781805736230924) (lf 17248698450) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 122609439695047) (lf 1044946171204288580) (lf 122609439695047) (lf 122609439695047)) (lf 136905641205973) (lf 5829873772398985314328)) (node (node (lf 1071961176664227982) (lf 137447141310476) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8120901705) (lf 68727732084797) (lf 8043564129339985739806)) (node (node (lf 16711622825) (lf 137447141310484) (lf 16711622825) (lf 16711622825)) (lf 6375989279) (lf 3391773) (lf 8043618184630142189620))) (node (node (node (lf 113261375897743) (lf 270356) (lf 113261375897743) (lf 113261375897743)) (node (lf 5839118407) (lf 134152364916786) (lf 5839118407) (lf 5839118407)) (lf 1957999) (lf 3342709)) (node (node (lf 270353) (lf 141302814277700) (lf 270353) (lf 270353)) (lf 7583965201) (lf 69826975031351) (lf 7600770212876601507868)) (node (node (lf 168229171806259) (lf 108861181181966) (lf 168229171806259) (lf 168229171806259)) (lf 67626341195803) (lf 115457138711704186634747966) (lf 7600977379558972555294)) (node (node (lf 1126003273486450842) (lf 127553684439066) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 729121) (lf 3277107) (lf 9371873833230728282170))) (node (node (node (lf 14429905055) (lf 1157552657918656538) (lf 14429905055) (lf 14429905055)) (node (lf 12175328519692063703115) (lf 135253218738246) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1144046262788374734) (lf 3391869)) (node (node (lf 12215189671) (lf 1157559258209747018) (lf 12215189671) (lf 12215189671)) (lf 133605361377491) (lf 66528440393833) (lf 6862972507520915324956)) (node (node (lf 1098981675520925874) (lf 7453376396575170412558) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 120410684874907) (lf 1056881) (lf 7527055302971760164908)) (node (node (lf 16980091061) (lf 13288128548) (lf 16980091061) (lf 16980091061)) (lf 1925349) (lf 3260741) (lf 9298086866831360507980)))) (node (node (node (node (lf 1384593) (lf 17247535137) (lf 1384593) (lf 1384593)) (node (lf 516153) (lf 1107996566926999588) (lf 516153) (lf 516153)) (lf 136904835670185) (lf 3375457)) (node (node (lf 120409073901723) (lf 557089) (lf 120409073901723) (lf 120409073901723)) (node (lf 13960323274) (lf 909824986230325298) (lf 13960323274) (lf 13960323274)) (lf 68727597867093) (lf 6862900443329807499280)) (node (node (lf 61026049777679) (lf 11945787404) (lf 61026049777679) (lf 61026049777679)) (lf 14564384967) (lf 139105067032763) (lf 8043744272225569259548)) (node (node (lf 3825639449) (lf 557076) (lf 3825639449) (lf 3825639449)) (lf 14832804045) (lf 3522833) (lf 9298086849239174463532))) (node (node (node (lf 1171471) (lf 725164211931660302) (lf 1171471) (lf 1171471)) (node (lf 2105529) (lf 1107976775717650470) (lf 2105529) (lf 2105529)) (lf 137454927306954) (lf 3178861)) (node (node (lf 34636696870927) (lf 15973228654) (lf 34636696870927) (lf 34636696870927)) (node (lf 131405532717199) (lf 1126030756914511940) (lf 131405532717199) (lf 131405532717199)) (lf 139104664461493) (lf 8043492068447412797464)) (node (node (lf 7583703081) (lf 78069889138702) (lf 7583703081) (lf 7583703081)) (lf 14564384969) (lf 8389566525) (lf 8043600158137004769310)) (node (node (lf 67624193450011) (lf 1126010965704917012) (lf 67624193450011) (lf 67624193450011)) (lf 17114587355) (lf 3178789) (lf 9298239976024551850036))) (node (node (node (lf 10035389090458612408332) (lf 111061479538708) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 13826064583) (lf 13556596804) (lf 13826064583) (lf 13826064583)) (lf 62129856700463) (lf 3277175)) (node (node (lf 1319057) (lf 141304022384708) (lf 1319057) (lf 1319057)) (lf 14027448465) (lf 1684415537855774774) (lf 8855148809891132719132)) (node (node (lf 1089973376620331187) (lf 130851414065166) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 67626072629275) (lf 140204578889967) (lf 8043744273325080887326)) (node (node (lf 4094124061) (lf 137449289236506) (lf 4094124061) (lf 4094124061)) (lf 2105567) (lf 3506487) (lf 8855401027962940342330))) (node (node (node (lf 117659959279768) (lf 10805084196) (lf 117659959279768) (lf 117659959279768)) (node (lf 120410416455883) (lf 130855440597066) (lf 120410416455883) (lf 120410416455883)) (lf 7584211049) (lf 3539325)) (node (node (lf 31338833174565) (lf 1157559258746617938) (lf 31338833174565) (lf 31338833174565)) (lf 133055538446547) (lf 113643749955258445145505848) (lf 6862999529118679597084)) (node (node (lf 1499191) (lf 9002920913168100835342) (lf 1499191) (lf 1499191)) (lf 8191345281055680184474) (lf 2105585) (lf 8855256905078282829868)) (node (node (lf 4228341791) (lf 15972810788) (lf 4228341791) (lf 4228341791)) (lf 16443580645) (lf 3293511) (lf 9298239989218691383372)))) (node (node (node (node (lf 1646761) (lf 270348) (lf 1646761) (lf 1646761)) (node (lf 96718788214909369626001440) (lf 11140628518) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1117020815994978472) (lf 3490145)) (node (node (lf 119859250954395) (lf 13288874054) (lf 119859250954395) (lf 119859250954395)) (node (lf 1695823) (lf 8560199075189475590194) (lf 1695823) (lf 1695823)) (lf 1675407239156768820) (lf 6420241635954756255760)) (node (node (lf 131403519221927) (lf 14093533196) (lf 131403519221927) (lf 131403519221927)) (lf 16577650899) (lf 9372081034555501134042) (lf 9298140883638609985564)) (node (node (lf 8120639513) (lf 15570108436) (lf 8120639513) (lf 8120639513)) (lf 16980353181) (lf 3293461) (lf 9372026947921477763116))) (node (node (node (lf 43433863667727) (lf 17248141326) (lf 43433863667727) (lf 43433863667727)) (node (lf 46734412161093) (lf 9224443984833743274022) (lf 46734412161093) (lf 46734412161093)) (lf 8389533773) (lf 3285391)) (node (node (lf 10551960982613844549646) (lf 17248993398) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8781650092566125297862) (lf 8781695125257353756746) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298276040563618513076) (lf 6198817663272125448220)) (node (node (lf 16174686383) (lf 84671925010446) (lf 16174686383) (lf 16174686383)) (lf 14564270233) (lf 1153060609204125884) (lf 7822257243650597011486)) (node (node (lf 138001394393267) (lf 84666959036442) (lf 138001394393267) (lf 138001394393267)) (lf 14967038111) (lf 3309861) (lf 8855419040162426601526))) (node (node (node (lf 29139004497941) (lf 88521021095962) (lf 29139004497941) (lf 29139004497941)) (node (lf 57729259987013) (lf 16375513156) (lf 57729259987013) (lf 57729259987013)) (lf 140203907735787) (lf 3424633)) (node (node (lf 160532187676709) (lf 1157560357452955718) (lf 160532187676709) (lf 160532187676709)) (lf 16174948497) (lf 136905775308983) (lf 8043537106642709839900)) (node (node (lf 1482805) (lf 801718803561332750) (lf 1482805) (lf 1482805)) (lf 121510733439131) (lf 9445881521099734106302) (lf 9371927861033094037534)) (node (node (lf 4094009373) (lf 1071941381092048922) (lf 4094009373) (lf 4094009373)) (lf 2105565) (lf 3408193) (lf 9371927876426256826426))) (node (node (node (lf 1515673) (lf 130852689133604) (lf 1515673) (lf 1515673)) (node (lf 128657491853515) (lf 127557442535506) (lf 128657491853515) (lf 128657491853515)) (lf 1153054011328954544) (lf 3441023)) (node (node (lf 11879653543) (lf 1157562558757945448) (lf 11879653543) (lf 11879653543)) (lf 46734814781461) (lf 9445854497302812229816) (lf 7527109337371195686940)) (node (node (lf 11437512784544570728486) (lf 9224470993237368012814) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 9224371956382669815962) (lf 3318163) (lf 7896044227642150830124)) (node (node (lf 4228243487) (lf 891810587452260388) (lf 4228243487) (lf 4228243487)) (lf 66528037642281) (lf 3244363) (lf 8855419053356566134862)))) (node (node (node (node (lf 13490266265) (lf 17247535116) (lf 13490266265) (lf 13490266265)) (node (lf 1564833) (lf 127554489745446) (lf 1564833) (lf 1564833)) (lf 1007723) (lf 3195235)) (node (node (lf 33537051025429) (lf 13557047370) (lf 33537051025429) (lf 33537051025429)) (node (lf 114912858300559) (lf 9224317890641246437426) (lf 114912858300559) (lf 114912858300559)) (lf 139104664576181) (lf 8043618164838932889616)) (node (node (lf 855780697969049742) (lf 16509747212) (lf 855780697969049742) (lf 855780697969049742)) (lf 5973401673) (lf 9298289549712696230074) (lf 8043537107742221467678)) (node (node (lf 12416622761) (lf 16778215444) (lf 12416622761) (lf 12416622761)) (lf 6376087583) (lf 3522841) (lf 9297996778346138517550))) (node (node (node (lf 95668115996815) (lf 1098966829294845966) (lf 95668115996815) (lf 95668115996815)) (node (lf 178126521466949) (lf 111062620389426) (lf 178126521466949) (lf 178126521466949)) (lf 1639378441600843852) (lf 3539313)) (node (node (lf 1318945) (lf 1157559256599134258) (lf 1318945) (lf 1318945)) (node (lf 5436465169) (lf 9224471026222716846154) (lf 5436465169) (lf 5436465169)) (lf 9298276040562678857908) (lf 6715326497336932417564)) (node (node (lf 1466419) (lf 945833992576598030) (lf 1466419) (lf 1466419)) (lf 67626206978075) (lf 69827243663455) (lf 9150422816960100646942)) (node (node (lf 855787295844221082) (lf 10335322138) (lf 855787295844221082) (lf 855787295844221082)) (lf 778329) (lf 3522857) (lf 9371846811632964010042))) (node (node (node (lf 1243039678521868309) (lf 141297579491354) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 15638012103) (lf 115462009143366) (lf 15638012103) (lf 15638012103)) (lf 132507191861423) (lf 3539321)) (node (node (lf 1324087980348211239) (lf 1157540566511796298) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 185823505580115) (lf 1144050661371822262) (lf 8855211860285916020764)) (node (node (lf 64324987297813) (lf 909805195021025294) (lf 64324987297813) (lf 64324987297813)) (lf 138003676356819) (lf 2105473) (lf 8043618178033072422952)) (node (node (lf 12685107357) (lf 91264028819492) (lf 12685107357) (lf 12685107357)) (lf 2105553) (lf 3522881) (lf 9298077857433082495048))) (node (node (node (lf 50029859676187) (lf 11141390374) (lf 50029859676187) (lf 50029859676187)) (node (lf 5167996997) (lf 135255500439656) (lf 5167996997) (lf 5167996997)) (lf 16443662515) (lf 5756068777307456864272)) (node (node (lf 4094009381) (lf 78067741605900) (lf 4094009381) (lf 4094009381)) (lf 134704738771155) (lf 69827377979483) (lf 8043618171436002656284)) (node (node (lf 135801968418983) (lf 1071941381091704852) (lf 135801968418983) (lf 135801968418983)) (lf 6241869853) (lf 3514795) (lf 9297996777246626889772)) (node (node (lf 12819325103) (lf 134148203773988) (lf 12819325103) (lf 12819325103)) (lf 1621361844068098088) (lf 3162451) (lf 9298239993616737894484))))) (node (node (node (node (node (lf 581647) (lf 9372081028500401651824) (lf 581647) (lf 581647)) (node (lf 12819226783) (lf 1098987168514752548) (lf 12819226783) (lf 12819226783)) (lf 136905372803273) (lf 3391829)) (node (node (lf 1270064576834273307) (lf 11945787425) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 5167947789) (lf 135256305746036) (lf 5167947789) (lf 5167947789)) (lf 16846315699) (lf 7600761199080276983824)) (node (node (lf 1540269) (lf 91262015537164) (lf 1540269) (lf 1540269)) (lf 65426781003847) (lf 13946297033705294348346) (lf 8043699236229295472668)) (node (node (lf 3825655833) (lf 11140382740) (lf 3825655833) (lf 3825655833)) (lf 14832853197) (lf 3440913) (lf 9150503889449974857772))) (node (node (node (lf 42334217805837) (lf 141302814277644) (lf 42334217805837) (lf 42334217805837)) (node (lf 2105533) (lf 7453286337776762372134) (lf 2105533) (lf 2105533)) (lf 16846282987) (lf 3178857)) (node (node (lf 120957017759898) (lf 15570108449) (lf 120957017759898) (lf 120957017759898)) (node (lf 131405532717255) (lf 1107996566926999620) (lf 131405532717255) (lf 131405532717255)) (lf 136905641205941) (lf 6862891440528599253016)) (node (node (lf 3288719377) (lf 1108000964973576204) (lf 3288719377) (lf 3288719377)) (lf 5973286937) (lf 8389615709) (lf 6862999530218191224862)) (node (node (lf 16711622809) (lf 1044946171204288532) (lf 16711622809) (lf 16711622809)) (lf 8523603999) (lf 3359007) (lf 9371783757939645825076))) (node (node (node (lf 10035389081661512728588) (lf 1318932) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1468220762757857351) (lf 135251876560946) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 69826572574827) (lf 3162487)) (node (node (lf 1319071) (lf 141303216980036) (lf 1319071) (lf 1319071)) (lf 14027448525) (lf 1684415537923154006) (lf 7822131141761518780444)) (node (node (lf 102816619602099) (lf 111060204470286) (lf 102816619602099) (lf 102816619602099)) (lf 67626072694859) (lf 115457138711704186634616894) (lf 8043699237328807100446)) (node (node (lf 1126004372998078618) (lf 130852219371546) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 106390194915959185433296928) (lf 3309875) (lf 8043735281518988918842))) (node (node (node (lf 12215107736) (lf 294945) (lf 12215107736) (lf 12215107736)) (node (lf 1486246156383649867) (lf 137452242026566) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1144046262788374702) (lf 3416479)) (node (node (lf 12215238823) (lf 1157560357721391178) (lf 12215238823) (lf 12215238823)) (lf 119861130461395) (lf 66528440393817) (lf 7527055294175667142684)) (node (node (lf 134152768102578) (lf 8560181040999756775438) (lf 134152768102578) (lf 134152768102578)) (lf 138003407855771) (lf 2105599) (lf 8855220876281263800364)) (node (node (lf 16980091037) (lf 13556596772) (lf 16980091037) (lf 16980091037)) (lf 1990885) (lf 3293509) (lf 8855401037858544992332)))) (node (node (node (node (lf 1646737) (lf 141300800765985) (lf 1646737) (lf 1646737)) (node (lf 516145) (lf 1126010965704917028) (lf 516145) (lf 516145)) (lf 1117024664621449416) (lf 3408225)) (node (node (lf 102265185861787) (lf 1318980) (lf 102265185861787) (lf 102265185861787)) (node (lf 120960239378634) (lf 945853783786160178) (lf 120960239378634) (lf 120960239378634)) (lf 68727597867061) (lf 7379409277394614468624)) (node (node (lf 11142328850567662002190) (lf 557068) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 122609976631495) (lf 140204578791643) (lf 8855401011470265925660)) (node (node (lf 8120639541) (lf 13288128532) (lf 8120639541) (lf 8120639541)) (lf 16980353237) (lf 3178773) (lf 9298140892434703007788))) (node (node (node (lf 25840603766799) (lf 88520215789582) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450145) (lf 1125991174495567910) (lf 1450145) (lf 1450145)) (lf 8389484621) (lf 3244397)) (node (node (lf 52228882915343) (lf 17248927854) (lf 52228882915343) (lf 52228882915343)) (node (lf 122609439662223) (lf 1126035154961088580) (lf 122609439662223) (lf 122609439662223)) (lf 139104664330421) (lf 6862963498122637312024)) (node (node (lf 7583703057) (lf 891790796242714638) (lf 7583703057) (lf 7583703057)) (lf 16711885015) (lf 114852675792889672658288700) (lf 7379535385880762466334)) (node (node (lf 67623924949019) (lf 1126015363751493652) (lf 67623924949019) (lf 67623924949019)) (lf 14967070879) (lf 3195173) (lf 9372062981116543303732))) (node (node (node (lf 11879456911) (lf 141302814277652) (lf 11879456911) (lf 11879456911)) (node (lf 14362935495) (lf 14093533252) (lf 14362935495) (lf 14362935495)) (lf 69826438094895) (lf 3309943)) (node (node (lf 29140078370853) (lf 1157536168196784198) (lf 29140078370853) (lf 29140078370853)) (lf 14027432137) (lf 136905775538391) (lf 9150296715071022415900)) (node (node (lf 133053122248883) (lf 134149948997646) (lf 133053122248883) (lf 133053122248883)) (lf 104576584825608357357895706) (lf 140204578824415) (lf 8855419026968287068190)) (node (node (lf 8389107771) (lf 801725400631099418) (lf 8389107771) (lf 8389107771)) (lf 1826977) (lf 3359035) (lf 8855419042361449857082))) (node (node (node (lf 14362787998) (lf 111061479538724) (lf 14362787998) (lf 14362787998)) (node (lf 129206509478091) (lf 134153975529546) (lf 129206509478091) (lf 129206509478091)) (lf 111225898279995991730552880) (lf 3359103)) (node (node (lf 57727112241189) (lf 1157562557281550418) (lf 57727112241189) (lf 57727112241189)) (lf 1744981) (lf 113643749955257345633878072) (lf 8043591149838238384156)) (node (node (lf 34638307680295) (lf 9076707889463073259534) (lf 34638307680295) (lf 34638307680295)) (lf 9224371956933029675162) (lf 3187075) (lf 9371765739143089799212)) (node (node (lf 8523341883) (lf 16375513124) (lf 8523341883) (lf 8523341883)) (lf 16376463589) (lf 3457353) (lf 9372026965513663807564)))) (node (node (node (node (lf 11342651537) (lf 1318924) (lf 11342651537) (lf 11342651537)) (node (lf 1564861) (lf 108862791794726) (lf 1564861) (lf 1564861)) (lf 1117024664621220008) (lf 3514795)) (node (node (lf 119859250970779) (lf 13288611910) (lf 119859250970779) (lf 119859250970779)) (node (lf 61028197556295) (lf 9002920932959310135346) (lf 61028197556295) (lf 61028197556295)) (lf 1675405039931916340) (lf 7600833256674315042832)) (node (node (lf 105015105872015) (lf 15570108428) (lf 105015105872015) (lf 105015105872015)) (lf 16577650887) (lf 9372081034555501134010) (lf 9371927859933582409756)) (node (node (lf 12416639157) (lf 15972810772) (lf 12416639157) (lf 12416639157)) (lf 6376087639) (lf 3326229) (lf 9298276000423524368428))) (node (node (node (lf 96217938927759) (lf 88520216051726) (lf 96217938927759) (lf 96217938927759)) (node (lf 1459212463857270853) (lf 9224480013630762303526) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 8389533741) (lf 3457393)) (node (node (lf 10671579279) (lf 16778535034) (lf 10671579279) (lf 10671579279)) (node (lf 8191291231262545068174) (lf 9224416983027188301898) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298276040563618382004) (lf 6346391615862070296604)) (node (node (lf 16174686381) (lf 7305604285601620901902) (lf 16174686381) (lf 16174686381)) (lf 16711884953) (lf 2089087) (lf 7896044219945569435678)) (node (node (lf 138001394393243) (lf 891797393312612378) (lf 138001394393243) (lf 138001394393243)) (lf 17114587343) (lf 3326245) (lf 9372026953419035902006))) (node (node (node (lf 46731190542357) (lf 10335035418) (lf 46731190542357) (lf 46731190542357)) (node (lf 99135754527527676485877828) (lf 16509747268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507192090799) (lf 3449251)) (node (node (lf 1368103) (lf 1126008769299300422) (lf 1368103) (lf 1368103)) (lf 1728595) (lf 140204310421719) (lf 6862963500321660567580)) (node (node (lf 29140480991253) (lf 7305712371992677990414) (lf 29140480991253) (lf 29140480991253)) (lf 121510733373595) (lf 9445881521099733975230) (lf 9298239963929923944478)) (node (node (lf 8389107757) (lf 7748524308352129875994) (lf 8389107757) (lf 8389107757)) (lf 1810593) (lf 3440961) (lf 9298239979323086733370))) (node (node (node (lf 1777817) (lf 137449758998564) (lf 1777817) (lf 1777817)) (node (lf 128657491869899) (lf 130855977467986) (lf 128657491869899) (lf 128657491869899)) (lf 16577896691) (lf 3473791)) (node (node (lf 12416524455) (lf 1126030759531855982) (lf 12416524455) (lf 12416524455)) (lf 64327135158293) (lf 9445854497302006923448) (lf 7600896313666168111132)) (node (node (lf 12416639155) (lf 9224480000436622770190) (lf 12416639155) (lf 12416639155)) (lf 6241869909) (lf 3350935) (lf 8043618180232095678508)) (node (node (lf 8523341871) (lf 909824986230177828) (lf 8523341871) (lf 8523341871)) (lf 62129453998121) (lf 3293515) (lf 9150666037728258162766)))) (node (node (node (node (lf 109962438312080) (lf 141300532297740) (lf 109962438312080) (lf 109962438312080)) (node (lf 2105535) (lf 130853024677926) (lf 2105535) (lf 2105535)) (lf 876619) (lf 3228003)) (node (node (lf 51129237069845) (lf 17248632906) (lf 51129237069845) (lf 51129237069845)) (node (lf 131405666967751) (lf 8781695112063214223410) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028069) (lf 7600959357463881646096)) (node (node (lf 1071961176731410598) (lf 16778215436) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 5973401625) (lf 9372076526007534436538) (lf 6862963501421172195358)) (node (node (lf 12416622745) (lf 909824986230177812) (lf 12416622745) (lf 12416622745)) (lf 8523604055) (lf 3162395) (lf 9371783754641110941742))) (node (node (node (lf 113260302041231) (lf 1107974028549603342) (lf 113260302041231) (lf 113260302041231)) (node (lf 1630279) (lf 115460666966066) (lf 1630279) (lf 1630279)) (lf 1639378441600843820) (lf 3178869)) (node (node (lf 270367) (lf 111061479538756) (lf 270367) (lf 270367)) (node (lf 5436448841) (lf 9224480033421971603530) (lf 5436448841) (lf 5436448841)) (lf 2023543) (lf 6862900449926877265948)) (node (node (lf 32439284441139) (lf 91268994875406) (lf 32439284441139) (lf 32439284441139)) (lf 52232909905995) (lf 69827243663423) (lf 9297996769550045495326)) (node (node (lf 1126004373065261234) (lf 108861986488346) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 778321) (lf 3359023) (lf 8043699252721969889338))) (node (node (node (lf 1243039680132513813) (lf 909815645750247450) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 15638143177) (lf 127556637229126) (lf 15638143177) (lf 15638143177)) (lf 140203773485263) (lf 3187075)) (node (node (lf 100617059377319) (lf 1044946175029739594) (lf 100617059377319) (lf 100617059377319)) (lf 185823505596499) (lf 1117028513516011702) (lf 9297933718055750565916)) (node (node (lf 134702591025331) (lf 1044913185855406094) (lf 134702591025331) (lf 134702591025331)) (lf 122610245066907) (lf 1056895) (lf 8855355982071061905448)) (node (node (lf 16980091067) (lf 909818389160312868) (lf 16980091067) (lf 16980091067)) (lf 1712289) (lf 3547567) (lf 8855419050058031251528))) (node (node (node (lf 50031738724379) (lf 17248337958) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336231399437) (lf 137454523727976) (lf 42336231399437) (lf 42336231399437)) (lf 16846348531) (lf 7379382255796850196496)) (node (node (lf 3020201997) (lf 9529573388) (lf 3020201997) (lf 3020201997)) (lf 134705007206611) (lf 69827377979451) (lf 8855274910680699322396)) (node (node (lf 16577388723) (lf 294932) (lf 16577388723) (lf 16577388723)) (lf 8389369941) (lf 3547567) (lf 9371783753541599313964)) (node (node (lf 17114325179) (lf 137447141310500) (lf 17114325179) (lf 17114325179)) (lf 1621357445551554600) (lf 3227987) (lf 9298239994716249522262))))) (node (node (node (node (node (lf 581671) (lf 88520216551438) (lf 581671) (lf 581671)) (node (lf 17114325167) (lf 1126008766681628708) (lf 17114325167) (lf 17114325167)) (lf 136905372803241) (lf 3391835)) (node (node (lf 102815008792731) (lf 11946696754) (lf 102815008792731) (lf 102815008792731)) (node (lf 120960239378634) (lf 137455329034356) (lf 120960239378634) (lf 120960239378634)) (lf 16309182643) (lf 8043483056850111528976)) (node (node (lf 12617908397) (lf 294924) (lf 12617908397) (lf 12617908397)) (lf 119311441748167) (lf 13946306040904549089338) (lf 8043708243428550230044)) (node (node (lf 8120639543) (lf 909818389160312852) (lf 8120639543) (lf 8120639543)) (lf 16980353243) (lf 3457297) (lf 9371864818334892130348))) (node (node (node (lf 1207006483456327693) (lf 141303753916428) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1515697) (lf 909818389160558630) (lf 1515697) (lf 1515697)) (lf 16040943819) (lf 3211625)) (node (node (lf 990895282853224602) (lf 15570575464) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 113813078204559) (lf 1098993765584617540) (lf 113813078204559) (lf 113813078204559)) (lf 136905641074869) (lf 8043483061248158040088)) (node (node (lf 3288702993) (lf 78067741655054) (lf 3288702993) (lf 3288702993)) (lf 8120901657) (lf 8389615677) (lf 8043591150937750011934)) (node (node (lf 1531963) (lf 1071967769371164692) (lf 1531963) (lf 1531963)) (lf 14967070935) (lf 3490079) (lf 9150548929844295155764))) (node (node (node (lf 82209907429036952849072140) (lf 97867339808788) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 118211393167559) (lf 137450899849266) (lf 118211393167559) (lf 118211393167559)) (lf 69826572574799) (lf 3211639)) (node (node (lf 1319069) (lf 141303619682372) (lf 1319069) (lf 1319069)) (lf 14027448521) (lf 1684415537923153974) (lf 7895918118056491204636)) (node (node (lf 133603213631667) (lf 115458251046926) (lf 133603213631667) (lf 133603213631667)) (lf 50033349713947) (lf 115457138711704186097745982) (lf 8043708244528061857822)) (node (node (lf 4094124085) (lf 134150754304026) (lf 4094124085) (lf 4094124085)) (lf 1827037) (lf 3326259) (lf 8855392020763685584954))) (node (node (node (lf 14362591384) (lf 1318948) (lf 14362591384) (lf 14362591384)) (node (lf 1486246157188956235) (lf 115462277578826) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1144045712696787118) (lf 3473789)) (node (node (lf 1384489) (lf 1157562556744679498) (lf 1384489) (lf 1384489)) (lf 133055269994707) (lf 66528440393785) (lf 7600842270470639566876)) (node (node (lf 134153036538034) (lf 8560199055398266290190) (lf 134153036538034) (lf 134153036538034)) (lf 138003407790235) (lf 2105597) (lf 6862999537914772619308)) (node (node (lf 4228341815) (lf 14093533220) (lf 4228341815) (lf 4228341815)) (lf 1990891) (lf 3342661) (lf 8855419052257054507084)))) (node (node (node (node (lf 1384601) (lf 137449759055994) (lf 1384601) (lf 1384601)) (node (lf 1056831) (lf 1126030756914511908) (lf 1056831) (lf 1056831)) (lf 1117024664621449384) (lf 3440993)) (node (node (lf 119857371906203) (lf 2105412) (lf 119857371906203) (lf 119857371906203)) (node (lf 14765629642) (lf 1071954575231582258) (lf 14765629642) (lf 14765629642)) (lf 66528305913909) (lf 7526983229984559317008)) (node (node (lf 91277957943850287122137102) (lf 13288128524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 135804116164807) (lf 140204578660539) (lf 8855419025868775440412)) (node (node (lf 3825541145) (lf 13556596756) (lf 3825541145) (lf 3825541145)) (lf 14832803997) (lf 3227925) (lf 9150666019036560490540))) (node (node (node (lf 43432789811215) (lf 9529729038) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105521) (lf 8781559997477323096102) (lf 2105521) (lf 2105521)) (lf 8389484589) (lf 3211631)) (node (node (lf 52231030431771) (lf 16375881844) (lf 52231030431771) (lf 52231030431771)) (node (lf 131405532684431) (lf 9002920943954426413126) (lf 131405532684431) (lf 131405532684431)) (lf 134705544077493) (lf 8855211858086892765208)) (node (node (lf 11879702697) (lf 909805195020632078) (lf 11879702697) (lf 11879702697)) (lf 14564368585) (lf 1153060609606975676) (lf 7527109338470707314718)) (node (node (lf 11585104751533025091610) (lf 1126030756914511892) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 14967038159) (lf 3227941) (lf 8043618185729653817398))) (node (node (node (lf 14026940559) (lf 130852689133588) (lf 14026940559) (lf 14026940559)) (node (lf 14362984647) (lf 15570108484) (lf 14362984647) (lf 14362984647)) (lf 13503521126143666798638) (lf 3375481)) (node (node (lf 160531650773029) (lf 1157552660871446598) (lf 160531650773029) (lf 160531650773029)) (lf 14027432081) (lf 140204444672215) (lf 9297870667660967264284)) (node (node (lf 133053390684339) (lf 135249460641806) (lf 133053390684339) (lf 133053390684339)) (lf 121510733439179) (lf 140204578824383) (lf 9150566932148176764958)) (node (node (lf 4094074909) (lf 8781451904489196240922) (lf 4094074909) (lf 4094074909)) (lf 1810649) (lf 3350935) (lf 9150566947541339553850))) (node (node (node (lf 1261056277933719577) (lf 141300800765988) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 129207314800843) (lf 135253487173706) (lf 129207314800843) (lf 129207314800843)) (lf 1153054011731804368) (lf 3383707)) (node (node (lf 57727649128485) (lf 1157560359734657128) (lf 57727649128485) (lf 57727649128485)) (lf 48933972369429) (lf 136905775554793) (lf 6863008536317934354460)) (node (node (lf 65424633258023) (lf 9224281842053018107918) (lf 65424633258023) (lf 65424633258023)) (lf 9224371956933029609626) (lf 3252619) (lf 7379535393577343860780)) (node (node (lf 4228309023) (lf 16509747236) (lf 4228309023) (lf 4228309023)) (lf 1908841) (lf 3162443) (lf 9298276018015710412876)))) (node (node (node (node (lf 13490135185) (lf 2105356) (lf 13490135185) (lf 13490135185)) (node (lf 1564857) (lf 111061815083046) (lf 1564857) (lf 1564857)) (lf 1925227) (lf 3539297)) (node (node (lf 1286173) (lf 17248600134) (lf 1286173) (lf 1286173)) (node (lf 43435743043599) (lf 9076707909254282559538) (lf 43435743043599) (lf 43435743043599)) (lf 1675407238955171892) (lf 8855211853688846254096)) (node (node (lf 131404458746023) (lf 15972810764) (lf 131404458746023) (lf 131404458746023)) (lf 9076798002144061571270) (lf 9372081034555501002938) (lf 9298239962830412316700)) (node (node (lf 12416639145) (lf 16375513108) (lf 12416639145) (lf 12416639145)) (lf 6376087631) (lf 3424537) (lf 9372080991117006307372))) (node (node (node (lf 113811198713999) (lf 909815644944941070) (lf 113811198713999) (lf 113811198713999)) (node (lf 178125984563269) (lf 11945934898) (lf 178125984563269) (lf 178125984563269)) (lf 7583932461) (lf 3482023)) (node (node (lf 14966579343) (lf 17249026170) (lf 14966579343) (lf 14966579343)) (node (lf 8781650092566125297806) (lf 9076870052035007725642) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9150688575524852891828) (lf 6420178592157042720796)) (node (node (lf 16174686377) (lf 7748326143371455447054) (lf 16174686377) (lf 16174686377)) (lf 1794139) (lf 69827243729007) (lf 8043618172535514284062)) (node (node (lf 138001528610971) (lf 91269800181786) (lf 138001528610971) (lf 138001528610971)) (lf 14966972575) (lf 3326247) (lf 9372080996614564446262))) (node (node (node (lf 46732801155093) (lf 10805788698) (lf 46732801155093) (lf 46732801155093)) (node (lf 128107132035271) (lf 16778215492) (lf 128107132035271) (lf 128107132035271)) (lf 140203907735759) (lf 3473785)) (node (node (lf 30239724216359) (lf 1157562556476244038) (lf 30239724216359) (lf 30239724216359)) (lf 1522266157846528083) (lf 140204310192311) (lf 7527046286976412385308)) (node (node (lf 64324987412517) (lf 7453286324582622838798) (lf 64324987412517) (lf 64324987412517)) (lf 138003542139035) (lf 9445881521099197104318) (lf 6862963506918730334248)) (node (node (lf 8389107741) (lf 8560235090792355086362) (lf 8389107741) (lf 8389107741)) (lf 2105561) (lf 3473729) (lf 9298276008120105762874))) (node (node (node (lf 1269787) (lf 141304022384676) (lf 1269787) (lf 1269787)) (node (lf 1679437) (lf 134154512400466) (lf 1679437) (lf 1679437)) (lf 16846332147) (lf 3506559)) (node (node (lf 15637749927) (lf 1157560360539963508) (lf 15637749927) (lf 15637749927)) (lf 64327135043605) (lf 9445854496202495295672) (lf 7822257242551085383708)) (node (node (lf 12416639143) (lf 84664811470868) (lf 12416639143) (lf 12416639143)) (lf 6241869901) (lf 3449251) (lf 8855274919476792344620)) (node (node (lf 8523341855) (lf 111055641018404) (lf 8523341855) (lf 8523341855)) (lf 66527500509225) (lf 3342667) (lf 9298239990318203011150)))) (node (node (node (node (lf 24740957921293) (lf 141300800765964) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548473) (lf 134151559610406) (lf 1548473) (lf 1548473)) (lf 8255299691) (lf 3260771)) (node (node (lf 33537051025421) (lf 14093533217) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912858267791) (lf 9076870038840868192306) (lf 114912858267791) (lf 114912858267791)) (lf 139104933028053) (lf 7896107262643771342864)) (node (node (lf 1071953480082833550) (lf 891810587452260364) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 8120901717) (lf 2072701) (lf 8043555122140730982430)) (node (node (lf 16711622837) (lf 111055641018388) (lf 16711622837) (lf 16711622837)) (lf 6376054815) (lf 3244315) (lf 9298086850338686091310))) (node (node (node (lf 113261375783055) (lf 1125988427059118094) (lf 113261375783055) (lf 113261375783055)) (node (lf 5302198343) (lf 127555295051826) (lf 5302198343) (lf 5302198343)) (lf 1639371844128178220) (lf 3277173)) (node (node (lf 270365) (lf 141300800766020) (lf 270365) (lf 270365)) (node (lf 7583965257) (lf 9076843034835289964626) (lf 7583965257) (lf 7583965257)) (lf 69827109511255) (lf 7379409283991684235292)) (node (node (lf 168228903354419) (lf 97866064740366) (lf 168228903354419) (lf 168228903354419)) (lf 52232909905947) (lf 69826975227999) (lf 9371783745845017919518)) (node (node (lf 9224227824150620029082) (lf 111061009776666) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 761945) (lf 3162419) (lf 8043708259921224646714))) (node (node (node (lf 14429708441) (lf 1157536165243994138) (lf 14429708441) (lf 14429708441)) (node (lf 1044953874766045382) (lf 130855172161606) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 140203773485231) (lf 3219847)) (node (node (lf 100067236446375) (lf 1157552661139882058) (lf 100067236446375) (lf 100067236446375)) (lf 120410953392339) (lf 1144050661371592886) (lf 9371720694350722990108)) (node (node (lf 134702859460787) (lf 1107963581578117134) (lf 134702859460787) (lf 134702859460787)) (lf 122610245001371) (lf 1056893) (lf 8855419032465845207080)) (node (node (lf 12685058221) (lf 11945787428) (lf 12685058221) (lf 12685058221)) (lf 9445732885817342951584) (lf 3178821) (lf 9298239987019668127816))) (node (node (node (lf 50031738740763) (lf 1157540564095877158) (lf 50031738740763) (lf 50031738740763)) (node (lf 5167996941) (lf 134156391448686) (lf 5167996941) (lf 5167996941)) (lf 16577880275) (lf 5829873768000938803216)) (node (node (lf 12617908397) (lf 163852) (lf 12617908397) (lf 12617908397)) (lf 1098999269854716114) (lf 68727731871803) (lf 9150422815860589019164)) (node (node (lf 12819292327) (lf 4563697684) (lf 12819292327) (lf 12819292327)) (lf 6241820701) (lf 3244301) (lf 7527172396562072010796)) (node (node (lf 12819292335) (lf 909835981346619428) (lf 12819292335) (lf 12819292335)) (lf 1621361843598065704) (lf 3277139) (lf 9150666044325327929434))))) (node (node (node (node (node (lf 1253521) (lf 10805583892) (lf 1253521) (lf 1253521)) (node (lf 17114325151) (lf 1071967769371164708) (lf 17114325151) (lf 17114325151)) (lf 132506789159081) (lf 3318163)) (node (node (lf 120409073885339) (lf 17248436274) (lf 120409073885339) (lf 120409073885339)) (node (lf 120960239378634) (lf 137455463252086) (lf 120960239378634) (lf 120960239378634)) (lf 2007157) (lf 6346391609265000529936)) (node (node (lf 1433647) (lf 11140382732) (lf 1433647) (lf 1433647)) (lf 14564384979) (lf 140204713140459) (lf 8043735265026314502172)) (node (node (lf 3825639465) (lf 11945787412) (lf 3825639465) (lf 3825639465)) (lf 14832853149) (lf 3490065) (lf 8855364991469339918380))) (node (node (node (lf 1207006484530167821) (lf 88520215658510) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1515681) (lf 1098969576328691750) (lf 1515681) (lf 1515681)) (lf 16846250187) (lf 3309929)) (node (node (lf 120958896832669) (lf 17248878696) (lf 120958896832669) (lf 120958896832669)) (node (lf 122609439694991) (lf 1126027458379579460) (lf 122609439694991) (lf 122609439694991)) (lf 139104664461525) (lf 6862900447727854010392)) (node (node (lf 3288670225) (lf 9529622542) (lf 3288670225) (lf 3288670225)) (lf 14564384981) (lf 8389566557) (lf 6863008537417445982238)) (node (node (lf 67624059232283) (lf 1098989367538040852) (lf 67624059232283) (lf 67624059232283)) (lf 14967070927) (lf 3522847) (lf 8855419039062914973748))) (node (node (node (lf 10035389090458612408334) (lf 10805084180) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 117661570236615) (lf 13288128580) (lf 117661570236615) (lf 117661570236615)) (lf 69826572574767) (lf 3252619)) (node (node (lf 1319065) (lf 141303753916484) (lf 1319065) (lf 1319065)) (lf 16174948559) (lf 1684412239320891446) (lf 8043492070646436053020)) (node (node (lf 102266796671155) (lf 127552879132686) (lf 102266796671155) (lf 102266796671155)) (lf 67626072694811) (lf 115457138711701987074490430) (lf 8043735266125826129950)) (node (node (lf 4094124077) (lf 135250265948186) (lf 4094124077) (lf 4094124077)) (lf 1827033) (lf 3359031) (lf 8043744288718243676218))) (node (node (node (lf 14362787992) (lf 2105380) (lf 14362787992) (lf 14362787992)) (node (lf 1486246157188972619) (lf 127556905664586) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1974385) (lf 3506557)) (node (node (lf 26940786663461) (lf 1157552661676752978) (lf 26940786663461) (lf 26940786663461)) (lf 133055538430163) (lf 113643749955258445950812216) (lf 8043564128240474112028)) (node (node (lf 134153036562613) (lf 8781559984283183562766) (lf 134153036562613) (lf 134153036562613)) (lf 9224371956933029675210) (lf 2105593) (lf 6863008545114027376684)) (node (node (lf 4228341807) (lf 15570108452) (lf 4228341807) (lf 4228341807)) (lf 16242262244) (lf 3211591) (lf 9150666036628746534988)))) (node (node (node (node (lf 1646745) (lf 88520215609356) (lf 1646745) (lf 1646745)) (node (lf 466993) (lf 97867675353126) (lf 466993) (lf 466993)) (lf 1080992018976014504) (lf 3473761)) (node (node (lf 981886983952629915) (lf 13288128545) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14765654221) (lf 1125997771565334578) (lf 14765654221) (lf 14765654221)) (lf 68727329169461) (lf 8043492064049366286352)) (node (node (lf 97318524477583) (lf 13556596748) (lf 97318524477583) (lf 97318524477583)) (lf 14430134471) (lf 138005018534075) (lf 9150566931048665137180)) (node (node (lf 8120639529) (lf 14093533204) (lf 8120639529) (lf 8120639529)) (lf 14832738461) (lf 3277077) (lf 9298239971626505338924))) (node (node (node (lf 43433863553039) (lf 10805690382) (lf 43433863553039) (lf 43433863553039)) (node (lf 9445588753034933305504) (lf 9224281855247157641254) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 7181279277) (lf 3244399)) (node (node (lf 10551960982613844549658) (lf 17248977012) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 131406606491791) (lf 9076707920249398837318) (lf 131406606491791) (lf 131406606491791)) (lf 9298276040563618513108) (lf 8043618169236979400728)) (node (node (lf 11879702673) (lf 1107963581577723918) (lf 11879702673) (lf 11879702673)) (lf 16711885013) (lf 1153060609606779068) (lf 7600896314765679738910)) (node (node (lf 103916399648923) (lf 10335059994) (lf 103916399648923) (lf 103916399648923)) (lf 17114587351) (lf 3260709) (lf 9297996782744185028662))) (node (node (node (lf 936845490254913678) (lf 137449758998548) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1646665) (lf 15972810820) (lf 1646665) (lf 1646665)) (lf 13503584176538449985582) (lf 3408249)) (node (node (lf 160532187643941) (lf 1157555959406379078) (lf 160532187643941) (lf 160532187643941)) (lf 16174948553) (lf 140204444672183) (lf 9371657643955939688476)) (node (node (lf 133053390700723) (lf 137448483930126) (lf 133053390700723) (lf 133053390700723)) (lf 138003542139091) (lf 9445881521099734106334) (lf 9298140884738121613342)) (node (node (lf 8389107765) (lf 945840589646626842) (lf 8389107765) (lf 8389107765)) (lf 1810641) (lf 3375425) (lf 9298140900131284402234))) (node (node (node (lf 10330573028833030774804) (lf 141301337702436) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 128656686547147) (lf 137452510462026) (lf 128656686547147) (lf 128656686547147)) (lf 1153054011731607728) (lf 3408255)) (node (node (lf 10920940896786848227366) (lf 1126027460996972648) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 64327135158341) (lf 136905775456441) (lf 8043600157037493141532)) (node (node (lf 11437512784544570728498) (lf 9224443971639603740686) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 9224362949183415074970) (lf 3285391) (lf 7527109346167288709164)) (node (node (lf 8523341879) (lf 16778215460) (lf 8523341879) (lf 8523341879)) (lf 66528037642313) (lf 3195211) (lf 9372081008709192351820)))) (node (node (node (node (lf 13490266257) (lf 10805084172) (lf 13490266257) (lf 13490266257)) (node (lf 1564849) (lf 115459861659686) (lf 1564849) (lf 1564849)) (lf 909419) (lf 3162467)) (node (node (lf 15944730714125) (lf 13556596769) (lf 15944730714125) (lf 15944730714125)) (node (lf 100949364644900102929432590) (lf 8560235103986494619698) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104664576213) (lf 7527055287578597376016)) (node (node (lf 131403384938639) (lf 16375513100) (lf 131403384938639) (lf 131403384938639)) (lf 5973401685) (lf 9372081034554964132026) (lf 6862945487022662680606)) (node (node (lf 16711622839) (lf 16509747220) (lf 16711622839) (lf 16711622839)) (lf 8523604059) (lf 3490073) (lf 8043618181331607306286))) (node (node (node (lf 113811198828687) (lf 945844441963970574) (lf 113811198828687) (lf 113811198828687)) (node (lf 178126521434181) (lf 108863597101106) (lf 178126521434181) (lf 178126521434181)) (lf 8389238829) (lf 3506545)) (node (node (lf 8191210140627843104910) (lf 1157552659529269298) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8781650092566125265038) (lf 9076897073632771997770) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9298262528114529304756) (lf 6641539521041959993372)) (node (node (lf 16174686353) (lf 9529753614) (lf 16174686353) (lf 16174686353)) (lf 51133398278219) (lf 69827243728959) (lf 8855274911780210950174)) (node (node (lf 138001260109979) (lf 97866870046746) (lf 138001260109979) (lf 138001260109979)) (lf 17114587295) (lf 3424553) (lf 8043681238323460374586))) (node (node (node (lf 1243022086335823893) (lf 17248239642) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 128107668906183) (lf 111063962566726) (lf 128107668906183) (lf 128107668906183)) (lf 140203907735727) (lf 3506553)) (node (node (lf 3691323431) (lf 945866983227408458) (lf 3691323431) (lf 3691323431)) (lf 185823237144659) (lf 1144050661371822294) (lf 8043555121041219354652)) (node (node (lf 64324987412501) (lf 891790796243107854) (lf 64324987412501) (lf 64324987412501)) (lf 122610245066955) (lf 9445881518900173848766) (lf 8855211866882985787432)) (node (node (lf 12685107381) (lf 11140382756) (lf 12685107381) (lf 12685107381)) (lf 1777825) (lf 3506497) (lf 8855355999663247949896))) (node (node (node (lf 32437673631771) (lf 11140382753) (lf 32437673631771) (lf 32437673631771)) (node (lf 44535388921869) (lf 137453047332946) (lf 44535388921869) (lf 44535388921869)) (lf 16443662547) (lf 3539327)) (node (node (lf 1044936280432255142) (lf 1126035157578367094) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 102762974726248130400632852) (lf 2056315) (lf 7896044218846057807900)) (node (node (lf 12282388647) (lf 10334978068) (lf 12282388647) (lf 12282388647)) (lf 8389369947) (lf 3482023) (lf 9150422824656682041388)) (node (node (lf 12819325111) (lf 127550328700964) (lf 12819325111) (lf 12819325111)) (lf 1621361844068098120) (lf 3539279) (lf 9372081009808703979598)))) (node (node (node (node (lf 42333143965709) (lf 115459526115340) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548465) (lf 137450094542886) (lf 1548465) (lf 1548465)) (lf 7449960523) (lf 3309923)) (node (node (lf 85837127663781805736280076) (lf 14094180434) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 131405666967695) (lf 9224443991430813040690) (lf 131405666967695) (lf 131405666967695)) (lf 139104933028021) (lf 7600977371862391160848)) (node (node (lf 1071961176731410574) (lf 1071954575231434764) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 5973385241) (lf 8389615733) (lf 6862972508620426952734)) (node (node (lf 12416524441) (lf 115454224400404) (lf 12416524441) (lf 12416524441)) (lf 8523604047) (lf 3293467) (lf 9298239972726016966702))) (node (node (node (lf 927837191354318991) (lf 88521021014036) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 5839069255) (lf 130853829984306) (lf 5839069255) (lf 5839069255)) (lf 1639378441197944876) (lf 3309941)) (node (node (lf 270361) (lf 141301337702468) (lf 270361) (lf 270361)) (node (lf 5436416017) (lf 9224471030620763357266) (lf 5436416017) (lf 5436416017)) (lf 69827109511223) (lf 7526983236581629083676)) (node (node (lf 168229171789875) (lf 9530015758) (lf 168229171789875) (lf 168229171789875)) (lf 52232909840411) (lf 69826975227967) (lf 8043681222930297585694)) (node (node (lf 1126004373065261210) (lf 115459056353306) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1056857) (lf 3195187) (lf 9298086856935755857978))) (node (node (node (lf 14429905049) (lf 1157540563290570778) (lf 14429905049) (lf 14429905049)) (node (lf 1663051) (lf 134153707094086) (lf 1663051) (lf 1663051)) (lf 140203773255855) (lf 3244411)) (node (node (lf 11678318759) (lf 1157555959674814538) (lf 11678318759) (lf 11678318759)) (lf 133605361361107) (lf 1144050111280234678) (lf 6715398554930970476572)) (node (node (lf 103366442524850) (lf 1125977980356034574) (lf 103366442524850) (lf 103366442524850)) (lf 138003407855819) (lf 1056889) (lf 9298239969427482083368)) (node (node (lf 12685058205) (lf 557092) (lf 12685058205) (lf 12685058205)) (lf 2900074) (lf 3227973) (lf 8855365009061525962828))) (node (node (node (lf 1270046982769180699) (lf 1157552658723962918) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 5436448837) (lf 135255903092846) (lf 5436448837) (lf 5436448837)) (lf 16577880243) (lf 6420169578360718196752)) (node (node (lf 1441965) (lf 111055640625164) (lf 1441965) (lf 1441965)) (lf 134155184308437) (lf 69827243499579) (lf 9297996768450533867548)) (node (node (lf 16577388711) (lf 108856349065236) (lf 16577388711) (lf 16577388711)) (lf 8389369885) (lf 3293453) (lf 7600977387255553949740)) (node (node (lf 12819292319) (lf 945864778902454308) (lf 12819292319) (lf 12819292319)) (lf 136904835899593) (lf 3293523) (lf 9298239996915272777818))))))
set_option maxRecDepth 524288 in
private def p18440 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11be2b4846e88db15a423642bd8ac20af2298c5650a6113d62b384f48aaf158c2ab44f38ace13ca278c56709e102de06180b68aab158c2aa45538ac6154a2a8c5630aa1153e2b1854e8a5f1594297452d8aca14b2308c24f07ed16de32985b68bb308441e186110bb1173e2e782108bb708442ed85d8971702cc01d4b89855a09325c3c303158f0d0c317c267042f2ca416d412187be2b1c317411d823a085c090466d84f22bca227c41d089d16ee33685ba970b0c045b44b7d8b5203325bbc41f15d12d6e29a84690f212356004803891a315942b18b5a919f159c2b18b7c919b233c46888cd11aa2ddc29a8790970702cc0494b818aca158c1b2847b0a212dfe19a81a516092df623f8b7b82f613625bcc00d00c52dde23488ce96eb13842634b738aca158c1af85108c9318c43244b4791622b9e450830311291ece20f8ae68b530f7c3d985a890bf2dcc5a3885e96e70d1c1a1885c95c315a42b287910ffe13ec3e5461b866a0b6a281c41d0a3e2b842818b1f0c351ff6323862e8fd7107429a85048cbf10c43f5456d88420d2413345058a0a15b432f47db868e2da23aec5690ace1f6c3fe83f50eb92db65b684dc90b315a42b3856510b12dc6002887a96df02cc0354b6d82d22bb25b5c30316d32c3416d476b916208b410d8229044621ec3b58b2c889f14d42274b6781660102316c65d0c59188631083de90b320043af83f50fb91e2e27f873c8d3f09e442c469784a208d2225c77309f61e2a224c44b08921e42346c6970d3e00c43464b65805a00bc39047df88422b7a3bfc7eb0ad215943ef84450efe10cc3f0406f817a014c0c6806e892f125c25383e6814f0f5c1e681df014d2d8e1d4855685970b2c1c183dc88d715842354b618aca067424f84f096bf03140534b5d88fe0ba22c2c3c30b0a02c25adc47b0a252b4623e8ad0963b2c7413845878c26161a430c12b058201123e8c4730ea30fa41f3473d8bd62c743ca4713861e0192367c73d0e261c0403e86ce8e7b1d4439e80790fa1212e4118861012e212a42bc4771591169e42b88b50356221a2bdc57b0b4d1d4603d80770ea121fe43f88ed02da22da3c8c8150ac615a4111822d020a1e4407d886696b3159c2b1817908fe13625abc477095d165632985948ba7174c10847958f2a1faa5aac0bf00de01245a9c5950ca6160a2e3c66d0b8d16862d0809e96a30644273806f0cae165e3098596969f223444a8251114d2d362b48563022e118a2c2c5a30c1115de2bb85848b4719b42d146458cba19125a4c1ab15d912c62b385650ac611cc26b84d909620c040b4815116070b5c581813c9007159c2b1831309ad08fe11f82368f2b15a42b2856316921e544014b4b918e09e44714795886a1e525a4c5690ac610c421b8790967f08e459f80ce8fdf15a42b380f5081916262bd85888fd717ac2b185690fd615943f784330f091dae0c0816d0ed52bc62ee82388c2f185c1ef463587be2bc413146338aee18ca2f5c22d044603f225cc6350bd512ce25c83e3096516e62bd85b8968f0d2446c4b45817e01ba330c6630cc1193e17b86030c9d2d0e5a182388ad70f7c2b58616968717945a0c5b301a12cfe2d885e38c0e178a2ccc57b0b311ed611a85dd87be17743d9c65b0c2d1dae2b185690f6615943da822d044610cc080876a967b120c0db814e96770f8c0a74b39836e022a59bc0b301192b9613d8ae48db70c3c12641d383a6072c0e386da83a71b4c0e986fe966b0f0c2a1866b0c11206606281d903ee08ba40bc817103208ba238c56908e117462e88210966711a42264b3196620842328c42907cd18462bd86148aeb15d432845a187861684331860a8c07198c30145798af218441e14b318b9e19ae336866a965f17ec2cec6470b3921d60d58a3490e7102427a41dd90e621d4117416183ba0582596c887110a08ba43dc87910f608ba595c48307cd2ca62f885fa964f152426f45cb8cda172a592c42307cd151e2ad8546814315741bf821101421744591c6630b412c862b0846b042218cc31a85d4963f191c32f45ff88fe0f9a2b8c5ff092a15c431f46298cb618a230cc61907bd1fde2b485650ac61fdc22387f4821304244184b1d87b20f441474acf88fa2b3a2f4c6070bd116d61488ae88ae715cc2da4b1b861e01aa58cc475095d2c26211861d8ad2158c23045f18c8e17c22e0cb090b8117f61778b0e8b6715cc2d9456f87be18742b785fd05b222bc177888c8ad715ac2d480d0962f0bbc16c8b1584722c4e56985f88b17196c2c54083812e020a588c6070bfd2c3658683de961f0f7c16c8b0d8c3a2c2e31885fc961315bc583c61d15c12c1616d8141160717fc30385c2960303ac0674aff82da2bb61ef8aed02812bf604b805a95f718741ef4af981a216f457bc65b0b512bd657683de95e7106c56f4af1958e17c2577c3df027e2bb630e8aeb8c621702574cadb04cd2b9e1ef82930c3e17cc1334ae584ca2b5656a82348be7181c2f94ae38c362b8620b83de95bf2b6c1324add8ad6177411b4adb8ada17c256cc27915af099411c8ad58bda2b4e32d85dc95a3159c2b1830d09ad2b3e2b385630622135a566c0fb04fa025c01345e78cba179a2b6c56d1597186c1ef4ac9861e0ba2563c6470c352b1616d88a095870a4c13342bd857a04a41f9846a95830f641ea824504b9) (ReplayFast.packedGroup 6 0x159c2b182eb05be221c26b87e3097a08e4463409f8ad2159c1ec83d105161f9a042c1d10f0615a42b38437010a17ac3c6408583a21e0c3c884f909ee0f441e482230436021403a836d037e2b82042c78303a210643c88085073e027c3c888231179027e13c8283103902160e880af04620c8415d85230ab218240428b23013d08c64048279101502be34f885c813f0f4427b83c9049e1e0c3c881d109f2148c29280af06ce147c1f685670aca027c13c881b11c211dc25788870495027e1e883c906ce1e442b485670aca158c45e88c504fa11dc257809f110e135c38584bd169502be2b4870d013e0a0c13e88bc810b074429183210ab20aec2eb85a30af2147c3c1879109f213dc2b483d1079210e4118836715c202145a5874b0a6e02ba118c1d10f061e4427c856904620214043874b03ea02ba118c1d10a3e1e0c3c884f909f613dc2b485670aca2b845a584bd0f920b8444384af0f8a08c446244398cae19d43c884f707a20f2425d84e7041206140c58547088210e41b3847d0ca110e62b4822904462b843d887a70286057a0e8c4190f061e4427b85690ace15942ac83d10792200419087ed06ce1ffc3c5839710be185c3e980750c5210e421d82bb06ea074438a80850af61d4a0e8c0bd03a2008c2d0457b817607d4057857b07851fb63c1824f0832185c314843917a60fb440d827d102d1e0e3f683ef086610c42b383d907a208b411180fd050a1e0a1c8c3910491130e29a84c28fdb226c1f785670aca0f641e88c4d086a0a143f64c4f86862282626c42118962f2e5e5843e989709e44464c498c2a185a623c159019d31161ec83d504b9221e1e883c905ba0d9a258c5670aca11cc25782eb114212c444342338bba08ca621c4e111c10486090844e9883108431a4c3f800a225260ccc19115523462b48563045a086c08d811905521182430c2230436234443081b8987b13842614b7389022dca61dc3d104460d845af808c98730f541e882ff05c930de2b485630546118261ac00b007521f607280eb01be21f2619c2ef05a930c620f8c2f84f618d2616c6610c1130ae20588a69853177411b4c2786860b6a612c34316d1308e222879e9843131460fc64915f52bd657a813c983b0c4c1264c1b8626092a00bc0170491042611682290446086c084887a983322d429a88b0982f23c429a88ec96e3018401f48cb845a08a4111821b16e22252411c4f915d1206e46e88cb04a222f240bc22d0452088c10d88231036094440b4c1584a21ed2609c45f0aad083e060860d0c1615dc2ca8047041e2d12608c38106d9303e604803704dd3036098846e9817047408f812d01c1302610180b6980f11a45e5843c980b12041b182e6980713841fc4c018526098a5ffc3b305612ff6127824a97f714ac33085d097ab09e45ea4bf982d203825fbc36317912fd61b18be090432f445da429b8a36144c1c2829a903f208440f822e97e711d4255851897e30bbc24a4bef82da04f2248c4e109212fb618a8064826704cc2374295852a098a598cb310a892fae2f8826497470d1456583df0be22c445d14b6396c6184a5f4c30104992f9e16b8be5849e0c041254be3972a099a1acc30f0db6092c162824b1792095c1ac4be1861e2f225efc48105ce0b941828358853707842984197832e13c212ac29b04aa09225eec1a515fd2f6e00289fe97b309e45ebcacb07be17c42f18bd584ca0cd417382eb04712f4e187824a97a30a4436d4bcf84f22e6a5e6c05116890d661a7835907b92f2e3148616979312041744b9b87be178c5da829117352f1e2118580978b0a4c31a4bc3858e11ba5e0c117177f03d406f4bbd88d20fea2c0c4750ea1145e2c085e48a2b145c1f28514977709641244bb98b4a08425dbc25904952ed613c86349767103c20581a117630cac2784baf82aa04f25d6c16901ca03825d5c4e10925197632e83de836b09e41a28ade836706cc0da4391852218d20dac1b5045d078e1c881e316bd2ea6163813508e12e9e13c82f104712e9607280cc9747184c1338b6386022d8a594c3450492092c148830104ce2ca43094ba181ca037a5cfcb110b612e7608b80de97370924127823497330ab41244af982a62be25cbc2f302ae2c0a5cac29104912e4e08b8b6697230bc431e4af995f204f25c7c17701c52b5656a8262971b15e433a4b81849e09225b1c29104992d4613c823890e70a441314663890606dc0a6465d96220b5a32dcb0d0c25191e59482648c7b2c5416b463b84fa098a318c483029d18ae0a880d08c270d1416d46078abe2d42050c0bd014101be18f806e8b9b159c43944eb8abe13aa274c55f09d1027e05e809e8a87156c2a145458ab615122a0c55b0a81010e060804289cf157c273404981820122022c0c1008901b605f806c8a57157429545a58c2616922e2c5cd0b89164e2e685928b0317342c0459f8c0e167a2c8c6070b2115fe303857e8c0b198c30246258c6218f22c7c6310b1d188e323862a8afb191c2be461f8cba189230ac65b0c75183e32d862287bf187c1ef43c38c2a0f0a306c60f0785182e30683c28c13182c1e145d78c120f0a108c5d7042117562ea8210815f02ec05740478182011a058c0bb016121862138b808fef158c5b14653818221820b0c19902c1112622487f6814b0314052404f8192013a051c0c50145)) (q (ReplayFast.packedGroup 6 0x3541e883c907d20a143f48b4b097a1fec29b8ac104f2216446043c98ad2159413f87e90aca159c2b488010e7a09a41f58b4b082612f412287fa84ff09a4130c3d907a20a2a118c0d50ad2159c118827f07d508c645583f9046214dc076843b115508c63c883e90a6e0f6413483d1050a03b406a88ab082e15a42b383c9182e08c413484170a6a13e45a5826087931e441f483d904d20f44142856907922b441b384ad118223c413c84f90fc912b61e8826907922b441b383e30ac6159c26b879107b20a1420b8569095a13e4118c8c904621682256c5690fe209143ae443b8ac615941f183e10a220cd45bb4281866a0982076c281189603b2140c8ab0522035420b8249049e177411a888c84ff096420940f98aea182a076c8ab0522035413485690aca202c436857b0e7a11141cf875f0492093c45e80ed04b22372076c5690aca0f6413483d1050a1fa413f82810ace20040c7841707da03b41f580f905d612b411b87a90bbe032c311843a81f3121c2b285670ad2200439e85590ff212cc18e81510af20f0c32b84e70a7e15ac07c85da8af722ac13483d907a20a142bd84450cbd15ee134886d117a22ac20b85690ace15ec47083eb0826093c3da84370c42185c2d98ad301a2123c11b457b915609a445e83d907a20a1414884170ad2159c1f488dd0af610dc2d0c75b0fce0fd43da457b84d222f443680d51156105c2b385650c2e15ac569815109660bac5c0823681ab09a4455857b01aa226a2bdc223045a03f413483d907920ac42b4856507a215ec3c487f5086a0a143f0457b844608b407e826907b20f2415888ab07a2168421b857a8b43088c11680fd04d20f641e482b1115615a41e88787086215ee142877e84cf2f4413344c3983e130a2b7caeb027914de134889a84c32b6c130426987c215a42b18269186e118425fc2a907222252134c269115512c61f980cc84d30b54134444d8e7a15a42b28c230f3909a639e8269097e14dc20b83e10962239c234843d04ea21bc13782911596185c3fe8af7089a0334083887c896309a425884bf0a6e105c11682290446086c1f488bf11d2147c21f8283103d14de3118ae2897f12fc29b84b1082e15bc27c8bca8adf0f8c2b18567170a135a29bc3e30ac6159c25f84d70602105c1f0827504e20cd45b444bf896212fc39e8535118e0a0c41244bf897e14d439e44bf882e185c603862911da10fc1f4851f11e912c62b1856507c60f842588511116912c6258833504d2228420b88b10a4a0fa445384690f22186457d861f16160b6c18084bf15cd149620b856e897f092c25e861089630cd420b826907c6159c2b184d7060212c45b488ea89630f8c1f088610ace158c5bd443986c209c21fcc3e908d2229a16ecc190e7909a61f0826907b20f44147826e84d310e41f083f904d20b7458e42698446086c1f08b7303760f8c2b48565045a0b9c1b082690b4e03f416a87750ede10c43bc443987c60ba41b083c9043610e425882a5049602dc007806489630f8c17284ad07d2121c17485630ace135c134836107c22dcc2b4822d0452088c10d8c45037e03f40a685a7096203dc0c082d50ece1dd43b6875507e621fa258cc45044608b407e83d1014a0f842b483c90962303c03580db05aa1d5436987750eda0fcc42544b1844608b407e856701be003416a87950eca1b4c3b886ab0eee1db405e8051063212f4303443987c630e21fcc43902a20c3c188830105220f845b983e30ad2158c111821b07f20fa425682e706c206fc59d817711a2118c466886705aa03442d585e7169e090a21cc3e116e60f8c111821b029a052c0df806118750fe6114822302cd0f5629485d88723000c41840af913602141f683d907aa0f441168223015e0a14446825d04f203f43be40af87da0f641ea825d015d0b7e46784b0815f226c04283d907a20a1444682790ad215943eb84330fb1027e181865c810b15a42b183d9079202bc042809f084611841598b4d1195027e057809f07b20f2415888ab07da206c06a85690ace11a43f940d585262252042c085116902be1278085015e08c4472841b072102be05784230c3a0a4444d841b176a2232057c0af11360b7c127824905222ed446140af813e093c16f80d5015e22c216fc41b082e237a06ac22d0452088c10d8469172a2b2c30c87fd0c3e19141258b3307f20c0408380e5098e037c06a887a815f11ec401409f87de027c1f6822d045203dc1fa8569044603f416a8756813f02bc1f7809f05be037c111822d01fa1e441cb83210ad215942ac83d100122d7c16a86950f1e1d8c35686d901820afc091837703e606440ea85d885bf0fbc1fa8223045a03f40578791013e0e5c19080850ad215942ac83d907a20a2c16a878f0eae1ab43c0837701b602fc15d85790ed219d40f784bf0a8502be057800d01c10b5643380fb102902be12780af00be092a057c3ed169d027e05781d1013d08c6472827911910746625889a815f106c44d409f95be0f641e88285010a23941f7824f07da15a42b385650fca2bec585881b117a092c180809f11b2120456882dd095e310c471409f8ace159416a8c3305d62c6447040858ad2159c2b283d907a20f2427b87830f2210640e884f90a3e021404f82850fca0d9c0578adf16ae2382057c56907b20f44142861715a60f243f283670f22) (ReplayFast.packedGroup 6 0x986130873a8c23088411580fc8c0f0cb40b245ed849209341278301097d17ae2f5898105e227e22f5c2ef05e625f22f4c1af02990c7618e848909cd17362a98bc70aad06760ce84a509e917260bf844c858b092c162824c885b10b424a42c384e20b0c139405b80b601ec09f45b5876e154a1fec2ef1755070e1618481038612045e483fd05cd16ae17882d88b53105c30b45a7884a09ca2d2c0fb0199168607b801a8af7105c60345738192030c01d425d87ae03241ed80c704ba006a2b4c0c901860a9401d4567906e0d8441445658186031c38945638a3e2f2a2accb450b2a174a29fc1d50a550b2623c814a806b0b2401a41998332064c070453b868e0b6a081c0b31706022c1c38b5e81ff03fc10f81028a73107c600453782560b04235452583220c940368b53008d0f3e1e7825c8a2700ac0f880b08a07064427344dd868e0b62196c32d064e092a25fc2d7162608da25ec201075e13542ab44b9854a09ba257c17d01c511b62c985e4870b0b1c236412f870a14ba01ac12f006a013a102c205065112b628a851b08ea14c224cc249049a06161d28184892311a421e448d84f608d2232c51f0929118e616852a88c30d0c16c438f871e2d7a229c38d16bd113608b80e288930c4c033428d85860ad2144c28d079e0a22194c3b31825067e0cf8062830b0ca40c2443b85ea08da13fc0c3018e09fa206c1bb0115102e24282e4859f0b3c23643fd864e0eb40b243dd88c611945d480de87830d7c1384391890605321acc4d1032d0cce19584f285bf0ef41df83c109f607ac5fd42dd862211f417242cb834217320c5c18b0916139a117c3af040213542a9422d88a611ba114c47108de088e2978423043b1604298421b866613d20e8c49903c20f9c211852e83870e0c1c482e6810b02141ac41c1810a2f7a0d9c0850365061604282ca82e3021440c4165810a0f720b1c085045d03660e08213038503560b2821d02c5021604280d9084e035419a8b1c81ab0364042842716e622840b880d5168e225416d8b0b15f6105c4558b0905520e4206ac0d901aa11d4042842716e622840e885251155035606a808501b2109c2b285630446086c288851306ca06e206ac08501b2109c06a8b2a82e3021406c842701aa11ec1f340d9810a03641f28171186e12fc30e41718e7a22d420c8b0d05ba036460c847f08e622d40b8851f117213e427d84190ace158c16d830116d905c60c2830102e222d43c582dd08322da20c2c0d9183211fc0b88473115e22d43c588ab05ba10642b485670aca158c11682290446086c26e8169030a229c23488010c420f7c2e28b11165a04f424682d8830b159c06a8569081a00442054171916a22ac29d85390446086c06c8c1908fe06ec2b48565045a1f4c22384450f321efc08d811f01a600a401b873b02fe15942b387d509761ebc0c28171016216942e442dd8e7a0364450847d18310b56134874e84c301e437f41098f321e6c27c879681b3036413080d507cd036645a80d9021213e439e4109916a03643c58441010a15a42b2822d0452088c10d873d18320b5422384490fa606ec5ac887b02120a9461f42d588821cf460c80d50ad2159c2b2822d04360b7408d879f08d20b5461542dd88821cf416e8c1885ab158c2b384d7088208b411482230436046c43d82d5000a091444a42dd916a03643c5841901aa15a42b385650ac6088c10d84d916b205a40dd87990fa6036c234840d15da22da16ac4490899036622082dd01b222d420c85670ac608b411482230436135c5ac830110f6001444a8ad116d2228206cc441116a159c2b18223043606ec16a851f0e7a306426b84d90a06169c18088b50832021431083df0ae617a458880d915c20d8456240d982d20c0439e80d50ad2159c11682290446086c2348447088a229c206840b01ca093c06c824310f6225406d824508990b5622088b501aa0b5460c88b10ed62d6c3f788a685ab22bc06a8acf05bd09860428425115507460428425186d02160e8808511690746130822d044604140e882d50ad21e0439e889b083618d41488445161222aa1fcc2f3161d0fae1d181f516690f66177863c87a3055c57a43218e061d0c03b87ba84670d8c04640cb8d661c7403d871a815f03941fe40858ace15a406a808508160964057408581960c8445380d5010a226c21085670aca22bc23b84af111a0bac13c8232819702bc1908ad1114e0354042889b0842147c45884e10c322bec30f862507fa12442b38565045a088c07e886701961e4a190c3211136312c3ef4321989e226a133cacb0be2099a140c3010b6a0932057cc3f01aa02bc4538281043608a4111822d10f50a0606a87ee84d31f3c03b871081ab09a444d881504fa0f842b1856901aa118414883e306421594288841b05010c86625832111690f2631485ec8643158c1f0856901aa11841488c4084ff05dc031425381f62df206ac26901aa226a118c761088e1e020c7c5a9019d035643382d50836185c57b8ba501a903b61a282d881ab15a42b388ab01da11a406a8413114d035607688ab08d2035412c88a681db08c407680d5047609a41f185690ace15942b188010fea1d7c0c783c90976135c12284130fba216419088dd09d2195425c825304fe1fa2129c2bb04f2094a1e4c3d904d215942b4823101da1fd42b388010e7a))) (q (q (ReplayFast.packedGroup 6 0x1754386812b0ab1042e093855881630f4c11080c502121c44297853108ea030c36381e9041e0f6c115870f03220c9409284710e1a0a5c28380b1038a1bac25483e6816303140648685058204ac19281910abe121c06186c7079602e410c85db0b9e084432c85bb0b0e13ac28183f109761b442ab8321016200ac01686e706521c12058c4410186031436380b90162042c37782fd0dcd0c8606280c90d0a030c36380ab008d0bf6113822b01b603da14bc0c504560f6c0848711041e1c3c0c88325024a11c438683d3044214bc29884750a36108c099c8a908d22292092c0c50e1e157c1e982210a5e14c424380c30d8e07a4064868501720f6c11583ed178e13ac23786590e1a04ac2ed81c701fa1b5a086c3cb0432141c3e885cc8213030c06286c703d20324342820f07b614740e581090e1e064419282fd0a2a0c841f6810d024a048c09586d70dce1c3422b8132821b147428a83250322157406280c90d0a030c36383cb017208642ed85cf0cb217dc31c85bb09d212ec2ab8441080a2c84386845508ae1c1437383a1005a0a5c002810c8643031411583db08e21c34061843106420c761ed83d3051d0bf62ae80c501921a1406186c700860f2c05c83db0456086417e85530d9e0e8c18e83ed08e21c34095846916610c7606180c50d8e0e8c2ae80c90d0a02e418e870d02560b042ed85d90cb2149c275431d8186031436383a30aba032434280b907b608ac23784410a8a19c433a86770aea176c27581230a4e1b9c2bc845905721c1217ec55d018a03243428043018602e41ed84bb05fa0fb4274864d0cb219ac2ed8125024604ac36b86e70e1a04cc22b84410a821b3a17ec4bb0086157406280c90d0a0f5c06180b907b60f4c115847111de1c34234812b07e210cc2ed86d10dae19dc32c854109ce0c740c586cf090e1c1c375816105fa083623f814f09aa2d72084c1cb0aba147406180c50d8e07a40648685041e010c1eb822701720f6c11581090a2a1b3c106847109e613d4477870d0976121c234812b0a8219bc33b86610bb614ac0c4837b0dd61294383420d818a083438684330c221b5a106c0c9018e05be2ea84030035042628e83d70796089c10c81090aae154c278842308ea1462084c0c3018e05ba021c3cb0186086406384f70086154c084816f899e1334034410980860f4c11084f70a5e030c062810902de01f403d84fd0d9905be27b83cb0432154c25d8555019203141ce816f0672083403c868105820ae437d84550de50ce60d3832503220f4c11084f70a5e09842ae83410672032405c80c507b608ac07c857907da195c23884e70a42176418b80790d0204ac37d43178192030c344812b0e6d05be1e9822109ee14bc13081a7079608642aa855309760c5c0b7439d8186031439c80790df9098606180c504c10c5e06480c5041a01e40f886810dc20b0422b86fa841b0324061868905820ae439b84550e5d069e06180c5018e1a8c03c86a682df08241068341067202e419285790cae05ba084c4f707960864021855309760f4c110852f0192030c05c83db0456031c08484710896069c39a86990f9e1abc3e687cb0aba07540c8832502560c5c2c485990bb602a40d4c653012e2d120d3c0c9018602e40d381a9041e01dc3a6874f0d1e0e743a5444b819202e406280c70df21c4438786850d4a1c340d381a9073b15740c883250256176c18bc65902df147c273410989ee0f2c10c80430aa612ec2aa83d3044214bc06180c507da04240d581a703520c5c0b7870f00ee1d320b7c20f0976032405c80c50abe064419284e90c9a195432c85c70c66176c22580f909f201dc1d0839d0d0a1c14384816f0246117c26a86de89f3110406480c30d1e14dc091874b08ae1c82225c4410192030c20280770d1e14dc15c874b08aa1d12202c44101920314342853705721c3422a8704862f0f4c11084f70a5e030c06282d50a461c4216ac07706fe1d3a107c0c3018a031c35480770d4903e62af8191064a03e427441098882032406180b9018a031c39a86990f9e1be435787cd0aba0dfc0c8832509d2195432b86330a6e1f2c22a87bd07420ae42bc404387a6088427b852f0192030c05c80c507b608ac06386cf0ab60b5427c87350d321f3c37c86af07460dfc27f8317024a04ac093812308961f2c3ac8109026611c4202840708b21f343db87bd064a0afc016860d041e15dc04b8042862f031437c83d3044213dc29787cf06fe07540618735074607d406386af01921a642ad80b907b608ac18b85db0cee19642a384bb0c3a1f2c23883ed0c521f3420187b7057e0c8c2ec462987a6088427b852f0f9e031c35783250a3e13aa30ec0b90bb618e406386af01921a641eb8227058214dc2ec83ed064a13cc3e6431781861cd41d181f5018e1abc06486990ab60f5c11380b9031a060c0c881890eb21eb43e687a10baa1f2c160861d09e6067425d84d10f86151c3e38317171918761f6840908d61edc31b83230af117561ed822b080a11c227fc3d3044213dc29780c3018a1b3c16a84f90df21f3c0ea8735074607d406486990ab60f6c115844108de1f2c223812b0582042406386af01921a640618735017208ac10c811b023e00a405887ad01b61d640c684fb808e15dc2ea40b183062ee405842d58186031427f84fb05a913e606180c509f2) (ReplayFast.packedGroup 6 0xe640d3804307ae089c05c822107a611042a286730cea18cc23583ed015614bc13083770af20c941ce80a909e902ae11083d3084612b2054c4870cde198433a80b9018a0ddc2958579039e0c7c37484a50de9027606180c5008e1b3c2ad8077019201bc03c8399034e010c1ed822b018e11bc238844107da026c2a282610ce219d433b83770aea02740b7839c813b032406286810172064419284eb0af214a415c85db0de6048c22c86e0808f01dc06480c500de01e4340839900860f5c11380c301720f6c11580470df611bc238833908aa114404d86e10de600fc04e8261024600ac15c883d0aba15245e3883b09e220e41ce84e309ca0f52023c06f0186031c02380ab01520e72055c0c9018a01e434086e1058215841cc81a701720c9405585d70b46144a055c0c504420f4c1bb86ff016214ba023c07700de01e41e580c50432011c2ab8555097602ac1ce80ad06ee1bfc058c507013902b603781a7064a064406480c500f21a04160812b0ac201dc1cc80b904420f4c11585d90af2195c27384870a6203f40e940ab8186031c054c37b024a01a2023c0c9018a01e434082c10ac20e640d380b908ba117c379802d013a011c1ce81250dee0c6c2c24047864a011a04ec0c504420f4c1bb83730dfe1bd404cc4970a61011e06480c50d020b04095856101720f0c2c4804680ef0324062806f00f21a040d380c3041607d405481f103da1b3c37086ed06720dec37d839d05821492037c0c3018a01dc39a80990f9601bc0fa81f10d9e0ce43cb406f818a01dc37c80c30e6a0f6c11580990f9611bc238809b04d207541bf8441018e1abc03787cd064a064405880c90d32010c05c809d0d9e0e8c2a286750cee15e42ed82b902461ef422c8796813b0f6c115846f01921a64061873501720ce422a87970f7a048c1d082b90bb1026e11083d30445026606380770d5e01bc3e68325032202c406286f901921a640618735017204ac16080ab0136026404e8b548157031c35780c90d32030c39a80a90a49026e05582c102561764108809b0b2e2d12055c12b015a02ac10885870b2e06a2037c0b100ee031c35780c50df2032434c80c30e6a010c1eb8227017208841e981cd00de06340c181890eb21eb43d085d506f61f2c36782c10746041429884f1059609a425d87b706fe0c8c1f54105818e1abc06286f901861cd405c8487094a127c3e1826906fa0c7c23140b180ee030c39a8043018a08841ed83d3045615842ad855d101a1f2c36782690a0e0874238406f80ee08240e680b1018e1abc06286f901921a64061873500860f5c11380b904420f4c11582110ba2165c08586610f6e07243ac806f0f86042429884f504d2100c3e58433020a1dca0e4c077041207340588043039108260618735018a07d40f686cf06f61eb20e6c0c500ee1be4061873504420f4c0e681d50f42101413441c9818e1abc06286f901921a64061873507ae02e410885d10b2e198408587b7059604243e1831f00a5042e2cb858706460a5a084c487093a09a41bf852a8163032434c812702561d642ea87ca80ef010c06480c30172031410780b100ee0724347810907720efc1de831f06360c8c19287470e921cfc3a6810b024a1b3c104822d0bb6049c095871905fa1d2a116c3d7018606340c487190e4a1294165420987ae089c06186770cd2150c25d84f1090e12741a0412587ae0f2c1138219099a13cc2e684f08217030c06281e503d61ca41bd86ce8213030c058807701921a3c0e4820f0086089c05c80c50442042438c8127031a0824367822d0e961584160810b03ca1ca41bd874d07e204945aa804900a2160c392857509d6121c0b3412581860314110822b003a0c82085c18d024e08440858587024908b606480c30d1e02e41ed822b08de115419c8745007e1c8415c8b6503ce201427d4209841e063406480c300ee1a3c09381c901720f6c115855b03d6042c2ed8211012e19dc2c3804907760b042a2874b088211ba084c0c3016201dc064868f041e010c05c80c504420f4c084822d0412060c0c881890e521d3439285d50e960b041bd86cf073e12ec26887490736150c33a857905aa101624f8530873f030c062807706f61b3c064868f058207241eb822701722d84279819705aa1d3c28a83ed090e23dc29586650cce18cc2bc853d0a6d0dee1eb83cb044e086426784f30b9a065a116c0b100ee030c02180c5045a079c0f281eb0e421ca436780db06f60e7c22e84050796089c10c85530302120c28c44058a9222ca1cfc22b0432046a1bdc0db044e08841e9822b0a5e14c408680f686730f6c115845708dd08b6058807702120324061868f008602e4062822107b60f4c1158339024604ac390874b045a11bc17e844108b2115c39f87450d9e12b415f839f0a5e151416a8b8c868314ac3a74339816201dc06183410e4a083c064868f017204240e485d30b2a08442c382970e7e0bf43a5822107a60ce429884ab00a61d1a1a0c0b9016201dc08481c90ba616545e6820e80a7014c5a24339816201dc06180c5044208ac3a7832988660c8607e80ca85fb0f6c115840708e10a5e15f81e9968a049604b80488213030c2b0855f0e9617543a640b1841e032406180b9018a08841e986c70d0a07a408487110a6202c424f849d0dd61c1c0e2818900aa0c7c403810b0da2)) (q (ReplayFast.packedGroup 6 0xddc0e580530d9e14540f588f30862111423486bf0d8223bc02a831b06460c9436286bd0d9613c41ff84cb050a09ac1f340558186031c06286a107ae02e42eb85d90cd6060c0c885430d721b2c25d819680a70314037804500fa030c03d83d3044214c436680470d920f2c1ed82190aae155423d8519084e10c414586be80a3031406180c70d420c6c19286c5024a1b2a014c049018a01bc022807d0192030c03d867d008e1b24160812b0ac2031c35080430172121c01486cd06ee072c29586670af20c7c18d83250d861b1436584a5024a1adc367818905bd00a62438049018a01bc022807d0192030c03d867d008e1b241608561018e1a8405c8029093e12ac36586c303220c941b9860b0aea13ac1f6813280530f4c110852f00920314037804500fa0324061807b0cfa011c364812b0ac2031c350804301720f6c11582190d6e07140c480510d9e12b40f584270422176c2c386770a8a111c35a811f0052194c14581010d7e00840654051818a030c35b83d3044214bc23a80c90cfa0b0406386a1079602e410c85570a0e12ec1f3849709361b0c365837300aa03e4234884c809301bc022807d018a030c03d80c70d420f2c11083d304320e4c1cb833f067a0e5436286cf0d8201242ab855509aa134c05686b9084e0f9c28c8531094e12a436186b70292015409d884480930314037804500f601f4061822107a601240e581c50d9a1adc29884a903a10126022806f00fa01ec06180c5072e1b3c1ca86c108be1ad40f3845b0882031c35083930d8a04943658191019219f402386c9058204ac02180b916420fbc35e8245013208bc46980e3000a2202023c06f008a01ec03e80c3018a0f6c115846f008e0e5c1ca86cf08aa1b02023c06f008a01f403d8049008e030c06283db045611bc238809b0d9a072c1bb855d0192031c02180b90af2199c295805100a61b2c2ea801a80a7121c06180c507ae0f4c24482ff0d85014624380c3018a0f6c115846f08e2026c3668227044201e4365848b02ce1ada024c0c3018e03143508323064a1af403c86ca808f0114061806f00fa01ec06283db045611bc238809b0d9a072c2ae8441019219f406386a1008602e41dd82b9057e1b0435e805308b201e436786b50d9607ac09181911661011603780430192030c05c80c504420f6c1e9822b034e011c35d8689014201241ce8191008a0eec16082b90e6e1cbc237805308b208a422086cf0e3e09840f9812303aa2cc2022c06f034e01241ce83250322028406180c5008e1aec1bc80c90d12010c05c83db0456011436783970af20f0c33a805108de11042a2820b0139014603781a700920e7419280b90186031402386bb06f2028402286cf072e02c2022c0a100de069c024839d064a030c06280470d760de405c805107861624064868901fa1cbc08283390e3e048c0178077008904160618047014201bc0d38049073a0c9406286bb06f202e402880b18786064406480b10d1103f6050806f034e01241ce83250186031402386bb06f202e402883c303220324344805301630c5c04ec5990b1207a2028c06f00920e7406180c5008e1aec1bc81a704420f4c1158393067e0cf41ca87330e5e014c39b809d00a2116c05880990a5e0ca413040998a920262058c0c3048a0a8c39583ef11b502661eb83cb04420f4c18a84810a3202641734051864a030c06286bb079608841e982190aae155425d84d3015a109c28c83e70a6212a424384a70e46140c39880510c9d02b61e583db05620c3446b409d808e030c03783950e5e014c18b83930e66069c024839d064a06440648689018a1aec1e5822107b60f4c10c83ed013a155c2aa84bb09a613a432b810b0e5609145ff84270fa214c428c409d808e030c39b806f018a026c13084330c22032a029c3db0456115423740498142030c023806f018a0274024805307260e5c39981250d9d028606180470086031411083db07a608ac2b0855b0aba203439b86cf0e7611c408685308093030c02380c50d7601bc0d383d7044e0c7c18d83230e621ccc39581250d9e01e418b8077009213cc27a819d09a21274391872704c2073c028818903de0282024c079062e030c39b809d01921a24115821907da102438b818d0092160c2c385b70c6e03bc23580d30882111c08d871e80ef030c0648689018a1aec1ed83d3003e01da03cc3db045601e204ec0c301921a241ed822b05820afc39b872b00f3100c238405380de030c06280470d760de40648689034e02e41ed822b0af20f0c33385890b32014c39b84710baa100c38b872b024e063414b405380de030c06280470d760de40d3804304420f6c1e98053090e14c4130843100ef0a3c39640538186031435d822107a614fc39d8531093a127c39887230312014a023c06f034e032406180b9018a08841e9807907321a0402386cf0ab6027437d82c1015a14bc29884ad090e109c03b839d093a127c37a86e906e60c7c02a86091092180c1a282f680ef03140378079013a1bec1cc80c3008e1b3c2ad83d3044202b429884870a5e12b421381a703220c940588077026502c606480c50d021bec16080b907b60f4c1f684eb0cae15e41ba82850de102b6062806f00f2027437d82610866184436940a98cae13aa03bc0c9018a01bc03c8681013a1bec160812b0186011c367855b00ee) (ReplayFast.packedGroup 6 0x1be177806e88972cbc041444585e209bc1398275066a1112223c0011261111658a85aa886b0da401443bf82a604f42e283be86370c6c09e443394ee1074539443194ca108453b442f94de1074534420f85de083a216c155081110ae0a983bf0b66171415f828181ae04f20dec34305023092086c21907a608840de810c8307060c0664413875e15520f2c1e5057d10260e68620880f0a94126418994de11d4535406f82aa01bc0e683010311101657d86490091100e17885ec87ff13b426b43fb89062c921fac2ad17750f560fd8556876b0a0c11c406980d201f41ea8c1d076a3022085c42502150fc60d589ee87df054425b43eb868a106c56c43d5983a01a401b807c878f0c4c5c443c58b660efa1e1c097063d0f0607582be83df05d40f74223850603ec111406982fe0c4c60d80e1003201a21dfc2f1071108a60ac82f504f608a21dec2f5131d0dc620d837085570aac14e81648777106c5e7432982a60ca21b9c15306e50ee60a9841706510dbe1a2836e874709ec11c436f883e0e8a14bc36f052d0e8e1d08b1116c62ba21d0c41f07bd0e7e1b28270873b03ec1418097004e08e21cdc41b13190e6620b8992826304c45db401797120ab408b844d173a005c5b8439784b22ca21cacb110c95065e2b48196871318042f2820e86df0bc4108418d85e206341b741058472041416c418d849e06321bfc1ab14c50df620b828301f6301a1bdca1907d228720cbc4b9054a065a076c41b01d90de617982d881db09e4076433986722b321bbca3d07d229021b9c41b0653188457a85b306510b2e165862086e3105c534436f85e230a21acc0bd017e015a1a0c23d04690cfe1a283df15d22c4419ec2410c2503b61a2864705de03b2114c22915f90ce62bf85b086532eb415f4323883609e460a41d185ea0742013c517004d0c8607d8b40863f0a0c07d80268637162c2de42df85062bc215ec2f105bd03be15e80ef0b7218e218bc99106130a0c34b42fd82aa054c4ca42f781f6241a16fc2ef13290b5617a8c28859716cc15f414985ea05640a442c186ca09ca15fc153019d0ae620c8b48852f054c0e7428b882e293a0cac0e3032a037a0b0c2ef02aa0582037c2ef00dd088e1ef8acb0c2e178c3118af7044608d20c1c18308790a160bf80e084d70bc40a98b3e84d3054c57a4127868a106c13c8127174d09865cf8c4684af106c310422f8c4208b62d98c46845311b411c4223896210f210ec25115ee2b4c30780cd0d2e10d41fd421b874e3042098cbbb01ea037c07080b10261085e2d882118bc62c44107cbe7046d07de1878bb6831f106c4a141838c4616b20b7c0eb031d05860b78161030507ce0fb81f28417076405242098b66041c5d080ce83eb105c13c8bc4833f05d40cf80e083e707e407141f1878a0f1c17f41ef81e603820f6c16903d703d407041e9882e0f7a098c2450262091420982c708b211ba0f3c0cf03cb15bc2d741318262104a0e6c5b30b8a07320e5cb5104f217940e58b3e83ab05540e641d386022eda0e5c5c50395074657b8ad30c2a033c11b83f50925073e2d885c3039b072c067406f82aa0b5c03785f915ee2b4c06884370471072e0728bf9027907260bc814a838b106c2ee8ba6836b05dc0a5418d831a092a0d4c2570612092a0d3c5b1019d068e1c0838904e1067618382e4832f126413940f986be03e40e18272831317940c4418d860219720c5c41b036906265fe8236830b096460d414982de05240c1c2390bca17842d98625085a03420a4c42f085603440a4849482df2bec3108af10c4a16cc24a843701a10586217842b01a22fc40a4c6250b5d04ee1288c288267106420d896c82570d0c2108ad8824f2fac2ef412586861084587412382d214cc26f412183560d1c582410d86d600a2085c2a304920934137818504e5042620c894e820b0cd413a82708203107426140fd890a0ba207cc427078103de23d8b2680f307ec03c40cb840e16d205cc1a3043502c61958358815b12140a740ab890a0532050c003126d02760eb816681370dc41e2836e81330444071407d82fe038a03dc47f02f6052a03cc50d00ef0ea42aa406f82aa15c416b406d8186031c0324055883a0482029c47d06220ba2028c2a90b4d012629a84c88053030c062808f00522152023c21704c901161a18ade808710642b1402987ae089c06480c30172031411083d3018e010c037804500fa01ec350867d008e1b242b0812b05820124014844100a21b3c05581eb0a5e1514366866f0ce619ac1bb81cb0cc218cc2eb852b08d60c9424383ed09ea1b2a028c02908820124062806f008a01f406480c300f619f402386c90582158405c822107a6014402985370c6e15e41bb83730d9a1b0c29785310a0e125a029c06f008a01f403d80510052012406280c9018619f402386c9058204ac2b080c70d42010c1eb8227017208841e9822b07da014c25d85490a5e1b341bb81cb086618243058579019619842ba852b090e13d4365819107e2062c10886b10d6e07940b086b902f203da029c3ed00a2031406480c30cfa0b042b080c70d420f5c11384f30d96064406280c3018e1a8405c83db07a601b42ca860b06ea0a3c35f402980920314037804500fa0324061807b0cfa011c36482c10256158406386a100860f5c113822107b60f4c01485310d9a)))) (q (q (q (ReplayFast.packedGroup 6 0x5161a18ae8826f106420d8a6e8237001408cc001128104362138196803b007415b410b803a0aaa07cc01d01f1036e00e810a819300740e14085803a0212063c01d0381031600e81b2818700740b240af803a058a041c17f01c2136c20081a109420cbc27a406d8c96189c270806d0886300c1fb80e5049e0384125816906022dd2036c4e10c96189c61e84c5060205a412580e1049e02ba023c4210686011a01fc17b026d00be0fe803e805b0a4c2b6402b884a17fa014c421158d008e0aa81e68043106c31d401f85e212fa00ec8130056007c01483d707960324061822107a608ac10c80c7003a019403182d103720db413f8021028a15cc01c82050236108c1c88511062a134c24b82fe803b20bc06380c30056019400f80230456086413f811907a60f6c14386110796031400e82b3056a159412280db005a02341f4802f10b6212445d88d710d600c6178839c805f1034445402b803e00a410c82210186031404681bf084e0c74138401f8192030c1158219004609fc018806d004609fc041401d8192030c062801f0d1a00ac3b0801d0dc500ae015802f0e8100c601183cb018603141e9803106d22ce41b3408390f2000441740318432089c110802304fe08ac43d85650869008e44280230aca00c4448406d80760c6c01c40318046159403680c90186031c1518063010600c401c40838186031c011806302d201b42b2825d01ca0432036c34b00461594061822b0432031c03682a300c60c0404182b101ea037c0ee8865076a047c0a98bc7000620d441983590395077609c823281070d7c1b0816905a6032406380f503ba006c2df85c3049e179c2cf8003010615cc148824281070cd42b3880f104e020c41e43b58006209a1a5c1390442086401481b905a3030c062808c821b000c08641e582a60792086c827105604340f242a3804604e411380c30432031c0368063062206020eec13d02820694014835f03ba054c42781ab107d07761138221045608640ee81ab10a1043641381531055036e11380c90456031c2d0403181b60972011c023047600c406180c700c605fc011800510f100c61eb83cb0186031c5f640239122227c06180c700c6019418081690272043401882d10052008c19a842705b618042e2813d0696210c178844502a60a8c43884170cb90d2e423815310d10b4609c8221043206e2086c0c3018a022c5bf808c80630f2c086402d8796030c06283d30aca00b404682d1164a0d9a016c36d07f60d2a011c3cb018603141e9802901160da2010c0c3018e0ed200fc0c90186114c00f802100461a1c01886908043032406180c50cfe00c433e401f81860314010802d003e1aca229c4b7003e114a25bc0c9018a1a4c0118682876b05ec031423386da08cc1da445381860314372802b0d8110d60028890881b227c42a80ed11590db61e5822107a608641b643b5879608841e9821903760d9c01443918192030c156803a86970f2c11083d304320d2a119c0c3018a088410c823308190db60df836d00510d6641c82f5104d0d2e0dc843486370aa408d42b18796032406183db007200ec08b82b085a30f2c06180c507a60da41b3850f01150b3613d8ad6851f0ea407e42138a5a14c41a7838b09a504b6070812d01c5082e078810f01bd07fe2ab87f7075e03f20fcc4231785057e0fe81f9042a084c0b3815f036311e40a7414383fe019a052c1b10721023e30486050695021e166828e810311dc25b404f85a2013a012c02500ff227402cc05910820bc44444061871a028a02cc8411112204402c858f0bc20ed2012c061004a220c420815310c501860b480251106210418d8358804b01fc24280bf017a02ec040802505ca134c02f8351010e138a012c84100fe05441ac8081102216342be80bd018201841b0889704fa0092043c1df16bd0186040807f028603f4030808f03be114a040c84100fe05441ac858d0b3a02fc05e80bb10a6020419a80fd09a6018402f86a103be029203fc0bd017602ac0d2808710a601fc2cd858b09aa082c1c384d689ab210424284e500c21352272c841090a02fc05e80bb0d42017c26ac2e505d60162043c0ab010e139404484d489cb02fc05e80bb01fa017c271c0610d41021e05584850bd2021c22984d289af0e3426942fb85f6133a26ac0bf017a030405d86a1000e19f208ac115095d0ade30382b689a712141734459858e1164606419b862205ec035417382e6066c03144d1890a052a09bc47f029d02961c680a4809f04dc02744cf88ee0b9a132c27b04c9133603980668997106428044c38756019225dc00312750ef617783bc897303ec06840f9884e03e20e4c47d039112c620d8bd4895b096420844a9884e1602253c1cd0711041630085e5020912961528248893f001450a449d800a275a19fc41f067d126e18184be893318042f282ef02090e7e213839e8583109c16041ad8b9606b202cc0bd00b108fe178823e80b302fc02c412b85e204aa24ac96f083e25b2249c27b15bd020e0d5808289171094237423f8c2e1974569823e8913298c20e8a5c890f0c0c29d8421161911ee505841d140d11c620f8421153d11b61d7854e88d7000449e4463961a16aa22fc41f147d1176000894488b70bac57e4457883e29ca22ac001126d081e103855688a310840de43ef85d60fba202c41d0809) (ReplayFast.packedGroup 6 0x60c04881c7084e065c0e441c7800a02440e3836505820e7c064845c838f060c0488001126a24cc1af8be0812300140488275038e0b0415289e0838f071c0488275084e26cc4d882a5088a25d213ac4550123024413a829586ca0e7c059825c84eb001404881c7084e065c4dd4091800a024418e411985e2054c5a1409181220a541cf8275023200044938b9104d60c040758bb7128d0a560e384468123071c223809108d507e64f081db81b627a20e3c005038e109c0cb818313c1071e22a8183800a076c08681c703f203ac000893f021a036c47d8283030507e60868427000223ec4a38581176e252c180893f05060f620c1c8fb030625220edc1c7148e2434018898a830703ec23484170305071e07c8a59021a11720d6c1c7035906d60bb814a834f0ca44bb40bf817e07e2041c9b9034e020c4de841b047e25da0d3c9bb034e26e2098c0f5177e04c412c8bbb07d211642074083937e076c0da83110105076e4de81db052a273c4ea83bb0646274a05dc48302ee02ea14ac9b9137a076c1d489bd052a0ed41ef85e304122f4c23b824f138a10ec4bb42958902076c4de89b904120ea20edc1db137102ae0d2862b01550156149805483b70f6c0ed81b5138e26f41da89c913760f7c13c86190be618b414a83e312622f044e143e38526041e083844e87b707dc4df43d782a2051a1eac0f50959076e0ed89be858705dc0f541db937226f420d81da84e30bbc1a1842108c217e4161827087a70a4c0a2417382e6059a060c47f01810f3e0a9813c80ef11f4188807705d1030601f817b018103ce18880f286170a4c18543cb828a0a445f48c26878b10841e241d395f62c2c0e98c26878b0c0c61243bd84f62bc21dbc42110410ed621089c8850f0c3c14343b384f62f5a0dac9b9136a069c0da43b18a3a0fba1d7c2eb066a134a085c10b04950ea64e0832313750906240820883b712045ec41a7877626f20bcc47f02f2052a0cdc2ef02aa08440d340fd82a60bc4581408388fa0b740bf80830482137c1f383a90a16304207bc50b03b503ce07e840b00f205ec0cd80f701e50a1e23b828710ad042e085824885471214104c30f0545015620e8055041218821d5c17f03d50e9e1498c2e860b075c0dd410b860a042a1c8c3b30a9d06d600289ba816f02dc03240bb836a02ec31840f381e630421bfc39108710a9e0d5813e85330a6415342e3946e0dfc4dd41f185d20b8c23b81f087230f94173438f95ee16921c3c46f081d0e160758358820f041c5df43258bea0c9211ac28304690d5e07d891084030d5c100438394aa21d44dc4027804e08d20fdc1fb12050e0647d80fb126d0de6006806685eb0eb401d419985ea0662109c2ef093507ee00088f883c31084487414f8906053c28c8515084612f2052c21303c20292048c1b70cc60e7c1b281fb01210dbe18187da86db083c1ef436b878a0afa051c0a3070e0bea192c5e50961052e192814a81e303c406f436989c230820a6c483029e14640a681e1032602ba153c2a701850d660b681e4859f0b3c1c28248869b0dbc527426184c20de21a5c18f17450d061f48130865f106c5d1432d8002256a100c34d018501de27681db09b6080403b43258176053a18ec001127d0c6e0bf806a808b1084022430b88422e1a0edc47307fd04be0ed812e860f11f41554207876e081a012c025111d0abe0bb8066853f00ec157829e85ff00144f041ad835a173a14fc29f018508361d783d4839300144e9415d882e124203cc17b007e0c4403c815c81bb07240bc80dc82bb121426f415b82b6057405741ff86c6301433181b7167a12ac5f985150402108c10681fe85e709f42bd420f8bc62c44107424188fa0ba2116c34708961372112c27b068218d2077c3f301dd072e1288bbc8387072c0e18a74825f142409741fb83be0e3a09ac48502ee04d20ccc159175603ac1168640826b052c06ec0bb0159030626d84d903f6104a05dc1d703e604b405d40bf844a2ec41f08143026a104205ecc49175502ee0cc80ae80b7054c02d405d87c20f9425a405987c6136c251814a8067092c00c80e0804b222402c889d018200140018877105a00940f588a304a200cc12080b300ba018a019c02505e607ac11d80c10482017403180bb0066002406e40bb817e02f406086790cf60f3c051405d818202ec007805d000e1a2a120c06b00ce003c00680070d3a037412080370d350bce18384cc85a32cdc5c181d916bd051621081448587093c1778adc856f044c25742b394ae29644dd8a5f01da291a158c3ab05620dac04d8037070609ba158c3ab18110aae18682a385d20a1e172824d058a0e9c1c0832d018509fe2a783a9075e0b8a138c5fb0be22f8a12ec093011a07641c7424584f62b52119c42708ea0f9a101c4af02fa080c031422b88422a12041c3e30622020c16e42278832088a110c311061e2aba10dc3a70569086605f83250af108164f080fb1219077618584c310ad068e20f80fb04fa11a40c1414387c22eca00ec2c3061e036c15282a105c6068c00e40b7828602da0e5c3bd14960bcc4c441c3857a29420e0c9a702a62a4a0dcc9af01f624020d9c0b300c902260cd8311007e022407e41a18db62b24187808503520e9c0b282c506a2030a079c3ab076203f2078c0f101e602ba0b2c2e504360ba20b1c3270629)) (q (ReplayFast.packedGroup 6 0x59c10a81be81e30904078825f0266208449f416f884229520b5c42114f5058620f84211501056621089ee8223097c088414f883e1084506411188421252078c00100cd02be057811101e1019e1518066816f0cc405b40cb84f62e6a033c24100ce02e44108a3481731084522406780ce02e452a8421050e277c2168a508173019c14383b70172178c5428bd3049e10ec4cc40b98b8616c44f781d51509019e120830700ce28cc1db8a2880cf056403384211455019e0a786210b8a05640fb828713b2288451380d509c20c3c0aa8baf02d22c6c03380cb01721eac26087a482b320842108a1e825305640e840ef825203ba00ec01d0db503ce2af821881130224079414f83ee0c3c126824b0522093c53d8a4d08420914489413f8842107c518412786a20bea074c27b182902fe01389e4810b0e54309407f93be009e03f8091004e299c002813f004f00140428241004e262a042c027010a263a052c313017e306a025c04b0071009e07580270122054c15f83850b6216440528127000a08845fb80e90105049e052808501222992074c24114c20b7422d890c814b009c0758126804f0014013824102c2009c51b82a3121a01fc05280910106262c52d80eb06721692013c0e902d60584042809114e629645cc82ad029e03a45cc824f010a263c4888097149609ec1ab802682d7060c0c5816b048224720b5c16102d605ba0c5c18302de058415180eb034624320c1c16f02c203ac04281a3122105be0b0841f010a01fc5388a5b09020c3c56482e5066a0bac48982cd14990586042809114ca28e41518a56824f106c1654085810a049c4854085800a0584093816f010a03ac1b588fc82df049c486416180fe244c093c005024e04fc074809102c2291c0b78a4f17320ab406b81c9010505be093816b81d6068a0b0c127021604fa0a7c0d7010504fe03f8a5b07762932093c005024e03ac04280e9012204fc0a1ca57078e29b41ac898c827f049c0488a4906fa29a2093c07f0122299a042c08500fe02445248a4d01d6095c2d985a5121502fe00781b2810b021404880bf038a28e205fc2f1038a03a4048890f017e0e740414085810a2622085c41b04450216042898711fa03a4048810b017e020a085c27b068a2bca042c091131901fe074808500fe040e602836301cf2cdc1c682d081af02cc61a40c9800a291a03fc00500fe03a40648a4b14b20fd45dd8291027d032603f80c901d2021406b88fd1212047420f890d07ea245206bc0d7146a291c1fa8bbb04b22edc52782910602107c31780b318360cd40498bdd14a5035e13d80d705e208e42ef85e50be217140738153050209aa073ca3707ea2eec22f887281af262c1fa8bbb13260a44618407f8192021404884f700ea01fc5248a3914ca2264073898c819303a404280bf836e198c059810303be2ce2042c005019203a404280d707ea2eec12c8bb7017e292a063c155019d02fe14e848102160c34063834f05f60e2c09380bf0285049e288820d0a31035e523808581ae049c0428bbb052203a41fa80c9027f115c6178910824f024406480d7024e020c486814f04f6025c1148a5f0146081407f82890da9049e0648a5881af03240488a65010a295a064c0050192024404180e901ae2f1c1fa82d30565035e06b8127069a291a093c345024e107c2fe839714bd049e53e8b1704f6245206bc47501ae062c52340d7872e10543a840c9800a02445248091121e049c0488083027e058409c818304220e242e185930192066c06b8bae82c30584556413f88ea1d4420a811d131904f6181865a824f0244041813d027e02440418127000a0704523413f8122020c09e80911492024404182f1073a243a09ec98d027a0fa44c482bd07d504f64c6898707f6264c20f8005072e262a067c621019e2bd208ec1530596035c57a40e98002079c074893f000a02440e38083023a25045fa8944823b047447d894704f603ac135892681d3000449f80e9000a2504042894481d3047400289410856249a067c5b301ae033a073c15305e2023c2d885c3057e034407480e70279023e2f18b11047208dc16b808f05b104f609e813f02d606b2047c39306ea0c6415d808e829f262c4c784810341047608e846b0122071c041866302a200040c7816f128d053617883a2823b11ac0f38005023a108c04881c7010606dc33184830ea2053208ec0050002034c04881c70106047459e894112922eec5db83ad097a24fc15a828d070203fc13c82c704621e120a6c29b0a9a152c3318b3d0326108c0db8167043e05341aa814f03520954061414f9316297c0a48a46814b2fdc1b181ff036e02940a741e7812200044a141c7800a00040e3848101220b040f3895712522544155815312ba05b409e85bd03422bdc1e0895a83cf0b0413a8001038e079c120848112a624ac4b18153064909d600081c7012209d2160c0010582071a192cb010b660c92160c2a3128109d624081a11281079e000809112c2000404881c709020aac4b5892d12b209d44aa815302da079c57a80eb082a25943a8814912d109d615181c683930cbc52341c7800a1174048800112862504048834a8383106c1cb418385e20bbc4d340c9934e070457e409181f203240488427000224e40cb8bda8193060c1b282c1073e03240e382a50122001452c418381f2) (ReplayFast.packedGroup 6 0x90c16d8049096604bc0f1808a8093024c0248251152d00d61a98bbf01ea017414c803504b6028202ecb8b010e09ba024c2fd15e9001e059808d06a60d7419a8441082a0f841368b671716044c087800b009a0024003848b0186103c03e80e10366029c193832b0c320f7c0b4830100ba191458882db012602fc024892304462af206fc3df0cba2c44178853b133100ee01d82b104e502fe54c89ab07a22afa049c99f15160f44552403d807a002406f408d812602fc0464125812605c404640a7814e0c1404540e78882039a08fc17701662de4070411d82ee2e3c60581f302be051a083c479036903ce0cb83e50369039e06a80cf13ca105c4ef818d12f502c60d08bb7095202c40f540d58082003c4f040cf80822782063c2a508050286039801a812b0d243d9407585de0b7a030c3a506ce0f3418a404193d2025402080f913c607d44ef4041812a010409a849c8083010403a8095093a018405489ec80c3278c14989ef13be241413d8539182a17bc06389e68083028424e809513de277406789af01b206ac05489ed0a6a24144bd8097008201841c88701014627ac06a81570f4501863e086f300c209fa020c9af120a02544bd809713de27b429a807513be0a4411e80410226154438080a305aa27aa020c041007a081c00587b881a70be40ce40cf86c20302063c62d020d03065c18b37017f07640f981ba816b039c17340a9862205fc1bc8284814b0d84059825d01ce0dfa04ec2eb066a133a04ac9e9012a279204dc15b059101ae059806a812b105c4ef823f12f501ae031806b00e6001c17a831480fb05fc03e8285012a04b400682030166047a04ac17f16f20a1203fc303009101e6060807b007e13bc276809c80eb27bc20e89e880b30c440bd805880af1214188807905d1004612f8139002100a600a8029147100be20d83bc805300541dd8a34802b00444f18011002a00bc014805700ea29b40c28a6680eb009c075836b11fe089c4d44057804e05b402b8075176e0efc18089a9080a26941fa8001125901d60b683bf1345015e1c2898c805300445244015802200545248a1513c60a5c4c64015805e00460148011002a01d402b8421036e09ec03f816b176e0c045c8899880ff056421080eb06d6266202bc3df0be6015c08e82f1024a27ba02bc99911fa0d0c1324029801e004400a89110862032a00ac07500220054041841b001e02fc01380d307be178c0008029014a0704180865d05e225ea014c1fb029a2492008c09b00ea02d40088185014a0cb2008c07f02de026c05a807f00ea004401489fb03a627da014c011149a2edc5dd8301052200a43178aab1242268419a8337067605b40a98b9700022fbc581895f0b7e170c1768b370c8a16442f98095098e098c02b819104ee03cc05440b580fe026c03a80c70022000405a40c780ea026c03f816f15f62c2c00883ed037e309c000830113be034c08e81c1125102d660e80a5052205144af407f80fe01d204dc015137101d61dd8074808b09ec022407594220eec03a401d857a0072023c34304f62b945f2804680eb106c0c940658652262200ccc1b050a05fc00c8448802b019400a8a3880e30bc40d5822c80df06ac2824065816a01c404d807100ea005452489e3002a019420a8a1507ce01bc20c818880e302d400a806500e2009c09f8a6f068e118c4c6407580ea033c00a89e30137009c09b4075816a033c06380cf002a01d411d8a6b07d2299c07580010286250a03ac01500ca009c03a80d9018e009c03a800f013629a45358a6f07d206ac1a38a67059e11a43e540cf802a033c50a80b500ca04fc14b839a827f005452440cf80e202d600a89e280e3005450a806786522632032c015005f003c532401d85fa129a00ac32f07760046525800f8546004400e8307061e003c0e08065137a00741838241002a003c008830f17122edc032802f00ce01c454a89f315262a440cc899a80e301c45048ab5156e2aec0aa841d019d01c6038814f016a10745588385134902d64d48385156501c60b6816715fd0056032801d061e0c1c00781c10029019e5178a23027e06ac0c18aee80cb0c3c203801c805f2a8c5128aa1151227d41c2899c80230a8c00e8241061e2e240088064802b090423b885705ca05946088247016a077458d8071002a00bc0c04065803a0c3c183806701a607045c4824100ca272c2388a8f0692099a032c01d061e0c1c03380d300ca070605981b316de01c4003818103fa00e2032c01d061e2e241838067048201920dfc9a115562a9c1c289fa80cb05841c18aff14a500460b08820801f0c3c125824d003a004400780df006e01920dbc1e1123506b613d8af1075e2b7a0d4c0fb13ad053e0a7847a827f04fc0d441838306276a0d4ca2d083a28ba0b3c1ab02cd05ae0b58a66834705644f141a186820f520cdc37d1231064e4ef8989065228d20b3cab907a226a2078c2fd081102de236828f0a9d007615180f1003a036c51c801d01b603c44a1801d016e03c406d89e2816f007407880b701b6059a05bc0b7003a13dc14380f101b629ac0aa8137081102de078801d01b60904537401d803a0c3c0c9401d861e08241628bd30db60f94150801d06c202dc100419384120b1436d819303e20ad20c9c2e1049a0b1410d418b82a60a9a0c1c1531309059e0008a148267))) (q (q (ReplayFast.packedGroup 6 0x1be23b83e907ce105401b847707d20f9c20a800d03da0ae2030c28b0325004606a8007800e02ec0088007021a00a200bc0fb0b4a08d4533843d01ca093c1f48467081d004600380bb00c2005c0088a5914ca045c5258323177e29c2034c15d079214e2030c017002229641b88a7314ca292c1d38910802f005c0088061146e01a451c406b84a62422034cb9d146a0c8c07a8a3c80c71ecc51f4061802e28dc00b80111472008651f829303d217cc010890880bb01044f84049885a297a00bc0170092012e5ce80e5089a05a44f081e5131501260088371002e01244f04039840a0bcc4864017802e004400380390b9211340b48423022e00f4041804b068a2efc1ee853300ba19b4529405d86060214264404b973a039422681690846045c5df83dd0a6629b45248a670606087432184c8807b02cc08b88d5173900e60088007007200f4041804b068a1ecc3368a4e80970dc453486190c3e292414283ab01ca072c533403d86e20f7c588817f01660c6c09683010c3600f201cc01106e2005c01c80830096185c57b890f01f603440a9898c80970d145b587b314fd00e60088371000e012c1ef85f30bc600e448a8a4f004208f4246403995860cd405980390079012e5368a49013e0bc44c6403d8166012c5c14017808211340b480070846045c00889e30836005c1ee85330a922bec4f686490606132200bcbc10081004600b8a3b006a005c0088035006329cc1dc898e803f264c1be8990802f005c003801f146e109c5238061006a29744868a5f06fa12a452d401f807a007c00b8987121200c451a403d802e00d4003803d00b901860aa81cd093100f6145803d07310176194861701e22b4c47e898909520c5a00fc01f000e0a544db401f800e007c00b404b833e031200fc295137200f44bb4017806a010401a80e71401004e53087eb14b9004602089fe801302e451c40078026263c00380170012004c21989e5171e05dc15b810f01c2026c072822f14e90026009898f000e005c009800914e6039c4df8a77147617040c54009800e004c51d801100122992009c007002e004c079804b0106017400f898c80bb001c00980f30096020c00b801f085e29bc1a383f9020e29aa025c11f0025007e0b08ba28027001c0148007002601a40038013032e105400b801f132e25dc4c98987133214d41a3806e803f0a94124824f080e0c040cb8415003e064a009c00700130a9406b8248800f002452c8009000e295c4c58a630256291a004c0070012004c0bc808300962794532898f14ee28ec0c585c30be600b42e48a72809700240038013010605e402585c900ba0d1c01d80610f66264a030c0610b86062c1d08a3e80c317cc588833d0ad90176537833f1501012e2e480408027002400380130862020c4f28a65131e29dc04a8a73089a05dc03940138012001c009808300ba1134030804b132e2a1c210832902ee290a030ca6d14de04dc1b7405d80ba058409e8a7f07a62a1a02eca6d14de10bc1b7404b82ee0c0c30986010b8a05a42438999079e2912009c009008226bc4f689ef089a0c0c0b4812102ee2772004c0090b9201f2004c06b0026001c00480c1066a01845b78169009610cc4c782691475012e02e804b1326266418589968097012c03183cf0b862c4461385ab0606294a031ca3f0616290a025ca87148a012c52a405d94da263451c8a4900970c0c07e403b885e26341948a388073043c02540138082001c2e48009822e06545ce844d041602cc092803900c2004c0d94007806a001c0678489001205e44c58329146d001e0048179006a01040388035008200240bc8007007628fc4c98087065100ee0bc803b083a2bec01b8b0b068e137429d8301038611cc02e89870b5628d202ecafb15d606ac0a081230a0900ee4cc83b9148900de0d389b6801b26641948a448013001c0048a59006a297401a848914c626ec4c58a610a6a0d1c28283f9034a0b8c52f81770361002601a800914e600d4004804100ba29c4525837d1221002601a80070012021c53f800d013e0bc4554836f13a100364d6836f12f1002602e80350082002453c819b14a50026003807f02ee052c07180e107ca0024006803b006e018a03fc417013e0c0c0c980df05e225da02ec03500ba001c5df81130aa207ac0bb80ff040a03641718a610ef6297429a8a6280bb001c16180350082017401a80718866022a02ec03500e2021c01a804100ba2a7c54e836f139901c601a804100e210745228999007a2952038c03500fe271c5218997150e294c038891880ff186432281eb02d2010403f8193148a00f44cc408b931e01ce1948a3a800f001c0bc806b82ee01aa005c0fb11f9001e01a80070016297202eca4f007a264a005c07d000e0104005805d00e5021e20c8a8080bb29cc035816900b901ce54f891f151a089c54d405d94fe293c18180fd132500f60a982f10652073420a8104806b0aa408b803c8017017410580f5016600d404683e104da2e2c005804d070d01761548b9280930ca44c54007809202cc046833506a6001c14c807303660c04220848916d22962003c0b3011a0d4c003805c806b02cc01a808c800f001c073404981ce1104059808d000e01f4035816902ea05f401a835306ba0cd4059841700ba0a4414c861907be01cc05385e7162206cc18081630666) (ReplayFast.packedGroup 6 0x12ec5088051055200ec50b835f007100ee20a8445130500e620c8a1e806f106c50a4033882e286a018c00713ad00b64f0802714c5007607d801c80570f7c2f18224804700b4011800514ae0f7c58880011282014419a8a470b56262a011c02d05fe009c0028a5714b200ac02c8023023500b617f802d004e0324002890d008a298a016c25f000a022452c4025849e08d2011c07b007e008c0eb8132804701ec01f80b303ae05ca010c12708ee02d4059835b01a6030c026829e802f0fa400b401f95e2027456f401d84fa01a200dc091010500360068010801300240084007800e004200ac9370002275c008c011003a007c4f24011803a24dc0018023003600740088015034604540bb8021025a0c0404d85eb0cb9008608a8177055e04b4019809b0041008e001801b088200740fc4021940a27f44bf8a0306860fe200ec01d003f04d4008401d803e2514001801f14b200440838015003e008c218801d14ea04c453886170252263a00fc01f00220054010801d004a00b40248179025624ba016c3c5129d009601080231285007e01089410022008400a801f129e0074011894304e200e200fc0230042005400f801d0022250c0de836d00790086001802d00420074008801b017605e40188a6102ee045404c809b04e20092016c021004600440bc8a6c8043000c0088023003600540168a5714c605dc08a80990686038404d80e50042297a016c011003a008c00d8015006e00ec0418107008e09c4107802d0c7e05dc08a81ef015e0ff40d783d6808f08ac5428047122d00ee076810704562e8a01bc011003a008c00d8177022a0264070809b01ca29ac177898d042e311a011c023128a008c00d800301b62962011c01d0022006c0118037007501260bc8972807b041c4b8403b807605e44a6403b8072084c128817703d6251a01cc177022a026404d894a806f000c011403182f22a1a016c2c314f500960bc8a828047006c00e801102ee045404c80e10136039406d8a5f084a12642d98c4713150086130898a803b24fc0018a4714960074228801b01b6292200ec01514a9006e08e8010802b02ec008c011002a24da00cc41b13c5004600a893d0022005408480188023005449e801500220084011801d01f2063c4a1832300362f1c4a340238042005400880f9127e250c0fa89488043005449e8015003a25141c088fb05060464493401f8222125420e8966803b005449f401b885a252a00cc329124d005e21283e6802b000c008c01113c2004407381db0051004600a8a37002a243400881eb02d2005407d8af91315004600a8a5b0022291c113890c802300540088a62802b006c00a8029146a006451e4015802a005c00dcbb7068203d40f5825900be006c027840e802f036c0078011002e10cc194898e802f036c0088017149e0a5c4c94017802e0a5c47e8017052e036c00f401794aa10740324011802228dc00889dd005228d400b8a4104660ddc00cc0db00e628fa00bca35003a02c406d8a3f147a005c00c8a42803b003c1078a3a802f01b41ef40118022278400a80e703f10046008801514ae0dcc4c54011802203e44c58a47121a054c449802504be13dc52c82f1039e164457e808e8023004406d800f084e263c4c4801d0b02007c47e401181b6003c03082970061003600480a9000d002e2e48009800e003c0048a37001200444ee89090016045c5df8a35021628f2005c011004200260058007001e012c005800700121204008800f14ba243420f83b3148d002e008800d022e11345ce816901ca106c00b81e50c4216cc005401788362efc4f3890501d2277a006c0090022001c006841b090224541d98a4e801b097c003810301060104240841f0f662bec19a858f15d60b9c175805b002d00260068007001e28dc008825f001a002401b8023173a039403540238022097c00680090046020c1ef85f3148a00b451f4037801a277201ac00f146d008e0608335001a018c008400d801a2e74072844d02d2008c008825f007a020c09b81e515da06ac4cc401793120e9c47e400d8022001c007800d002e297401c8a5a802f0034008802302c2064c194832313210036003801102c2008c007801700920584194800d05fa264c02a89968047004420d825f000e003c067844d02d200f404183f115d9005e008825f000e11dc1f483e7178210a2008c011006a28e400b8b9d01ca11340b480110046004401a89e2802f001c0088035001e005c4c68149149100d600380f9000e003c01a803700ba01c45658b1f148a290c51f851f0a6a140405283830292261a01bc035000e003c0678155006a01c42044011802229ac0038035001e00dc5208035000e03e40388329132900de0208a02802f01044fe40118076005c00880371471005e00880371492019c2268b9d02d203940f2839b002d019e008803706e2004401b8a49002f001c0078a570c4216cc1ef85e31596188c48782830612005a01dc01113c600de07c80068023004401a8a39006e004401a813700cd00de008803513c50046008803b00de00440308071006e28fc51e807386fa2422038c417010d00de03880370c4217142d98329001a06ac0a0816901c20394005c00b019901c6052800680df001c23b83e907ce10a4003801100c211dc1f483e7082a029403789b707be15fc4c383c31211)) (q (ReplayFast.packedGroup 5 0xc5094009806e002c00180088017001400440039422000c4834009801602a40058009026a002e0078a5d005a284c27b89e1001629842d4800d15ee00d4242801102d2101418082e9066a081405580128023002c0078a1313c200b427b8a61001a00d452e8059163e16a457b8535015a13440d281510026132c19a84d305d6021c068843700bd002e00580570069002e00789e1005a297416e800b160e0bac52f86250109002e0298311001601dc07b87d08017002c007890d001e002c5238a5d14b60df44f0400d801e298402889e08017010400a800b0036004400680dd0042293c529805d14aa242c07c801d149100865278a531312242c00e80fb01fe292407c80a5016e29544dc80a30a6a025c36e401b800a284200cc0eb071e00fa00aca4d0017000c0058005120d002e0068003000a04d4483400380060a0c0058015066a013400c849f06c2006c4da4019801a005400c8361000601c403e89e28033000c00580188037006c0dc80431391006603e89ae802b000c00c807d002a278a001c07f0506012414180030a3a0084034804f01f627aa010c00304a20a0c28e8069009e03ec00584770082110401080748007002c01c85f300d6271403d84d30006290203dc33506c2019c535406b84a2002c23b84cf066a019c03583e90102054403d807500960c84010407b87d202040a88441009616cc25c804080eb27044e18017010501ae5338361138101a63118058801700dc0028983012e002c03d831e8017010400589d680bb293429a8a5100d213840b4810109a20c040a8806b0815004e007801314c50146007805d1315000e002808900a2000c50a8019120d000e001893b014a26d403a89828113001450880518272003200ac01500a20102035c2eb00d5008602080210029021e0078a46810b0554232405d82da017203fc2eb00d901f601f8af701f60a0c03680d1091e018202ec15300b901ee2be8058808b0bdc02280d102a6260a03ac04b0b8a03e450f818b13ad00ae50b8a1d05de017a00cc0190055007e00c801e80e7006403a4071803206b2037c019019501b600c82de80d7006405e406980320da2033c01904c9019600c813a80c70064111406180322f2a02fc01915e1017600c8af480b7006457d405980322b2a02ac0190879013e00c843e809b0064249404b80321882011c0190045012600c87b4808f006404f404595ee00fe00c8616807b0bc401dc211007300641ef4033803215aa016c02d1425002e0058135000d002e0058010803300cc01c8091004e006201cc137006601c406d8005083200b2019c033000e00de09a800c806700cc01b80db1426) (ReplayFast.packedGroup 4 0x48007000225ec178800b00060012005c03b00150026001800113c9001e00089de800b000400280308003000c009800b001200540088007001a0004007803d002d003e0018015000e0034000800f128e018c47d400f802a004c00580090022031c4c8806311f9002600180150022001c0068009001d005600a8003000e00340138a5500222924002805b00162c2c1e540158006001c006831d0006001c006890b002a0a945dd80191499005e5dd82a5124d003e014800e802b000c00a4011800600444a289111496004c0058003007e2b4c0378a65004a1292009c003002500560058013800e001400640118006001c000800c801f00140054009801e0bc401d800305e2001c00680270012002c023806514da299c01180788013000c003800d004e0024178802f0256246a007c98d00122622006ca11120e06a4006828300b2012c01980490c4616cc02a80cd030e03ba006c00305060bdc022802b141e11e40018a1700e60a0c1be803300da01841bd83b08017000c52c890d148e262c178806c80130024005897b004e266402c83430be2019c47e400b8006263a004c003000e260a001c00f00060bfc0018005001e291c007890d001201f452f4009801e24341418009003e295a004c477001e2434004801700c6296a001c037001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18440 : (runProg 6 (evenMask 217) (s18440,get4 s18440 0) p18440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h73 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18440 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5869,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1605 96),(R Z7535 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2669,Z3706⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6446,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u54 Z1941 54),(R (R Z7684 u21 21) u85 85),(R u54 Z1941 54),(R u54 Z1941 54)⟩,(R u113 Z2936 113),Z4757⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z6934 u21 21) u70 70) u85 85),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,Z2189,(R Z3127 u57 57),Z5147⟩,⟨⟨Z1408,(R (R Z7212 u74 74) u82 82),Z1408,Z1408⟩,(R u112 Z2375 112),Z3380,Z5477⟩⟩,⟨⟨⟨Z263,(R Z6076 u70 70),Z263,Z263⟩,⟨(R u96 Z1650 96),(R Z7578 u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u49 Z2698 49),Z3774⟩,⟨⟨Z697,(R (R Z6468 u21 21) u85 85),Z697,Z697⟩,⟨Z2014,(R Z7742 u98 98),Z2014,Z2014⟩,Z2986,Z4904⟩,⟨⟨(R Z1200 u85 85),(R (R Z7000 u70 70) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u48 Z2259 48),Z3165,Z5230⟩,⟨⟨(R u96 Z1457 96),(R (R Z7256 u74 74) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2410 48),Z3452,Z5603⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R (R Z6185 u21 21) u74 74) u85 85),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u3 Z1783 3),(R (R Z7640 u21 21) u85 85),(R u3 Z1783 3),(R u3 Z1783 3)⟩,Z2787,Z3849⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6548 u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2050 48),Z3018,Z5065⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7109 u21 21) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2311,Z3233,Z5277⟩,⟨⟨(R Z1517 u85 85),(R (R Z7428 u21 21) u85 85),(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u48 Z2467 48),Z3559,Z5731⟩⟩,⟨⟨⟨(R u75 Z557 75),Z6328,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1892 u33 33),(R (R Z7658 u21 21) u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R Z2834 u115 115),Z3874⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6620,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2121,Z3054,Z5104⟩,⟨⟨(R Z1355 u82 82),Z7137,(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2339,(R u48 (R u32 Z3284 32) 48),Z5422⟩,⟨⟨(R u96 Z1558 96),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2507 113),Z3637,Z5794⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z179 66) 68),(R Z5914 u98 98),(R u68 (R u66 Z179 66) 68),(R u68 (R u66 Z179 66) 68)⟩,⟨(R u32 Z1628 32),(R Z7544 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2674,Z3758⟩,⟨⟨Z660,(R (R (R Z6453 u21 21) u85 85) u98 98),Z660,Z660⟩,⟨(R (R (R Z1973 u70 70) u98 98) u118 118),(R Z7689 u98 98),(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R (R Z1973 u70 70) u98 98) u118 118)⟩,Z2958,Z4773⟩,⟨⟨Z1167,(R (R (R Z6971 u21 21) u70 70) u85 85),Z1167,Z1167⟩,(R u75 Z2224 75),Z3141,Z5178⟩,⟨⟨(R u32 Z1425 32),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2385 112),Z3399,Z5486⟩⟩,⟨⟨⟨Z300,Z6110,Z300,Z300⟩,⟨(R u96 Z1654 96),(R Z7595 u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2731 u85 85) u118 118),Z3810⟩,⟨⟨Z738,(R (R Z6478 u21 21) u85 85),Z738,Z738⟩,⟨Z2019,(R Z7765 u98 98),Z2019,Z2019⟩,Z2990,Z4932⟩,⟨⟨(R u32 Z1219 32),(R (R Z7043 u74 74) u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2273 112),(R u54 Z3176 54),Z5253⟩,⟨⟨Z1482,(R Z7271 u74 74),Z1482,Z1482⟩,(R u112 Z2430 112),Z3488,Z5648⟩⟩,⟨⟨⟨(R Z379 u4 4),(R Z6202 u74 74),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7644 u21 21) u85 85) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2797,Z3855⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6568 u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2065 112),(R (R Z3025 u51 51) u57 57),Z5069⟩,⟨⟨(R Z1302 u81 81),(R (R Z7114 u21 21) u85 85),(R Z1302 u81 81),(R Z1302 u81 81)⟩,Z2315,Z3248,Z5298⟩,⟨⟨(R u32 Z1522 32),(R (R Z7433 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2475 112),Z3578,Z5739⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),(R (R Z6362 u82 82) u98 98),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1899,(R (R Z7663 u21 21) u85 85),Z1899,Z1899⟩,(R u54 Z2841 54),Z3879⟩,⟨⟨Z991,Z6644,Z991,Z991⟩,(R (R Z2135 u73 73) u97 97),Z3077,Z5116⟩,⟨⟨Z1360,Z7149,Z1360,Z1360⟩,Z2343,(R u112 (R u96 Z3310 96) 112),Z5450⟩,⟨⟨(R u32 Z1575 32),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2550 113),Z3649,Z5812⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R (R (R Z6053 u21 21) u70 70) u85 85),(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨(R u32 Z1642 32),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2678 u115 115),Z3762⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6458 u21 21) u85 85),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1977,Z7706,Z1977,Z1977⟩,(R (R Z2968 u50 50) u57 57),Z4799⟩,⟨⟨Z1181,(R (R (R Z6975 u21 21) u70 70) u85 85),Z1181,Z1181⟩,(R u75 Z2231 75),Z3152,Z5185⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2390 112),Z3418,Z5505⟩⟩,⟨⟨⟨Z320,(R (R Z6124 u21 21) u85 85),Z320,Z320⟩,⟨Z1723,Z7629,Z1723,Z1723⟩,(R u54 Z2748 54),Z3823⟩,⟨⟨(R Z749 u11 11),(R (R Z6488 u21 21) u85 85),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z2024,Z7804,Z2024,Z2024⟩,Z2994,Z5057⟩,⟨⟨(R u96 Z1236 96),(R (R Z7070 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2286 112),(R Z3210 u118 118),Z5261⟩,⟨⟨Z1499,(R (R Z7401 u82 82) u98 98),Z1499,Z1499⟩,(R u112 Z2434 112),Z3495,Z5698⟩⟩,⟨⟨⟨Z471,(R Z6294 u82 82),Z471,Z471⟩,⟨Z1821,(R (R (R Z7649 u21 21) u85 85) u98 98),Z1821,Z1821⟩,Z2815,Z3860⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6596,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u112 Z2076 112),Z3035,Z5083⟩,⟨⟨Z1307,(R Z7118 u98 98),Z1307,Z1307⟩,Z2328,Z3259,Z5306⟩,⟨⟨(R u32 Z1533 32),(R Z7449 u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2479 112),Z3615,Z5746⟩⟩,⟨⟨⟨(R u75 (R u68 Z599 68) 75),(R Z6386 u82 82),(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7667 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z2892 u118 118),Z3883⟩,⟨⟨(R u68 Z1021 68),Z6672,(R u68 Z1021 68),(R u68 Z1021 68)⟩,Z2145,Z3101,Z5139⟩,⟨⟨(R Z1385 u11 11),Z7171,(R Z1385 u11 11),(R Z1385 u11 11)⟩,Z2347,Z3326,Z5458⟩,⟨⟨(R u32 Z1580 32),(R Z7513 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2646,Z3665,Z5828⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R (R Z6064 u70 70) u98 98),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1646 96),(R (R Z7572 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u54 (R u49 Z2686 49) 54),Z3767⟩,⟨⟨Z677,(R (R Z6463 u21 21) u85 85),Z677,Z677⟩,⟨Z2007,Z7717,Z2007,Z2007⟩,Z2979,Z4854⟩,⟨⟨(R Z1195 u85 85),(R (R (R Z6980 u21 21) u70 70) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2247 48),Z3156,Z5203⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2405 48),Z3439,Z5540⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6158,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7635 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u54 (R Z2755 u50 50) 54),Z3832⟩,⟨⟨Z777,Z6524,Z777,Z777⟩,⟨(R u48 Z2039 48),Z7816,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2998,Z5061⟩,⟨⟨Z1254,(R Z7088 u82 82),Z1254,Z1254⟩,Z2305,Z3225,Z5265⟩,⟨⟨(R Z1513 u85 85),(R (R (R Z7424 u21 21) u85 85) u98 98),(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u48 Z2457 48),Z3515,Z5716⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),(R Z6312 u98 98),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u68 Z1854 68),(R (R Z7653 u21 21) u85 85),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2823,Z3864⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6604,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z3047 u115 115),Z5098⟩,⟨⟨Z1327,(R Z7129 u98 98),Z1327,Z1327⟩,Z2333,Z3264,Z5368⟩,⟨⟨(R u96 Z1548 96),(R (R Z7491 u82 82) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2484 112),Z3619,Z5759⟩⟩,⟨⟨⟨Z622,(R (R Z6402 u21 21) u85 85),Z622,Z622⟩,⟨(R u54 Z1930 54),(R (R Z7676 u21 21) u85 85),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u113 Z2928 113),Z4733⟩,⟨⟨(R u54 Z1113 54),(R (R Z6887 u70 70) u82 82),(R u54 Z1113 54),(R u54 Z1113 54)⟩,Z2165,Z3108,Z5143⟩,⟨⟨Z1401,(R Z7198 u74 74),Z1401,Z1401⟩,(R u48 Z2352 48),Z3337,Z5462⟩,⟨⟨(R u96 Z1600 96),(R (R Z7528 u82 82) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2650 u50 50) u51 51),Z3697,Z5848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5871,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1606 96),(R Z7536 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2671,Z3708⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6449 u21 21) u85 85),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u54 Z1943 54),(R (R Z7685 u21 21) u85 85),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u113 Z2937 113),Z4760⟩,⟨⟨(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R Z6946 u70 70) u82 82),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1146 u70 70) u82 82) u85 85) u118 118)⟩,Z2203,(R Z3130 u57 57),Z5160⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2376 112),Z3394,Z5478⟩⟩,⟨⟨⟨Z267,(R Z6080 u70 70),Z267,Z267⟩,⟨(R u96 Z1651 96),Z7580,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2718 113),Z3793⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z6469 u21 21) u85 85),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z2015,(R Z7746 u98 98),Z2015,Z2015⟩,Z2987,Z4910⟩,⟨⟨(R u32 Z1209 32),(R Z7020 u70 70),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2260 48),(R u54 Z3166 54),Z5236⟩,⟨⟨(R u96 Z1458 96),(R Z7266 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2411 48),Z3460,Z5607⟩⟩,⟨⟨⟨(R Z375 u4 4),(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7641 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2789,Z3850⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6556 u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2058 112),(R (R Z3020 u51 51) u57 57),Z5066⟩,⟨⟨Z1281,(R (R Z7110 u21 21) u85 85),Z1281,Z1281⟩,Z2312,Z3234,Z5280⟩,⟨⟨(R Z1518 u85 85),(R (R Z7430 u21 21) u85 85),(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u48 Z2471 48),Z3560,Z5733⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7659 u21 21) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z2835 u115 115),Z3875⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6624,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R (R Z2131 u73 73) u97 97),Z3055,Z5106⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z7139,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,Z2340,(R u112 (R u96 Z3300 96) 112),Z5427⟩,⟨⟨(R u96 Z1561 96),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2508 113),Z3639,Z5803⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z180 66) 68),Z5922,(R u68 (R u66 Z180 66) 68),(R u68 (R u66 Z180 66) 68)⟩,⟨(R u32 Z1629 32),(R Z7545 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2675 u115 115),Z3759⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R Z6454 u21 21) u85 85) u98 98),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1974 u70 70) u118 118),(R Z7690 u98 98),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,Z2959,Z4774⟩,⟨⟨(R Z1172 u21 21),(R (R (R (R Z6972 u21 21) u70 70) u85 85) u98 98),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2226,Z3145,Z5179⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2386 112),Z3412,Z5501⟩⟩,⟨⟨⟨Z308,(R Z6114 u82 82),Z308,Z308⟩,⟨(R u96 Z1655 96),(R Z7596 u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u54 Z2742 54),Z3813⟩,⟨⟨Z739,(R (R Z6480 u21 21) u85 85),Z739,Z739⟩,⟨Z2021,(R Z7768 u98 98),Z2021,Z2021⟩,Z2991,Z4955⟩,⟨⟨(R u32 Z1221 32),(R Z7044 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2274 112),Z3181,Z5258⟩,⟨⟨Z1485,(R Z7277 u74 74),Z1485,Z1485⟩,(R u112 Z2431 112),Z3489,Z5651⟩⟩,⟨⟨⟨(R u68 Z385 68),(R Z6212 u74 74),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z7645 u21 21) u85 85) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2807,Z3856⟩,⟨⟨Z894,Z6572,Z894,Z894⟩,(R u112 Z2067 112),Z3028,Z5070⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z7115 u21 21) u85 85),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2319,Z3251,Z5303⟩,⟨⟨(R u32 Z1523 32),(R Z7434 u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2476 112),Z3589,Z5743⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z6370 u82 82),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1900,(R (R Z7664 u21 21) u85 85),Z1900,Z1900⟩,Z2865,Z3880⟩,⟨⟨Z993,Z6652,Z993,Z993⟩,Z2136,Z3078,Z5122⟩,⟨⟨Z1371,Z7150,Z1371,Z1371⟩,Z2344,Z3318,Z5453⟩,⟨⟨(R u32 Z1576 32),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R (R Z2574 u82 82) u98 98) u118 118),Z3656,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R (R (R Z6054 u21 21) u70 70) u85 85),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1643 96),(R (R Z7569 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2679 u115 115),Z3763⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6459 u21 21) u85 85),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1989,Z7709,Z1989,Z1989⟩,(R (R Z2970 u50 50) u57 57),Z4805⟩,⟨⟨Z1191,(R (R (R Z6976 u21 21) u70 70) u85 85),Z1191,Z1191⟩,(R u75 Z2235 75),Z3153,Z5186⟩,⟨⟨(R u96 Z1440 96),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2402 48),Z3420,Z5506⟩⟩,⟨⟨⟨Z334,(R Z6130 u98 98),Z334,Z334⟩,⟨(R (R Z1733 u33 33) u50 50),Z7632,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u54 Z2749 54),Z3829⟩,⟨⟨(R u75 Z761 75),(R (R Z6490 u21 21) u85 85),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z2025,Z7807,Z2025,Z2025⟩,Z2995,Z5058⟩,⟨⟨(R u96 Z1242 96),Z7073,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2287 112),Z3211,Z5262⟩,⟨⟨Z1502,(R Z7402 u82 82),Z1502,Z1502⟩,(R u112 Z2435 112),Z3496,Z5704⟩⟩,⟨⟨⟨Z472,(R (R Z6301 u21 21) u85 85),Z472,Z472⟩,⟨Z1839,(R (R (R Z7650 u21 21) u85 85) u98 98),Z1839,Z1839⟩,Z2817,Z3861⟩,⟨⟨Z936,Z6598,Z936,Z936⟩,Z2083,Z3037,Z5091⟩,⟨⟨Z1315,Z7119,Z1315,Z1315⟩,Z2330,Z3260,Z5308⟩,⟨⟨(R u32 Z1534 32),Z7454,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2480 112),Z3616,Z5748⟩⟩,⟨⟨⟨(R u75 (R u68 Z600 68) 75),(R Z6398 u82 82),(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7669 u21 21) u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u113 Z2921 113),Z3884⟩,⟨⟨(R u68 Z1023 68),Z6698,(R u68 Z1023 68),(R u68 Z1023 68)⟩,Z2146,Z3103,Z5140⟩,⟨⟨(R u75 Z1389 75),Z7172,(R u75 Z1389 75),(R u75 Z1389 75)⟩,(R u48 Z2349 48),Z3328,Z5459⟩,⟨⟨(R u32 Z1581 32),(R Z7514 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2647,Z3668,Z5832⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),(R Z6068 u70 70),(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1647 96),(R (R Z7574 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u54 (R u49 Z2687 49) 54),Z3769⟩,⟨⟨Z678,(R (R Z6464 u21 21) u85 85),Z678,Z678⟩,⟨Z2009,Z7719,Z2009,Z2009⟩,Z2983,Z4860⟩,⟨⟨(R Z1196 u85 85),(R (R (R Z6981 u21 21) u70 70) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u48 Z2249 48),Z3157,Z5211⟩,⟨⟨(R u96 Z1451 96),(R Z7240 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2407 48),Z3441,Z5541⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6162,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1765,(R (R Z7636 u21 21) u85 85),Z1765,Z1765⟩,(R u54 (R Z2756 u50 50) 54),Z3842⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6538 u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2041 48),Z7817,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2999,Z5062⟩,⟨⟨Z1255,(R (R Z7095 u21 21) u85 85),Z1255,Z1255⟩,Z2306,Z3226,Z5266⟩,⟨⟨(R Z1514 u85 85),(R (R Z7425 u21 21) u85 85),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u48 Z2458 48),Z3536,Z5720⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z6318,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u68 Z1864 68),(R (R Z7654 u21 21) u85 85),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2827,Z3866⟩,⟨⟨Z967,Z6606,Z967,Z967⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z3049 u115 115),Z5100⟩,⟨⟨Z1337,(R Z7131 u98 98),Z1337,Z1337⟩,Z2334,(R u48 (R u32 Z3274 32) 48),Z5386⟩,⟨⟨(R u96 Z1549 96),(R Z7493 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2485 112),Z3620,Z5779⟩⟩,⟨⟨⟨Z628,(R (R Z6404 u21 21) u85 85),Z628,Z628⟩,⟨Z1931,(R (R Z7677 u21 21) u85 85),Z1931,Z1931⟩,(R u113 Z2930 113),Z4741⟩,⟨⟨(R u54 Z1114 54),(R (R (R Z6889 u21 21) u70 70) u85 85),(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2168,Z3109,Z5144⟩,⟨⟨(R u75 Z1402 75),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u75 Z1402 75),(R u75 Z1402 75)⟩,(R u48 Z2360 48),Z3339,Z5463⟩,⟨⟨(R u96 Z1602 96),(R (R Z7530 u82 82) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z2651 u50 50) u51 51),Z3701,Z5858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5883,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1607 96),(R Z7538 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2672,Z3735⟩,⟨⟨Z647,(R (R Z6450 u21 21) u85 85),Z647,Z647⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z7686 u21 21) u85 85),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u113 Z2939 113),Z4763⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R (R Z6947 u21 21) u70 70) u82 82) u85 85),(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,Z2217,(R Z3131 u57 57),Z5167⟩,⟨⟨(R u32 Z1420 32),(R Z7219 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2377 112),Z3395,Z5480⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z6096 u70 70),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1652 96),(R Z7589 u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2719 113),Z3794⟩,⟨⟨(R Z720 u74 74),(R (R Z6470 u21 21) u85 85),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z2016,(R Z7751 u98 98),Z2016,Z2016⟩,Z2988,Z4916⟩,⟨⟨(R u32 Z1215 32),(R (R Z7039 u74 74) u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2261 48),(R u54 Z3167 54),Z5242⟩,⟨⟨Z1466,(R Z7268 u74 74),Z1466,Z1466⟩,(R u112 Z2428 112),Z3465,Z5640⟩⟩,⟨⟨⟨Z377,(R Z6190 u74 74),Z377,Z377⟩,⟨Z1796,(R (R Z7642 u21 21) u85 85),Z1796,Z1796⟩,Z2795,Z3852⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6560 u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2061 112),(R (R Z3021 u51 51) u57 57),Z5067⟩,⟨⟨Z1293,(R (R Z7111 u21 21) u85 85),Z1293,Z1293⟩,Z2313,Z3235,Z5287⟩,⟨⟨(R u32 Z1520 32),(R (R Z7431 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2472 112),Z3561,Z5734⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7660 u21 21) u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z2839 u115 115),Z3877⟩,⟨⟨Z989,Z6628,Z989,Z989⟩,(R (R Z2133 u73 73) u97 97),Z3056,Z5107⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z7146,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,Z2341,(R u112 (R u96 Z3306 96) 112),Z5432⟩,⟨⟨(R u32 Z1573 32),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2515 113),Z3641,Z5807⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),Z5951,(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨(R u32 Z1631 32),(R Z7563 u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R Z2676 u115 115),Z3760⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z6456 u21 21) u85 85) u98 98),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R Z7693 u98 98),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,Z2962,Z4775⟩,⟨⟨Z1173,(R (R (R Z6973 u21 21) u70 70) u85 85),Z1173,Z1173⟩,Z2229,Z3147,Z5183⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2387 112),Z3415,Z5503⟩⟩,⟨⟨⟨Z309,(R (R Z6121 u21 21) u85 85),Z309,Z309⟩,⟨(R u96 Z1656 96),Z7608,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u54 Z2743 54),Z3820⟩,⟨⟨Z740,(R (R Z6482 u21 21) u85 85),Z740,Z740⟩,⟨Z2022,Z7773,Z2022,Z2022⟩,Z2992,Z4962⟩,⟨⟨(R u96 Z1232 96),(R Z7045 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2279 112),(R Z3206 u118 118),Z5259⟩,⟨⟨(R Z1490 u21 21),(R Z7289 u74 74),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u112 Z2432 112),Z3491,Z5658⟩⟩,⟨⟨⟨(R u68 Z386 68),(R Z6218 u74 74),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7646 u21 21) u85 85) u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R Z2810 u51 51),Z3858⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6580,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 Z2071 112),Z3031,Z5071⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z7116 u21 21) u85 85),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2326,Z3252,Z5304⟩,⟨⟨(R u32 Z1531 32),Z7440,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2477 112),Z3613,Z5744⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u11 11),(R Z6372 u82 82),(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1911,(R (R Z7665 u21 21) u85 85),Z1911,Z1911⟩,(R Z2887 u118 118),Z3881⟩,⟨⟨Z1002,Z6668,Z1002,Z1002⟩,Z2140,Z3080,Z5127⟩,⟨⟨Z1375,Z7151,Z1375,Z1375⟩,Z2345,Z3322,Z5454⟩,⟨⟨(R u32 Z1578 32),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2628,Z3661,Z5814⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),(R (R (R Z6056 u21 21) u70 70) u85 85),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1644 96),(R (R Z7570 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2681,Z3764⟩,⟨⟨Z671,(R (R Z6460 u21 21) u85 85),Z671,Z671⟩,⟨Z1990,Z7710,Z1990,Z1990⟩,(R (R Z2971 u50 50) u57 57),Z4809⟩,⟨⟨Z1192,(R (R (R Z6978 u21 21) u70 70) u85 85),Z1192,Z1192⟩,Z2236,Z3154,Z5188⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2403 48),Z3434,Z5508⟩⟩,⟨⟨⟨Z336,Z6138,Z336,Z336⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z7633 u21 21) u85 85) u98 98),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u54 Z2750 54),Z3830⟩,⟨⟨(R u75 Z768 75),(R (R Z6492 u21 21) u85 85),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z2027,Z7813,Z2027,Z2027⟩,Z2996,Z5059⟩,⟨⟨(R u96 Z1245 96),Z7075,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2295,Z3222,Z5263⟩,⟨⟨Z1508,(R (R Z7411 u21 21) u85 85),Z1508,Z1508⟩,(R u112 Z2436 112),Z3506,Z5707⟩⟩,⟨⟨⟨Z475,(R (R Z6302 u21 21) u85 85),Z475,Z475⟩,⟨Z1850,(R (R (R Z7651 u21 21) u85 85) u98 98),Z1850,Z1850⟩,Z2821,Z3862⟩,⟨⟨Z941,Z6600,Z941,Z941⟩,(R (R Z2105 u9 9) u33 33),Z3044,Z5093⟩,⟨⟨Z1316,Z7120,Z1316,Z1316⟩,Z2331,Z3261,Z5316⟩,⟨⟨(R u32 Z1535 32),Z7468,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2482 112),Z3617,Z5750⟩⟩,⟨⟨⟨Z618,(R Z6400 u82 82),Z618,Z618⟩,⟨Z1924,(R (R Z7670 u21 21) u85 85),Z1924,Z1924⟩,(R u113 Z2924 113),Z3885⟩,⟨⟨(R u68 Z1025 68),Z6704,(R u68 Z1025 68),(R u68 Z1025 68)⟩,Z2156,Z3104,Z5141⟩,⟨⟨(R u75 Z1394 75),(R (R Z7188 u74 74) u82 82),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u48 Z2350 48),Z3333,Z5460⟩,⟨⟨(R u32 Z1582 32),(R (R Z7523 u82 82) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2648,Z3670,Z5833⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6072 u70 70),Z261,Z261⟩,⟨(R u96 Z1648 96),(R (R Z7575 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2692 49),Z3771⟩,⟨⟨Z679,(R (R Z6465 u21 21) u85 85),Z679,Z679⟩,⟨Z2010,Z7728,Z2010,Z2010⟩,Z2984,Z4862⟩,⟨⟨(R Z1197 u85 85),(R Z6983 u70 70),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u48 Z2254 48),Z3158,Z5217⟩,⟨⟨(R u96 Z1452 96),(R (R Z7249 u74 74) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2408 48),Z3445,Z5564⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6166,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u3 Z1772 3),(R (R Z7637 u21 21) u85 85),(R u3 Z1772 3),(R u3 Z1772 3)⟩,(R u54 (R Z2757 u50 50) 54),Z3847⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6540 u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2047 48),Z7821,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3005,Z5063⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7107 u21 21) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2308,Z3228,Z5267⟩,⟨⟨Z1515,(R (R Z7426 u21 21) u85 85),Z1515,Z1515⟩,(R u48 Z2461 48),Z3553,Z5727⟩⟩,⟨⟨⟨(R u75 Z545 75),Z6320,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R Z1865 u98 98),(R (R Z7656 u21 21) u85 85),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2828,Z3868⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6608,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z2110,(R Z3050 u115 115),Z5101⟩,⟨⟨Z1340,(R Z7135 u98 98),Z1340,Z1340⟩,Z2336,(R u48 (R u32 Z3280 32) 48),Z5408⟩,⟨⟨(R u96 Z1556 96),(R (R (R Z7501 u21 21) u82 82) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2487 112),Z3632,Z5784⟩⟩,⟨⟨⟨Z634,Z6424,Z634,Z634⟩,⟨(R u54 Z1934 54),(R (R Z7682 u21 21) u85 85),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u113 Z2933 113),Z4751⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R (R Z6905 u21 21) u70 70) u74 74) u85 85),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,(R Z2183 u98 98),Z3115,Z5145⟩,⟨⟨(R u75 Z1403 75),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u48 Z2361 48),Z3375,Z5464⟩,⟨⟨(R u96 Z1603 96),(R Z7531 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2652 u50 50) u51 51),Z3703,Z5863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u66 Z178 66) 68),(R Z5887 u74 74),(R u68 (R u66 Z178 66) 68),(R u68 (R u66 Z178 66) 68)⟩,⟨(R u96 Z1608 96),(R Z7542 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2673,Z3756⟩,⟨⟨Z654,(R (R Z6452 u21 21) u85 85),Z654,Z654⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z7687 u21 21) u85 85),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,Z2946,Z4769⟩,⟨⟨Z1148,(R (R (R Z6959 u21 21) u70 70) u85 85),Z1148,Z1148⟩,(R u75 Z2219 75),Z3133,Z5173⟩,⟨⟨(R u32 Z1424 32),(R (R (R Z7227 u21 21) u74 74) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2378 112),Z3397,Z5484⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6102 u74 74),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1653 96),(R Z7594 u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2724 113),Z3799⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z6472 u21 21) u85 85),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z2018,(R Z7758 u98 98),Z2018,Z2018⟩,Z2989,Z4926⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2269 112),(R u54 Z3175 54),Z5247⟩,⟨⟨Z1476,(R Z7269 u74 74),Z1476,Z1476⟩,(R u112 Z2429 112),Z3467,Z5643⟩⟩,⟨⟨⟨(R Z378 u4 4),(R (R Z6194 u74 74) u98 98),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z7643 u21 21) u85 85) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2796,Z3854⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6564 u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2064 112),(R (R Z3023 u51 51) u57 57),Z5068⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7112 u21 21) u85 85),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2314,Z3236,Z5293⟩,⟨⟨(R u32 Z1521 32),(R (R Z7432 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2473 112),Z3572,Z5738⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7661 u21 21) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2840,Z3878⟩,⟨⟨Z990,Z6632,Z990,Z990⟩,(R (R Z2134 u73 73) u97 97),Z3075,Z5110⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z7148,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,Z2342,(R u112 (R u96 Z3309 96) 112),Z5443⟩,⟨⟨(R u32 Z1574 32),(R (R (R Z7506 u21 21) u82 82) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3644,Z5811⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),(R Z6030 u70 70),(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,⟨(R u32 Z1636 32),(R (R Z7567 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2677 u115 115),Z3761⟩,⟨⟨(R Z667 u73 73),(R (R Z6457 u21 21) u85 85),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),(R Z7696 u98 98),(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,Z2965,Z4779⟩,⟨⟨Z1180,(R (R (R Z6974 u21 21) u70 70) u85 85),Z1180,Z1180⟩,(R u75 Z2230 75),Z3150,Z5184⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2389 112),Z3417,Z5504⟩⟩,⟨⟨⟨Z310,(R (R Z6122 u21 21) u85 85),Z310,Z310⟩,⟨(R u96 Z1658 96),Z7611,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u54 Z2744 54),Z3821⟩,⟨⟨(R Z747 u11 11),(R (R Z6484 u21 21) u85 85),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z2023,Z7774,Z2023,Z2023⟩,Z2993,Z5007⟩,⟨⟨(R u96 Z1235 96),(R Z7051 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2280 112),(R Z3208 u118 118),Z5260⟩,⟨⟨Z1498,(R (R (R Z7399 u21 21) u82 82) u85 85),Z1498,Z1498⟩,(R u112 Z2433 112),Z3493,Z5661⟩⟩,⟨⟨⟨(R Z403 u70 70),(R Z6230 u74 74),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1818,(R (R (R Z7648 u21 21) u85 85) u98 98),Z1818,Z1818⟩,(R Z2813 u51 51),Z3859⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6588,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u112 Z2073 112),Z3032,Z5072⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z7117 u21 21) u85 85),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2327,Z3258,Z5305⟩,⟨⟨(R u32 Z1532 32),(R Z7446 u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2478 112),Z3614,Z5745⟩⟩,⟨⟨⟨(R Z591 u4 4),(R Z6376 u82 82),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7666 u21 21) u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R Z2890 u118 118),Z3882⟩,⟨⟨(R Z1014 u4 4),Z6670,(R Z1014 u4 4),(R Z1014 u4 4)⟩,Z2144,Z3087,Z5133⟩,⟨⟨(R Z1383 u11 11),Z7169,(R Z1383 u11 11),(R Z1383 u11 11)⟩,Z2346,Z3324,Z5455⟩,⟨⟨(R u32 Z1579 32),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2645,Z3663,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),(R (R Z6062 u70 70) u98 98),(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1645 96),(R (R Z7571 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u54 (R u49 Z2682 49) 54),Z3765⟩,⟨⟨Z676,(R (R Z6461 u21 21) u85 85),Z676,Z676⟩,⟨Z2002,Z7712,Z2002,Z2002⟩,Z2978,Z4817⟩,⟨⟨Z1193,(R (R (R Z6979 u21 21) u70 70) u85 85),Z1193,Z1193⟩,(R u48 Z2243 48),Z3155,Z5197⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2404 48),Z3437,Z5537⟩⟩,⟨⟨⟨Z346,Z6142,Z346,Z346⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7634 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u54 Z2754 54),Z3831⟩,⟨⟨Z774,Z6512,Z774,Z774⟩,⟨Z2028,Z7815,Z2028,Z2028⟩,Z2997,Z5060⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2300,Z3224,Z5264⟩,⟨⟨Z1511,(R (R Z7423 u21 21) u85 85),Z1511,Z1511⟩,(R u112 Z2437 112),Z3510,Z5712⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z6304 u21 21) u85 85),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1852,(R (R Z7652 u21 21) u85 85),Z1852,Z1852⟩,Z2822,Z3863⟩,⟨⟨(R u3 Z944 3),Z6602,(R u3 Z944 3),(R u3 Z944 3)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z3046 u115 115),Z5097⟩,⟨⟨Z1317,(R Z7128 u98 98),Z1317,Z1317⟩,Z2332,Z3262,Z5323⟩,⟨⟨(R u96 Z1546 96),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2483 112),Z3618,Z5757⟩⟩,⟨⟨⟨Z621,(R (R Z6401 u21 21) u85 85),Z621,Z621⟩,⟨Z1928,(R (R Z7672 u21 21) u85 85),Z1928,Z1928⟩,(R u113 Z2927 113),Z3886⟩,⟨⟨(R Z1037 u82 82),Z6710,(R Z1037 u82 82),(R Z1037 u82 82)⟩,Z2159,Z3105,Z5142⟩,⟨⟨(R u75 Z1400 75),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u75 Z1400 75),(R u75 Z1400 75)⟩,(R u48 Z2351 48),Z3335,Z5461⟩,⟨⟨(R u96 Z1599 96),(R (R Z7525 u82 82) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2649 u50 50) u51 51),Z3688,Z5837⟩⟩⟩,⟨⟨⟨⟨Z262,(R Z6074 u70 70),Z262,Z262⟩,⟨(R u96 Z1649 96),(R (R Z7577 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u49 Z2693 49),Z3773⟩,⟨⟨Z695,(R (R Z6466 u21 21) u85 85),Z695,Z695⟩,⟨Z2013,Z7729,Z2013,Z2013⟩,Z2985,Z4868⟩,⟨⟨(R Z1198 u85 85),(R Z6988 u70 70),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2255 48),(R u54 Z3163 54),Z5224⟩,⟨⟨(R u96 Z1456 96),(R (R Z7250 u74 74) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2409 48),Z3447,Z5582⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6174 u74 74),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u3 Z1774 3),(R (R Z7639 u21 21) u85 85),(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R u54 (R Z2759 u50 50) 54),Z3848⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6544 u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2048 48),Z7831,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3006,Z5064⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z7108 u21 21) u85 85) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2310,Z3229,Z5272⟩,⟨⟨(R Z1516 u85 85),(R (R Z7427 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2466 48),Z3555,Z5730⟩⟩,⟨⟨⟨(R u75 Z548 75),Z6324,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1871,(R (R Z7657 u21 21) u85 85),Z1871,Z1871⟩,Z2833,Z3869⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6616,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2115,(R Z3051 u115 115),Z5103⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R Z7136 u98 98),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,Z2338,(R u48 (R u32 Z3283 32) 48),Z5413⟩,⟨⟨(R u96 Z1557 96),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3635,Z5792⟩⟩,⟨⟨⟨(R (R Z639 u5 5) u9 9),Z6428,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u54 Z1936 54),(R (R Z7683 u21 21) u85 85),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u113 Z2934 113),Z4754⟩,⟨⟨(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R Z6909 u70 70) u74 74),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118),(R (R (R (R Z1144 u70 70) u82 82) u85 85) u118 118)⟩,(R (R Z2188 u74 74) u98 98),Z3121,Z5146⟩,⟨⟨(R u75 Z1406 75),(R (R Z7206 u74 74) u82 82),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2364 48),Z3378,Z5473⟩,⟨⟨(R u96 Z1604 96),(R Z7532 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2668,Z3704,Z5864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18440 ok18440)
