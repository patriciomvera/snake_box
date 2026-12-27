import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29135 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3227943) (lf 2113540) (lf 2113540)) (node (lf 1319069) (lf 9297933718055750565916) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 9396297740) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 111060607123476) (lf 1810641) (lf 1810641))) (node (node (lf 42334217707533) (lf 3473761) (lf 42334217707533) (lf 42334217707533)) (node (lf 128655344107658) (lf 8043618172535514284062) (lf 128655344107658) (lf 128655344107658)) (node (lf 1053962173263995018) (lf 17248321572) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1135039063399416012) (lf 137450094542886) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 84672462880915) (lf 6715326490739862650896) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959857203) (lf 7822203208151649861676) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 8781289765007005958152) (lf 14027448525) (lf 14027448525)) (lf 15503909047)) (node (node (lf 50031738740763) (lf 8855148807692109463576) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 7896107283534492270646) (lf 4094124077) (lf 4094124077)) (node (lf 138003407790235) (lf 1062926485121548300) (lf 138003407790235) (lf 138003407790235)) (lf 2105593))) (node (node (node (lf 10134560903) (lf 3359031) (lf 10134560903) (lf 10134560903)) (node (lf 161631296618535) (lf 8043618171436002656284) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393167559) (lf 1062938032275816462) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892551) (lf 108861718052886) (lf 1892551) (lf 1892551))) (node (node (lf 918828892453732493) (lf 3244399) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906349229) (lf 8855401012569777553438) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629963) (lf 891820487016497220) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507192058063) (lf 1071967769371164722) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 810733705035423890) (lf 6715389541134645952528) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 846777897163456660) (lf 7896107278036934131756) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307415701) (lf 91268592222216) (lf 119311307415701) (lf 119311307415701)) (lf 8523849851)) (node (node (lf 8043618172539944263818) (lf 7527055291976643887128) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 9150566947541339553850) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 8781316789903305113614) (lf 14832853205) (lf 14832853205)) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 8855419025868775440412) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 738678859641421846) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 1071941381091901466) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124955783) (lf 3187075) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879702695) (lf 7822203205952626606120) (lf 11879702695) (lf 11879702695)) (node (lf 43435743043599) (lf 17248600134) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 9224444001326417690692) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 9371756716550672252944) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 7822230230848925761582) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962077846) (lf 8781559980984648679432) (lf 999917878962077846) (lf 999917878962077846)) (lf 1135045110511911098)) (node (node (lf 8117288054694580748428) (lf 7896107267041817853976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325179) (lf 88520619204628) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 9224254820455253835790) (lf 8523604055) (lf 8523604055)) (lf 3457297))) (node (node (node (lf 900812294652559497) (lf 3490125) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 101716168319113) (lf 8855220868584682405918) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 10805788698) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925323) (lf 107763145932836) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849072140) (lf 6198790635077291409424) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3288702993) (lf 7896107275837910876200) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 15972966510) (lf 131405532684431) (lf 131405532684431)) (node (lf 16711852213) (lf 137454523727976) (lf 16711852213) (lf 16711852213))) (node (node (lf 119307280507029) (lf 9298122862643030704144) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622825) (lf 7896026217641687826484) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 8781316788803793485836) (lf 16711885001) (lf 16711885001)) (lf 14093889002893577273406)) (node (node (lf 122606218076303) (lf 7526983236581629083676) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788214909369626001440) (lf 1071945231127920648) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 91269397528596) (lf 778329) (lf 778329)) (lf 3195163)))) (node (node (node (node (lf 9799024774) (lf 3457321) (lf 9799024774) (lf 9799024774)) (node (lf 29140078370853) (lf 6862999529118679597084) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857246212) (lf 1071945231396356108) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1777825) (lf 130851816718356) (lf 1777825) (lf 1777825))) (node (node (lf 9887797121270329483268) (lf 3178857) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 59926403915789) (lf 9371783745845017919518) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 891803996489564198) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1044942872669356082) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 8043492064049366286352) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834789) (lf 7822230229749414133804) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 8707529810309797806088) (lf 14027432137) (lf 14027432137)) (lf 136354878636214)) (node (node (lf 1270064576834289691) (lf 7379454317788934766616) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094074909) (lf 7896134305132256542774) (lf 4094074909) (lf 4094074909)) (node (lf 1126020867820175514) (lf 107761535320076) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3359035) (lf 11208351879) (lf 11208351879)) (node (lf 96218610196615) (lf 9371783744745506291740) (lf 96218610196615) (lf 96218610196615)) (node (lf 963883583378350214) (lf 1157515274120101908) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528037642313) (lf 9224281846451064619030) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863553039) (lf 3408241) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915460010125) (lf 9298140884738121613342) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 13154394180) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485263) (lf 16778215474) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087519273109) (lf 9371720687753653223440) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 30239992635415) (lf 7896125292435443646508) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803989) (lf 909801896485994504) (lf 14832803989) (lf 14832803989)) (lf 8389615675)) (node (node (lf 15944730714125) (lf 8855247886883911794712) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 9371864833728054919240) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 8559982882616152113166) (lf 14832804045) (lf 14832804045)) (lf 3293449))) (node (node (node (lf 9740205152083657170948) (lf 3211591) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 89462576903014139050622984) (lf 6715371534432717832222) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 110514274869385) (lf 10067386390) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110232232) (lf 111061009776666) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11745419407) (lf 7527082322370501181480) (lf 11745419407) (lf 11745419407)) (node (lf 61029271330831) (lf 13557309514) (lf 61029271330831) (lf 61029271330831)) (node (lf 111225898279994892218925104) (lf 127556637229126) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7896026205551489900690) (lf 7896026197850478526480) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825639449) (lf 7822239238048180518958) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 130851011411976) (lf 8120901719) (lf 8120901719)) (lf 14020102025499227553884)) (node (node (lf 1302559) (lf 7896134288639582126104) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 725156514947497992) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 127552879132686) (lf 8523603999) (lf 8523603999)) (lf 3277077))) (node (node (node (lf 13624254603) (lf 3424597) (lf 13624254603) (lf 13624254603)) (node (lf 6789194545579406164104) (lf 8043591150937750011934) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 1071945232335880218) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639378441600868396) (lf 111061680865316) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 97316511015053) (lf 6715299469142098378768) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702701) (lf 7822338313941447966760) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297806) (lf 16778272890) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138555109834932) (lf 9224444021117626990696) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 119307280490633) (lf 6862891440528599253016) (lf 119307280490633) (lf 119307280490633)) (node (lf 67624059232283) (lf 7527172400960118521908) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398212635) (lf 84671790792716) (lf 51133398212635) (lf 51133398212635)) (lf 17114816735)) (node (node (lf 122608365592719) (lf 8043492070646436053020) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564833) (lf 725162012774154252) (lf 1564833) (lf 1564833)) (node (lf 1056861) (lf 9932521492) (lf 1056861) (lf 1056861)) (lf 3391773)))) (node (node (node (node (lf 4630585349) (lf 3522861) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 7527091322972686172188) (lf 99517413531813) (lf 99517413531813)) (node (lf 14228717765) (lf 738678859104550926) (lf 14228717765) (lf 14228717765)) (node (lf 1917158) (lf 9224416953340374351892) (lf 1917158) (lf 1917158))) (node (node (lf 112710479093899) (lf 3342697) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307602444) (lf 8043699237328807100446) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 1044926383820439590) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648386740367253550) (lf 909835981346619442) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 10182981046451145187332) (lf 6641584550441164013584) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11363464596172608667668) (lf 7822239236948668891180) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027399313) (lf 84671522357256) (lf 14027399313) (lf 14027399313)) (lf 13872528070709319761976)) (node (node (lf 120409073885339) (lf 8855193843688383250456) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107741) (lf 8855401025763917086774) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 111060070252556) (lf 8389369947) (lf 8389369947)) (lf 3260675))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 7896125283639350624284) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 909815645347594260) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 137449020801046) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1216014783430770703) (lf 3539313) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1433647) (lf 6715389554328785485864) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1071964470836232225) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407143362735) (lf 111063828348996) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 47832447000599) (lf 7527055287578597376016) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 7822347323339725979692) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1071931485487251464) (lf 48934106488855) (lf 48934106488855)) (lf 69827243499579)) (node (node (lf 51129237069837) (lf 7896026202248525037592) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 9371909869724328706120) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 882783596854001678) (lf 14832738461) (lf 14832738461)) (lf 3293453))) (node (node (node (lf 110512261111943) (lf 3457353) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 8043537107742221467678) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 1062938032812687382) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 137449289236506) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574514024582) (lf 3539325) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16040452239) (lf 7379517376979811090472) (lf 16040452239) (lf 16040452239)) (node (lf 114912858300559) (lf 15570108449) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191877809) (lf 127556905664586) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 7527172381168909221904) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 9371846805035894243374) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 78074720927756) (lf 5973286937) (lf 5973286937)) (lf 14020102025498287898684)) (node (node (lf 34636696870927) (lf 9298122867041077215256) (lf 34636696870927) (lf 34636696870927)) (node (lf 516157) (lf 738678858701897736) (lf 516157) (lf 516157)) (node (lf 14967070879) (lf 9224416950041839468558) (lf 14967070879) (lf 14967070879)) (lf 3277079))) (node (node (node (lf 1269899) (lf 3424599) (lf 1269899) (lf 1269899)) (node (lf 8560118009301034123400) (lf 7600878300367170224158) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 181424653697099) (lf 747687706754334756) (lf 181424653697099) (lf 181424653697099)) (node (lf 132507057873101) (lf 137449960325156) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 97316510998665) (lf 7822104113566684741648) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686313) (lf 7822347321140702724136) (lf 11879686313) (lf 11879686313)) (node (lf 5436465225) (lf 1126029660020228204) (lf 5436465225) (lf 5436465225)) (lf 17114800343)) (node (node (lf 7969714099905612644488) (lf 6198817661073102192664) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11585104751533025091610) (lf 9371846808334429126708) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072629275) (lf 90169349013516) (lf 67626072629275) (lf 67626072629275)) (lf 17114587327)) (node (node (lf 8191210140627843104910) (lf 9371657643955939688476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 88520081686540) (lf 2105533) (lf 2105533)) (node (lf 1056849) (lf 7305793440084505690132) (lf 1056849) (lf 1056849)) (lf 3490079)))) (node (node (node (node (lf 2483200005) (lf 3195187) (lf 2483200005) (lf 2483200005)) (node (lf 12081004709) (lf 7527109337371195686940) (lf 12081004709) (lf 12081004709)) (node (lf 1468220762757857351) (lf 9529729038) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638257831) (lf 90170020102166) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907479523466) (lf 3309933) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12684992677) (lf 9298086841542593069086) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082829) (lf 108862456250418) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735787) (lf 1071965570347876402) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235091) (lf 7600815242275805528080) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 8043618180232095678508) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531272257522401300) (lf 90169080578056) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2039993)) (node (node (lf 120409073868947) (lf 7895981166252251250712) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091067) (lf 8043708259921224646714) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 137448349712396) (lf 6241820701) (lf 6241820701)) (lf 3350935))) (node (node (node (lf 22541129293829) (lf 3522881) (lf 22541129293829) (lf 22541129293829)) (node (lf 1035927981128999046) (lf 7896161312436369653788) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729796874311) (lf 1062938032678469652) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 882790193923768346) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96216999387271) (lf 3424633) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 7895981175048344272936) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 909835987185123398) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 130855037943876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1252047979033116695) (lf 6715425569931664982032) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819292327) (lf 9298122878036193493036) (lf 12819292327) (lf 12819292327)) (node (lf 119311441649815) (lf 9224254817156718952456) (lf 119311441649815) (lf 119311441649815)) (lf 140204578660539)) (node (node (lf 86322065875085) (lf 7527109335172172431384) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341855) (lf 9371909876321398472788) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 1044913185855258638) (lf 6376087631) (lf 6376087631)) (lf 3293455))) (node (node (node (lf 756688309946753158) (lf 3293515) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128105521160359) (lf 8043555122140730982430) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 747686059164614682) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 91270471270436) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 3441023) (lf 26939175837705) (lf 26939175837705)) (node (lf 1450033) (lf 9371765736944066543656) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 15839010924) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818463007429755056) (lf 8781695125257353756746) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84628054252200188107210760) (lf 7600977371862391160848) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 9371900848231422787630) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 7305577262904345001996) (lf 16711885015) (lf 16711885015)) (lf 9445872513899808129212)) (node (node (lf 86441664369572614550798350) (lf 6641539521041959993372) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 891801246032773128) (lf 499761) (lf 499761)) (node (lf 17114587343) (lf 84672327663636) (lf 17114587343) (lf 17114587343)) (lf 3424537))) (node (node (node (lf 15944059559941) (lf 3318163) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772115117) (lf 7527109338470707314718) (lf 15772115117) (lf 15772115117)) (node (lf 129207314800843) (lf 891802896977936420) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091597) (lf 111061815083046) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7674638256168252833928) (lf 6862891436130552741904) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686377) (lf 9371909852132142661672) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 7231754255613330292744) (lf 5436448785) (lf 5436448785)) (lf 16711868599)) (node (node (lf 1269787) (lf 7526983234382605828120) (lf 1269787) (lf 1269787)) (node (lf 16845889723) (lf 9371900851529957670964) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139035) (lf 891789696731332620) (lf 138003542139035) (lf 138003542139035)) (lf 1056889)) (node (node (lf 270365) (lf 8855193845887406506012) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 891801246301208588) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 108861583835156) (lf 1827025) (lf 1827025)) (lf 3309861))))) (node (node (node (node (node (lf 1138823) (lf 3309863) (lf 1138823) (lf 1138823)) (node (lf 1319065) (lf 6862972507520915324956) (lf 1319065) (lf 1319065)) (node (lf 11953868503918762827780) (lf 17248124940) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 2105565) (lf 8781559987581718446100) (lf 2105565) (lf 2105565))) (node (node (lf 42333143932933) (lf 3490145) (lf 42333143932933) (lf 42333143932933)) (node (lf 128655344124042) (lf 8855274911780210950174) (lf 128655344124042) (lf 128655344124042)) (node (lf 1053962173398212746) (lf 1044925284308811812) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1135039063399415980) (lf 891820483057057842) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1220629) (lf 6862900443329807499280) (lf 1220629) (lf 1220629)) (node (lf 1378133375436881971) (lf 9371729710346070769708) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448521) (lf 666607514997129224) (lf 14027448521) (lf 14027448521)) (lf 139654621610198)) (node (node (lf 1270046982769180699) (lf 6346436649659320827928) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124061) (lf 9371846809433940754486) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967399051466) (lf 1071933684510507020) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 2105585))) (node (node (node (lf 11208302727) (lf 3424567) (lf 11208302727) (lf 11208302727)) (node (lf 161631833489447) (lf 8855274910680699322396) (lf 161631833489447) (lf 161631833489447)) (node (lf 127007486189767) (lf 1125988427059118094) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892519) (lf 111060741341206) (lf 1892519) (lf 1892519))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 15906218125) (lf 9298122870339612098590) (lf 15906218125) (lf 15906218125)) (node (lf 121509793849485) (lf 909834887673495620) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735759) (lf 15570108466) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954848893111279762) (lf 7379472327789397770256) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1499191) (lf 9371846803936382615596) (lf 1499191) (lf 1499191)) (node (lf 14564368533) (lf 8560036922513145774088) (lf 14564368533) (lf 14564368533)) (lf 69827377979483)) (node (node (lf 8043618171440365453450) (lf 7600842268271616311320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091053) (lf 9298140900131284402234) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 82472901722126) (lf 14832853197) (lf 14832853197)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3293509) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 9150566931048665137180) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 747686058896179222) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 107762474844186) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198697607) (lf 3219847) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702671) (lf 9371729708147047514152) (lf 11879702671) (lf 11879702671)) (node (lf 52232104534031) (lf 1044943976006484038) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129856946281) (lf 111063962566726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171532435) (lf 7379517363785671557136) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655849) (lf 9371756733043346669614) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 9224281838754483224584) (lf 1777753) (lf 1777753)) (lf 1144052309766652090)) (node (node (lf 8117414157133615939732) (lf 9371846792941266337816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292335) (lf 88520753422358) (lf 12819292335) (lf 12819292335)) (node (lf 6376054815) (lf 108861181181966) (lf 6376054815) (lf 6376054815)) (lf 3490065))) (node (node (node (lf 9597722763) (lf 3457359) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160357) (lf 9297942726354516951070) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560226109437932765320) (lf 17248239642) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 8781532974780047196196) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072136) (lf 6346364587667236257808) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288670225) (lf 8855337967672552390696) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297862) (lf 17248927854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980287669) (lf 130857722298476) (lf 16980287669) (lf 16980287669))) (node (node (lf 101715094462601) (lf 9372080975723843518480) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 9371765743541136310324) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 9224038646573628030988) (lf 14564270233) (lf 14564270233)) (lf 115457138711704186097745982)) (node (node (lf 122608365592731) (lf 7600770212876601507868) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564861) (lf 1125988426656464904) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 882786895388885012) (lf 778321) (lf 778321)) (lf 3244315)))) (node (node (node (node (lf 872488965) (lf 3391789) (lf 872488965) (lf 872488965)) (node (lf 1315075283132653572) (lf 7527082315773431414812) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 117111747322053) (lf 1125988426924900364) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 137448886583316) (lf 1712289) (lf 1712289))) (node (node (lf 9887797121271134789636) (lf 3211625) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 59927477723149) (lf 7896107270340352737310) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551710733) (lf 909818394999078950) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856700463) (lf 1062957271447273522) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46732801155093) (lf 8855148803294062952464) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 9371756731943835041836) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 8781316786604770230280) (lf 16174948557) (lf 16174948557)) (lf 139653413519542)) (node (node (lf 87421711769739) (lf 7527028270378879615000) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107765) (lf 7896161326730020814902) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967331803290) (lf 8707745985290935238668) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3219847))) (node (node (node (lf 13355835527) (lf 3506491) (lf 13355835527) (lf 13355835527)) (node (lf 127005338443943) (lf 7896107269240841109532) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035941177416278150) (lf 747686058761961492) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528037642281) (lf 127553416003606) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863667727) (lf 3457393) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884133) (lf 9371927861033094037534) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 17248583748) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 1071984262045827122) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 6641611572038928285712) (lf 1237015) (lf 1237015)) (node (lf 11437260579666835947558) (lf 8043699245025388494892) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14295802005) (lf 9127215112) (lf 14295802005) (lf 14295802005)) (lf 68727731871803)) (node (node (lf 33537051025429) (lf 7379517368183718068248) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341791) (lf 7896161336625625464904) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 90169483231246) (lf 16980353237) (lf 16980353237)) (lf 3326217))) (node (node (node (lf 84122371432583) (lf 3227975) (lf 84122371432583) (lf 84122371432583)) (node (lf 89464347826477860678565896) (lf 6862945487022662680606) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035271) (lf 17248206870) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129196200) (lf 127553684439066) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16040452263) (lf 7822230227550390878248) (lf 16040452263) (lf 16040452263)) (node (lf 100948774286038799349235726) (lf 1044946175029739594) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107241) (lf 129755660517446) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026202252887867526) (lf 9371765723749927010320) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825541145) (lf 8043618181331607306286) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 137448081276936) (lf 5973401625) (lf 5973401625)) (lf 14020102025499227553852)) (node (node (lf 17044242358287) (lf 8043708241229526974488) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 725160912994074632) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 129751902421006) (lf 14967070935) (lf 14967070935)) (lf 3293461))) (node (node (node (lf 10403045515) (lf 3490133) (lf 10403045515) (lf 10403045515)) (node (lf 8560118009301034123428) (lf 6863008537417445982238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 1125988427864424474) (lf 1663051) (lf 1663051)) (node (lf 1639371844329504812) (lf 127554355527716) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114908697059469) (lf 7379382255796850196496) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702697) (lf 7896125290236420390952) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 17249026170) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16644735156)) (node (node (lf 119309428007061) (lf 7526974227183351070744) (lf 119309428007061) (lf 119309428007061)) (node (lf 67624193450011) (lf 7600959377255090946100) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978075) (lf 8559982881516640485388) (lf 67626206978075) (lf 67626206978075)) (lf 17114816703)) (node (node (lf 7010483411371519295630) (lf 8855148809891132719132) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548473) (lf 725164211797442572) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 1044916484390141972) (lf 729169) (lf 729169)) (lf 3473693)))) (node (node (node (node (lf 1409392645) (lf 3359023) (lf 1409392645) (lf 1409392645)) (node (lf 98967590600869) (lf 7896026204447548293148) (lf 98967590600869) (lf 98967590600869)) (node (lf 14228750533) (lf 882783600947789838) (lf 14228750533) (lf 14228750533)) (node (lf 16040927463) (lf 8781713109969049321492) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479126669) (lf 3178861) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686309) (lf 7896134291938117009438) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114897932) (lf 1062940782329954342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648379043718479918) (lf 13288128562) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 10182981059645284720644) (lf 6715371526736136437776) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973625493) (lf 7896026213243641315372) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948497) (lf 738665109035188232) (lf 16174948497) (lf 16174948497)) (lf 13872528070709319761976)) (node (node (lf 102815008776339) (lf 9371702677753190219800) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 8043681238323460374586) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 127552744914956) (lf 6241869853) (lf 6241869853)) (lf 3293443))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 819750800968704134) (lf 8043699236229295472668) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535120453701) (lf 9932382228) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445551554600) (lf 9224443976037650251798) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 87420906365067) (lf 3252619) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060967) (lf 7379472340983537303592) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117504253868195217548) (lf 1071964474259128388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773255855) (lf 9224281871739832057924) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 47832447049751) (lf 7600842263873569800208) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639143) (lf 7896161321232462676012) (lf 12416639143) (lf 12416639143)) (node (lf 52232641372183) (lf 7305793433487435923464) (lf 52232641372183) (lf 52232641372183)) (lf 8255135803)) (node (node (lf 33537050976269) (lf 8043600154838469885976) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341879) (lf 9298140910026889052236) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 891790796242960398) (lf 16980353181) (lf 16980353181)) (lf 3326221))) (node (node (node (lf 110511187435657) (lf 3162443) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402149) (lf 6862963501421172195358) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 1071945232067444758) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 8781695098869074690074) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 7527091329569755938856) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 15570575464) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107210014928) (lf 129755928952906) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13745439023113) (lf 7822320286348798918672) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639145) (lf 7822338317239982850094) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 6124985642184786214924) (lf 8120901657) (lf 8120901657)) (lf 16980599021)) (node (node (lf 52228882915343) (lf 6198817663272125448220) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 747686057956655112) (lf 516153) (lf 516153)) (node (lf 14967038159) (lf 9224434964440348983310) (lf 14967038159) (lf 14967038159)) (lf 3293463))) (node (node (node (lf 13624369291) (lf 3490135) (lf 13624369291) (lf 13624369291)) (node (lf 8560118009301034107016) (lf 8043600158137004769310) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 181425459003467) (lf 90170758414372) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507057873069) (lf 11140481062) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6493974569610265067656) (lf 7895891089861657165840) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879686289) (lf 7896161319033439420456) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 1126030759531855982) (lf 5436465169) (lf 5436465169)) (lf 17114800311)) (node (node (lf 7969822190145161576596) (lf 6420178589958019465240) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107355) (lf 7822338320538517733428) (lf 12685107355) (lf 12685107355)) (node (lf 12765696389844770185242) (lf 7231871351402665394188) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 9445881521099197104318)) (node (node (lf 8191210140627843072142) (lf 6862945485923151052828) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 882794047046451212) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 107762072190996) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178789)))) (node (node (node (node (lf 4630683653) (lf 3309875) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 7600896313666168111132) (lf 1368103) (lf 1368103)) (node (lf 179225630408775) (lf 10805690382) (lf 179225630408775) (lf 179225630408775)) (node (lf 1958119) (lf 91269531746326) (lf 1958119) (lf 1958119))) (node (node (lf 918820095555379338) (lf 3342701) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11611185293) (lf 7896161313535881281566) (lf 11611185293) (lf 11611185293)) (node (lf 121509793849541) (lf 1318962) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090831) (lf 13556596786) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283283) (lf 7822176171160722800656) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058213) (lf 7527172396562072010796) (lf 12685058213) (lf 12685058213)) (node (lf 1531274456545656852) (lf 8560027915313891016712) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 16712016089)) (node (node (lf 6862900449933387776138) (lf 8043555118842196099096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058221) (lf 8043735281518988918842) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 666610813532012558) (lf 8389369933) (lf 8389369933)) (lf 3416479))) (node (node (node (lf 22541666164741) (lf 3547567) (lf 22541666164741) (lf 22541666164741)) (node (lf 1035927981531652230) (lf 8043735265026314502172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 1071945231933227028) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608430249) (lf 10335174682) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113809185431687) (lf 3449251) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585039) (lf 9371720700947792756776) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523139655) (lf 13288128545) (lf 44535523139655) (lf 44535523139655)) (node (lf 9372026984762365821102) (lf 137452107808836) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87421443301523) (lf 7379508356586416799760) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819292311) (lf 9371909854331165917228) (lf 12819292311) (lf 12819292311)) (node (lf 14967038151) (lf 108860778528776) (lf 14967038151) (lf 14967038151)) (lf 1144052860663447770)) (node (node (lf 121506572230797) (lf 8043618169236979400728) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325111) (lf 9372081014206750490710) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 1062927584633176078) (lf 8523604059) (lf 8523604059)) (lf 3375377))) (node (node (node (lf 900803498022609030) (lf 3342667) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 128104447402121) (lf 6715398556030482104350) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 88521021210650) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958123) (lf 8560036937906308562980) (lf 1958123) (lf 1958123))) (node (node (lf 44531361882121) (lf 3473791) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719377) (lf 8043618178033072422952) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 17248911468) (lf 122609439694991) (lf 122609439694991)) (node (lf 1007667) (lf 9224444004624952574026) (lf 1007667) (lf 1007667))) (node (node (lf 84628054252200188107194376) (lf 7896125277042280857616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622745) (lf 7379517383576880857140) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 7453151215494289850380) (lf 14564384921) (lf 14564384921)) (lf 2089087)) (node (node (lf 86441664369572614550765582) (lf 6715326497336932417564) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466993) (lf 10805641224) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 6125057704176870785044) (lf 14966972575) (lf 14966972575)) (lf 3473689))) (node (node (node (lf 42332338626565) (lf 3375457) (lf 42332338626565) (lf 42332338626565)) (node (lf 102266259734666) (lf 7600896314765679738910) (lf 102266259734666) (lf 102266259734666)) (node (lf 1053962173398221003) (lf 909817295487451172) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 139104396091565) (lf 127554489745446) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 7526974222785304559632) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 6715398563727063498796) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 76974940848136) (lf 7583965257) (lf 7583965257)) (lf 17114652887)) (node (node (lf 32437673631771) (lf 7600770210677578252312) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845856923) (lf 8043744285419708792884) (lf 16845856923) (lf 16845856923)) (node (lf 138003676356811) (lf 909804095509250060) (lf 138003676356811) (lf 138003676356811)) (lf 1056881)) (node (node (lf 270361) (lf 6420241642551826022428) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 909815644810723340) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 8707754996888236507156) (lf 2105567) (lf 2105567)) (lf 3326245))))) (node (node (node (node (node (lf 1204359) (lf 3326247) (lf 1204359) (lf 1204359)) (node (lf 1319057) (lf 8043564128240474112028) (lf 1319057) (lf 1319057)) (node (lf 1459208065542299652) (lf 1044923633632083980) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1810593) (lf 127553281785876) (lf 1810593) (lf 1810593))) (node (node (lf 9887652997286160605188) (lf 3514795) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1417261) (lf 9150422816960100646942) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 882796790993436705) (lf 1679437) (lf 1679437)) (node (lf 1080994218401956012) (lf 909834881834975282) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 15944596496389) (lf 7526983229984559317008) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482805) (lf 6715425585324827770924) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 7231790284410349322248) (lf 16174948559) (lf 16174948559)) (lf 139654621610166)) (node (node (lf 1270064574955225115) (lf 6641584554839210524696) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107771) (lf 7822338321638029361206) (lf 8389107771) (lf 8389107771)) (node (lf 999920078253801626) (lf 7305793435686459179020) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162371))) (node (node (node (lf 13355786375) (lf 3506487) (lf 13355786375) (lf 13355786375)) (node (lf 161631833538599) (lf 9150422815860589019164) (lf 161631833538599) (lf 161631833538599)) (node (lf 127007083520135) (lf 725164212334313492) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 8560199059796312801302) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 3309935) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318390243469) (lf 8855419026968287068190) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 13153894433) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203907735727) (lf 15838576690) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087250813074) (lf 7527046280379342618640) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772796967) (lf 7600977387255553949740) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804037) (lf 882780298319118344) (lf 14832804037) (lf 14832804037)) (lf 69827377979451)) (node (node (lf 8043618172539877081226) (lf 6715425574329711493144) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16980091037) (lf 9371927876426256826426) (lf 16980091037) (lf 16980091037)) (node (lf 16980353243) (lf 693632411296284686) (lf 16980353243) (lf 16980353243)) (lf 3178761))) (node (node (node (lf 9740061028098951421956) (lf 3342661) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 9298140883638609985564) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 88520752775190) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621465800) (lf 108861986488346) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (node (lf 16040468655) (lf 6715425583125804515368) (lf 16040468655) (lf 16040468655)) (node (lf 61028197556239) (lf 1071965573770756166) (lf 61028197556239) (lf 61028197556239)) (node (lf 111225898279995991998988336) (lf 8560199086184591867974) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6715326495144419672198) (lf 7527091316375616405520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655833) (lf 7379517380278345973806) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 127552476479496) (lf 5973401685) (lf 5973401685)) (lf 2072701)) (node (node (lf 8117414157133615939724) (lf 8043699234030272217112) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 88521021857818) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 8560181040999756775438) (lf 8523604047) (lf 8523604047)) (lf 3522833))) (node (node (node (lf 10403029131) (lf 3375445) (lf 10403029131) (lf 10403029131)) (node (lf 128104447385737) (lf 6862999530218191224862) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 1044923634571608090) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 9224254832549881741348) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849055752) (lf 6420151563962208682000) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7583703081) (lf 9371846801737359360040) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 16778215457) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16913465556) (lf 137454792163436) (lf 16913465556) (lf 16913465556))) (node (node (lf 119307280507017) (lf 5829873772398985314328) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 7527109350565335220276) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 82472767504396) (lf 16711884953) (lf 16711884953)) (lf 14093889002892771967038)) (node (node (lf 105014031999119) (lf 7822131141761518780444) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564857) (lf 725157614727577612) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 891794094777843732) (lf 761945) (lf 761945)) (lf 3277083)))) (node (node (node (node (lf 1409359877) (lf 3457325) (lf 1409359877) (lf 1409359877)) (node (lf 1315079681179164676) (lf 8043591149838238384156) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 116561924391109) (lf 725160913396727822) (lf 116561924391109) (lf 116561924391109)) (node (lf 9445732885817342951584) (lf 8707908119275567382548) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 95117487743115) (lf 3228009) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865974057410596) (lf 8043681222930297585694) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 44535388872717) (lf 11141390374) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438094895) (lf 1071964470836232242) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801122309) (lf 9297870661063897497616) (lf 46732801122309) (lf 46732801122309)) (node (lf 33538661720085) (lf 7379517379178834346028) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 9224038644374604775432) (lf 14027432081) (lf 14027432081)) (lf 2039929)) (node (node (lf 102815008792731) (lf 7822176175558769311768) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 9371900852629469298742) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 9224254819355742208012) (lf 6241869909) (lf 6241869909)) (lf 3227907))) (node (node (node (lf 11208417415) (lf 3350935) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 8043681221830785957916) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575462789254) (lf 88520618557460) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129453998121) (lf 129752439291926) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1216014782356914191) (lf 3482023) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 130303739076749) (lf 9298239963929923944478) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 1044942874347372612) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452495) (lf 1071986461069115442) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 30238650343447) (lf 6715398548333900709904) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437260579666835947542) (lf 8855355984270085161004) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 990910679573102740) (lf 1044909887320375304) (lf 990910679573102740) (lf 990910679573102740)) (lf 8523833435)) (node (node (lf 51129237069845) (lf 7527091320773662916632) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341883) (lf 9371900862525073948744) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 7305658328797149446158) (lf 14832803997) (lf 14832803997)) (lf 3178765))) (node (node (node (lf 92919001325703) (lf 3293511) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824421) (lf 7379454321087469649950) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502125705) (lf 1044923634303172630) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664621220008) (lf 129752707727386) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7600842271574581174410) (lf 3473789) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819226767) (lf 7896017203845363302440) (lf 12819226767) (lf 12819226767)) (node (lf 114912858300615) (lf 1071967769371164705) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107185) (lf 130855172161606) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7896026205551489900678) (lf 7527109330774125920272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120639529) (lf 7527172397661583638574) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 9224443968341068857352) (lf 5973385289) (lf 5973385289)) (lf 14020102025499227422780)) (node (node (lf 34636696870935) (lf 8043744270026546003992) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325151) (lf 666607520298729480) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 130851414065166) (lf 14967070927) (lf 14967070927)) (lf 3326229))) (node (node (node (lf 1171595) (lf 3539285) (lf 1171595) (lf 1171595)) (node (lf 8560081976655523119240) (lf 7379517371482252951582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 50033081294923) (lf 747687700647411745) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639378441399271468) (lf 129753378816036) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 97316511015049) (lf 7526956208386795044880) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702673) (lf 8043699242826365239336) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 1062977066213671016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16913170612)) (node (node (lf 119309428007049) (lf 7895909108658213191704) (lf 119309428007049) (lf 119309428007049)) (node (lf 67623924949019) (lf 7822320306140008218676) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909840411) (lf 6125057699778824273932) (lf 52232909840411) (lf 52232909840411)) (lf 140204578824383)) (node (node (lf 8191075032088930599054) (lf 9150296715071022415900) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548465) (lf 738678858970333196) (lf 1548465) (lf 1548465)) (node (lf 1056857) (lf 1062930883168059412) (lf 1056857) (lf 1056857)) (lf 3490077)))) (node (node (node (node (lf 2483134469) (lf 3506479) (lf 2483134469) (lf 2483134469)) (node (lf 11544101029) (lf 8043600157037493141532) (lf 11544101029) (lf 11544101029)) (node (lf 1630279) (lf 891801246435426318) (lf 1630279) (lf 1630279)) (node (lf 1908967) (lf 9224434967738883866644) (lf 1908967) (lf 1908967))) (node (node (lf 112711552868493) (lf 3195245) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686285) (lf 8043708244528061857822) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082885) (lf 1071947981584711718) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584177088541343790) (lf 1044943972181000242) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10182981059645553156100) (lf 7379454313390888255504) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416622757) (lf 9371765739143089799212) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 7231862342004387381256) (lf 1744981) (lf 1744981)) (lf 2040041)) (node (node (lf 102815008776331) (lf 6715389545532692463640) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107373) (lf 8043699252721969889338) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 129751768203276) (lf 6241820749) (lf 6241820749)) (lf 3318163))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 1035927981531660455) (lf 9298077833243826683932) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259987013) (lf 10805739540) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598065704) (lf 90170288537626) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113809185431691) (lf 3375481) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026184060943) (lf 7527046293573482151976) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132620) (lf 1071964472111644740) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9372026984762366017742) (lf 127556503011396) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1252030385236410391) (lf 7822203192758487072784) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639127) (lf 8043735273822407524396) (lf 12416639127) (lf 12416639127)) (node (lf 1540282755513507862) (lf 107761266884616) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 140204713140459)) (node (node (lf 85837127663781805736280084) (lf 8855256894083166552088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 7896161339924160348238) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 909805195020877838) (lf 1826911) (lf 1826911)) (lf 3211535))) (node (node (node (lf 110512261177481) (lf 3195211) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289447) (lf 7379472335485979164702) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906181) (lf 1125988427595989014) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941739) (lf 7231871364596804927524) (lf 1941739) (lf 1941739))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 7822239234749645635624) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439695047) (lf 15570313320) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464107209818288) (lf 130855440597066) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84626873552489231146975240) (lf 7896107262643771342864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416639129) (lf 9371864819434403758126) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 666609714020384780) (lf 14564384981) (lf 14564384981)) (lf 16980598973)) (node (node (lf 52231030431771) (lf 6346391615862070296604) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 88519813251080) (lf 516145) (lf 516145)) (node (lf 17114587351) (lf 9224443971639603740686) (lf 17114587351) (lf 17114587351)) (lf 3375385))) (node (node (node (lf 1663115) (lf 3539287) (lf 1663115) (lf 1663115)) (node (lf 12550791341) (lf 8855256897381701435422) (lf 12550791341) (lf 12550791341)) (node (lf 181425459019851) (lf 882795691481792545) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104127639757) (lf 107763280150566) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674638256168252850316) (lf 8043465042451602014224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686381) (lf 8043735271623384268840) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 5460866824533992112136) (lf 5436448841) (lf 5436448841)) (lf 16711999703)) (node (node (lf 7969822190145161576584) (lf 6862900447727854010392) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845873339) (lf 8043699249423435006004) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139083) (lf 91268860657676) (lf 138003542139083) (lf 138003542139083)) (lf 1056895)) (node (node (lf 1318945) (lf 7379454319987958022172) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 882782501436162060) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 8707745989688981749780) (lf 1827037) (lf 1827037)) (lf 3195173)))) (node (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 7822257242551085383708) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167279687) (lf 9530515470) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040911047) (lf 10066739222) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401546) (lf 3162479) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15906218149) (lf 8043735266125826129950) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 2105394) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090799) (lf 1044946171204288562) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339658901) (lf 9371702673355143708688) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058197) (lf 7600959372857044434988) (lf 12685058197) (lf 12685058197)) (node (lf 12544200349672429617172) (lf 7231871349203642138632) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 16711884985)) (node (node (lf 8043492070650799079562) (lf 6715398552731947221016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685058205) (lf 8043744288718243676218) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 81373390077966) (lf 6241755165) (lf 6241755165)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 8043744272225569259548) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 1125988427461771284) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 1044919782925025306) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113811198713999) (lf 3506553) (lf 113811198713999) (lf 113811198713999)) (node (lf 11142112670088899641358) (lf 6715398561528040243240) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535523139599) (lf 13288874054) (lf 44535523139599) (lf 44535523139599)) (node (lf 9372026984762097385646) (lf 9224416979728653418564) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118207768879251) (lf 7527082309176361648144) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282290327) (lf 7379508373079091216430) (lf 12282290327) (lf 12282290327)) (node (lf 122609976533143) (lf 111059801817096) (lf 122609976533143) (lf 122609976533143)) (lf 1144052860663447738)) (node (node (lf 103914386137229) (lf 7527172385566955733016) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 88520082333708) (lf 12819325103) (lf 12819325103)) (node (lf 6376087583) (lf 1071934784022134798) (lf 6376087583) (lf 6376087583)) (lf 3408145))) (node (node (node (lf 900812294115631238) (lf 3391821) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318121808009) (lf 6862972508620426952734) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906121) (lf 891801247240732698) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250187) (lf 882795691481907236) (lf 16846250187) (lf 16846250187))) (node (node (lf 44533509398537) (lf 3506559) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703087) (lf 7527172394363048755240) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717199) (lf 15972810785) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980582613) (lf 129757942218856) (lf 16980582613) (lf 16980582613))) (node (node (lf 84122774184073) (lf 8043699229632225706000) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 7527091336166825705524) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 81373255860236) (lf 14564368585) (lf 14564368585)) (lf 69827243663423)) (node (node (lf 87421577519247) (lf 6862900449926877265948) (lf 87421577519247) (lf 87421577519247)) (node (lf 1056825) (lf 1044923633363648520) (lf 1056825) (lf 1056825)) (node (lf 17114587295) (lf 738671706104954900) (lf 17114587295) (lf 17114587295)) (lf 3490073))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 24740957921293) (lf 24740957921293)) (node (lf 128655344124076) (lf 7822257243650597011486) (lf 128655344124076) (lf 128655344124076)) (node (lf 981897982156300426) (lf 11006148641) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507057627309) (lf 129753513033766) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403094675) (lf 8043483056850111528976) (lf 10403094675) (lf 10403094675)) (node (lf 32439284441139) (lf 7379481350381815316524) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436416017) (lf 639585917232857096) (lf 5436416017) (lf 5436416017)) (lf 17114652855)) (node (node (lf 50029859676187) (lf 7895918115857467949080) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004373065261210) (lf 8043618185729653817398) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245001371) (lf 9395650572) (lf 122610245001371) (lf 122610245001371)) (lf 2105599)) (node (node (lf 270353) (lf 6862963500321660567580) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 9395511308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 8781541973183208931348) (lf 1826977) (lf 1826977)) (lf 3162407))))) (node (node (node (node (node (lf 1204363) (lf 3424553) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 8855220867485170778140) (lf 1351717) (lf 1351717)) (node (lf 1459212463588810756) (lf 1062938032141598732) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1777873) (lf 129752305074196) (lf 1777873) (lf 1777873))) (node (node (lf 9887797112474236461060) (lf 3539297) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538124849165) (lf 9297996769550045495326) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710789) (lf 882796795087323174) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930401964) (lf 13153894450) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 29139004497941) (lf 7895918111459421437968) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579237) (lf 7527082324569524437036) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 81372987424776) (lf 14027448465) (lf 14027448465)) (lf 139654621479094)) (node (node (lf 1270064576834273307) (lf 6715371531134182948888) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094074925) (lf 9371864823832450269238) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967399051418) (lf 7453367388276404027404) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3187075))) (node (node (node (lf 10134610055) (lf 3522871) (lf 10134610055) (lf 10134610055)) (node (lf 100617059377319) (lf 9297996768450533867548) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865450695) (lf 738678859507204116) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1908841) (lf 8781559988681230073878) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 3342703) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577765) (lf 9150566932148176764958) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 13154656324) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507191861423) (lf 15972810802) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954862087519248530) (lf 7822194185559232315408) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638307680295) (lf 7822338316140471222316) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330671253) (lf 891787497708077064) (lf 121510330671253) (lf 121510330671253)) (lf 8389615707)) (node (node (lf 1286173) (lf 7379508360984463310872) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 7822338331533634011208) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 84671925010446) (lf 14832853149) (lf 14832853149)) (lf 3211529))) (node (node (node (lf 9740205152083120300036) (lf 3162439) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 57727112224777) (lf 9371927859933582409756) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 10805755926) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465768) (lf 8560181047596826542106) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819226791) (lf 7379508369780556333096) (lf 12819226791) (lf 12819226791)) (node (lf 61028197523471) (lf 1126008769299300422) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991730552880) (lf 8781560015069509140550) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7895918115861830975622) (lf 7822239221555506102288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639465) (lf 7527091332868290822190) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 129751499767816) (lf 5973401673) (lf 5973401673)) (lf 68727732019261)) (node (node (lf 8117414157133615890572) (lf 9298077831044803428376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325175) (lf 137449759055994) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 111060204470286) (lf 6375989279) (lf 6375989279)) (lf 3178773))) (node (node (node (lf 1155211) (lf 3391829) (lf 1155211) (lf 1155211)) (node (lf 128105521160329) (lf 7527082316872943042590) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 1062938033081122842) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639378441600868428) (lf 108862657576996) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 79724190736521) (lf 6641512492847125954576) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583703057) (lf 7600977385056530694184) (lf 7583703057) (lf 7583703057)) (node (lf 8781587041621250719886) (lf 16778535034) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16913465524) (lf 137454926381166) (lf 16913465524) (lf 16913465524))) (node (node (lf 101715094446217) (lf 6715317487938654404632) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064487963) (lf 8043618184630142189620) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 7453178237092054122508) (lf 1794139) (lf 1794139)) (lf 17114816751)) (node (node (lf 122606218043535) (lf 7895918118056491204636) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564849) (lf 725160913262510092) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 909808493555761172) (lf 761937) (lf 761937)) (lf 3375389)))) (node (node (node (node (lf 2483101701) (lf 3506477) (lf 2483101701) (lf 2483101701)) (node (lf 1315079681447600132) (lf 6863008536317934354460) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13691846853) (lf 725164211931660302) (lf 13691846853) (lf 13691846853)) (node (lf 1925351) (lf 8781695095570539806740) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3309929) (lf 95118293049483) (lf 95118293049483)) (node (lf 11068532865974057410572) (lf 7600977379558972555294) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551661581) (lf 17248337958) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740367253582) (lf 1126007667169984562) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 10182836931263069331460) (lf 6420223621556246741008) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11363464596172608782356) (lf 7527091331768779194412) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16174948553) (lf 82472499068936) (lf 16174948553) (lf 16174948553)) (lf 1693423836756377656)) (node (node (lf 102814874558611) (lf 7895963151853741735960) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107757) (lf 8043744286519220420662) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 108861046964236) (lf 6241869901) (lf 6241869901)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 3375425) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 7600977378459460927516) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575865442438) (lf 891801246838079508) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1621361844068098120) (lf 130851950936086) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1216014783430656015) (lf 3506545) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8707709976289488437388) (lf 9372080983420424912926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1062957275004371012) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 108864805060676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47830836387863) (lf 7379481334988652527632) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437260579666835849238) (lf 9371864818334892130348) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1761367) (lf 1062924286098292744) (lf 1761367) (lf 1761367)) (lf 8523833403)) (node (node (lf 33537051025421) (lf 7600878297068635340824) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309039) (lf 9298122893429356281928) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 91268994875406) (lf 16980353229) (lf 16980353229)) (lf 3244301))) (node (node (node (lf 110511187370119) (lf 3342663) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 7895963155152276619294) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 1157552657650221078) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 130852219371546) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842271574581174406) (lf 3506557) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16040583343) (lf 8855247895680004816936) (lf 16040583343) (lf 16040583343)) (node (lf 131405666967755) (lf 1071967772794011722) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074449) (lf 137452242026566) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026205551422750854) (lf 8043618164838932889616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120639513) (lf 7822320302841473335342) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 639588116256112652) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672121417788)) (node (node (lf 52228882915351) (lf 8855401009271242670104) (lf 52228882915351) (lf 52228882915351)) (node (lf 9371806279240076607646) (lf 725164211529007112) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587355) (lf 137448483930126) (lf 17114587355) (lf 17114587355)) (lf 3211543))) (node (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 8560118005452542083208) (lf 7527091324072197799966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1486237360290627659) (lf 747687708901818404) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104396091627) (lf 130852890460196) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114908697059465) (lf 7600743184681767469072) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686383) (lf 9371864816135868874792) (lf 16174686383) (lf 16174686383)) (node (lf 5436465229) (lf 1126027460996972648) (lf 5436465229) (lf 5436465229)) (lf 17114800359)) (node (node (lf 6789122479188201341064) (lf 8043483061248158040088) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550665754) (lf 7896107282434980642868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626341195803) (lf 7231862344203410636812) (lf 67626341195803) (lf 67626341195803)) (lf 17114718399)) (node (node (lf 8191210140627843104918) (lf 9297870667660967264284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 747686058225090572) (lf 1548449) (lf 1548449)) (node (lf 729121) (lf 1071938082557018132) (lf 729121) (lf 729121)) (lf 3359007)))) (node (node (node (node (lf 4630618117) (lf 3162419) (lf 4630618117) (lf 4630618117)) (node (lf 12080971941) (lf 7379535384781250838556) (lf 12080971941) (lf 12080971941)) (node (lf 47834058006599) (lf 909815644944941070) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 84672461881366) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552966797) (lf 3244397) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906250925) (lf 8855364983772758523934) (lf 15906250925) (lf 15906250925)) (node (lf 130306155323595) (lf 1125991177113255974) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648386740299874350) (lf 1062958370958917682) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 99516071190675) (lf 7527028265980833103888) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622741) (lf 7822257251347178405932) (lf 12416622741) (lf 12416622741)) (node (lf 1531274456747122708) (lf 7305649318299359805448) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 2040025)) (node (node (lf 120409073901723) (lf 7379472332187444281368) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 9298077849736501100602) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 130851279847436) (lf 8389369941) (lf 8389369941)) (lf 3326211))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035923583082487942) (lf 8043708243428550230044) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 40136939708425) (lf 17248190484) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 91269800181786) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 87420906365063) (lf 3408249) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123585063) (lf 7822194198753371848744) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898083468) (lf 1126007669787672644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9372026984762366017710) (lf 129755526299716) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1252047977422454807) (lf 9371729694952907980816) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 105015642742935) (lf 9371900847131911159852) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384967) (lf 8560172030501967134728) (lf 14564384967) (lf 14564384967)) (lf 139105067032763)) (node (node (lf 85837127663781805736230924) (lf 9371765728147973521432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 9298122900026426048596) (lf 8523341871) (lf 8523341871)) (node (lf 6376087639) (lf 9529868302) (lf 6376087639) (lf 6376087639)) (lf 3244303))) (node (node (node (lf 110512261243017) (lf 3244363) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335497) (lf 7822194193255813709854) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 738678859909857306) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846282987) (lf 7305658340891777351716) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854089) (lf 3408255) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715618958) (lf 7896026211044618059816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 17248878696) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818464106941382832) (lf 137452510462026) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210772) (lf 9371846788543219826704) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622839) (lf 7896161322331974303790) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 7231790286609372577804) (lf 14564384969) (lf 14564384969)) (lf 16980484317)) (node (node (lf 86441664369572614550798358) (lf 6420178592157042720796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499769) (lf 882780302412906504) (lf 499769) (lf 499769)) (node (lf 14967038111) (lf 82473304375316) (lf 14967038111) (lf 14967038111)) (lf 3408153))) (node (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 15772016813) (lf 7379535385880762466334) (lf 15772016813) (lf 15772016813)) (node (lf 120410416455883) (lf 882795695575695396) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127639725) (lf 108862791794726) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7674638256168252850312) (lf 5829873768000938803216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879653521) (lf 9371900844932887904296) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 630578717978099720) (lf 7583965261) (lf 7583965261)) (lf 16711999671)) (node (node (lf 7969822190145161560200) (lf 7379409281792660979736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325083) (lf 9371864822732938641460) (lf 12819325083) (lf 12819325083)) (node (lf 121510733373595) (lf 882782497342373900) (lf 121510733373595) (lf 121510733373595)) (lf 1056893)) (node (node (lf 270367) (lf 8043537106642709839900) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 1157532865769537548) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 9224254823753788719124) (lf 1827033) (lf 1827033)) (lf 3227941)))) (node (node (node (node (lf 9597689991) (lf 3506485) (lf 9597689991) (lf 9597689991)) (node (lf 1324087980348211239) (lf 7896044218846057807900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167328839) (lf 17248141326) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040911015) (lf 107762206408726) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707914) (lf 3211631) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12684992653) (lf 8043744273325080887326) (lf 12684992653) (lf 12684992653)) (node (lf 112713566560397) (lf 127554154201138) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 1062960569982206002) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136348821) (lf 6420241635954756255760) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148056213) (lf 7822320301741961707564) (lf 12148056213) (lf 12148056213)) (node (lf 14564368581) (lf 7305658325498614562824) (lf 14564368581) (lf 14564368581)) (lf 2056315)) (node (node (lf 8043618172539944263826) (lf 7379481339386699038744) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16980091061) (lf 8855419042361449857082) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 8707529813608332689422) (lf 8389369885) (lf 8389369885)) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663461) (lf 9298122869240100470812) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 725164212468531222) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 1062934181702942746) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96217938911367) (lf 3539321) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122137102) (lf 7527055300772736909352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 13288611910) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372022478413690945710) (lf 9224434994127162933316) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87421443301511) (lf 7822230214356251344912) (lf 87421443301511) (lf 87421443301511)) (node (lf 855785096552431766) (lf 7527082325669036064814) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14430036119) (lf 8560199052099731406856) (lf 14430036119) (lf 14430036119)) (lf 1144052860663316666)) (node (node (lf 6936696433977169445004) (lf 7822320290746845429784) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325087) (lf 88520216551438) (lf 12819325087) (lf 12819325087)) (node (lf 6376054863) (lf 107761669537806) (lf 6376054863) (lf 6376054863)) (lf 3440913))) (node (node (node (lf 900812294652502150) (lf 3457357) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128104984289445) (lf 8043564129339985739806) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 909815645750247450) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056427) (lf 11006263332) (lf 2056427) (lf 2056427))) (node (node (lf 82208726765350394861289480) (lf 3539327) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3288703017) (lf 7822320299542938452008) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 15973228654) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980582581) (lf 130857453863016) (lf 16980582581) (lf 16980582581))) (node (node (lf 101715094462613) (lf 9298077826646756917264) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416524441) (lf 7822239241346715402292) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 8707529812508821061644) (lf 14564368537) (lf 14564368537)) (lf 14093889002893577404478)) (node (node (lf 105014032031895) (lf 7379409283991684235292) (lf 105014032031895) (lf 105014032031895)) (node (lf 1056817) (lf 1062938031873163272) (lf 1056817) (lf 1056817)) (node (lf 778333) (lf 90169885884436) (lf 778333) (lf 778333)) (lf 3522841))) (node (node (node (lf 42333143965709) (lf 3440993) (lf 42333143965709) (lf 42333143965709)) (node (lf 128654538801290) (lf 7896044219945569435678) (lf 128654538801290) (lf 128654538801290)) (node (lf 1053955576194228362) (lf 11007172644) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 139104127393965) (lf 130853024677926) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10403111059) (lf 6198817656675055681552) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 7527055302971760164908) (lf 3691421747) (lf 3691421747)) (node (lf 7583965201) (lf 78074452492296) (lf 7583965201) (lf 7583965201)) (lf 17114521783)) (node (node (lf 50031738724379) (lf 8043492068447412797464) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 7822320307239519846454) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356763) (lf 1044912086343630860) (lf 138003676356763) (lf 138003676356763)) (lf 2105597)) (node (node (lf 1319071) (lf 8043555121041219354652) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 10805673996) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 9224263830953043476500) (lf 1810649) (lf 1810649)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p29135 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18327f7c40109ea124a7f6c027018d3fae0fe807f0b3a06da7f4c1f9071a01f40db478180021e040c14fe780d211f2402c80504453ea61648282869b3ea4203424b869a092a7f2c49f1fc701a404d47c3910a1f0a7f0c2e709fe03827efc11700112e962cf8fb9174a1d427eec0651f853f5e224840e974b233c3f6c8850fd9046e08d8008948f09e43084a29974a291c514818113e12e967eb8a8902fa2e927edc40b096d32ae65586c89fb3112402e4fd782fe05ec5554fd58c421842463c6610c211e6e1c8859f0e9a1e6c4634fd38c2a18427e8c01f1f953f3e03a8f289f9b01d40044fcb80da0022404c8ad10113f2614d82149f8f03fc7e2c06500111f6645d87d89f8703f4004483390660f827e0c61d1e653efe30b861090d707ec0ad80e5104f1f6445d87be8f431e8443547a38f46209a410c8d510413ef61a7870f02b63eee45e87dd910a1f727dcc391036d1f062f987d9117621fa3cfc79f0f811fbe46a87ee8fbf1f7c4344fb784a2085a7dac15d01f6052a046c08d00111c4e2f9871315b221fa7d9c005063e048402682169f6311642074f979f2e08327d7c2c9046d1f163d187c49173019c04e479d87c220cc3ce88b90e1d3eb629584129f5710147d4cf97041522ae3cf88aa90a322b44284fa781fe3ca27d2c4071f4720f44234fa185ce13fc3644f9f8722167c3898751116e3e7646488c69f3721143fd820e9f331e4c1114f978ff2210e43c88428fbf22ec46546bd8f461f7a35dc6bd0c1e1aea7cac07100113e4e30d86b49033054c00080490f0a1e9646087a4900b201440c841c832b0efc0ca81f09f230bc4108826894033e441c2838114013e464fe838f144d3dfe2848f7e9f1f019c0044f8d80ca02727b7c5f31ede14727c5c7750b1a1cc47c4c5f31f121d823b2c5f30eca3e26469887a9f0f184c79949738152029c4b94f7f881611820d0c0050339067e0d08007033d3dde28185cd1efe3ddc30684770aba104a36cc7830a1e1b625fbcbf317ee0ff27c2c40b0b5212ca7c1c63b0c213e063c186d89eff16842d18412985330a461383fc9efb25ec05289a2906320c41f04f7b8d861a4a7bbc5031eee18327bcc7611ed33da41f04f77888a13927bac06501313dce3d1888695b31e7445c4abd95b20edc55e480b9192202a7b8c2010b62025c0e24f6f90fa219e464886691071e8444185f29edb019c13f4861910a21827b5c34107c21d947b4c82f11a7235446947cf91861f3a3cdc79b116e1c3a7a3c0311e8d1f8e45987e29ecf019c04d4f658ca21a1a7b1c52b02453d863288f5f8c4618427aec6510d093d6e32186e4903b22ec40e4f598c3218427abc6250c2105be101816e9eab1574284840b08d13d4e32886109ea3130420d4f4f83fe080c4b84f4d806200227a5c3131e93093c10b4f4582423d140934f478c4a08ea7a2c55f1e7d3d0e24284709e83080c2b181749e7f080c0ba4f3d89823aba0f5c1ff077e07aa79dc0b11e4e212a79cc6571e5d3cde77688549e6b18743084f338cb61842798c65b1e5f186c3084f2d81623cae4008f2791661eda77dc66109051e2e20d88490f1621542384ce38ece186c385482991aa20a266dc6570c211e3e3db878f100208823b2c7750ec9335e3bb859f07c206dc41887e991921fa2660c77b0d8e32ae1f088ab115a20d2640c7770ef619a243bc5f310ee235443d4c4b888e109a61bc06705360262437c8d510dd224e4608892983f0c7c10c47d191461f42503c8170835213643c884c93f33c6c23a478d8f1a00023ccc01f01911e56110820d0f271fcc3fe41878026061c00087819e321f8a301c1c9031117ee00084d78f2a1e4a1f8c3f10cae1df43c184d70c361ada26bc2b109ad16163cc880489af0fc432b877f0efa1cec3c187810c0617ec30d86b50e061c142c284b90a5e0c8c26b82251982215e402841f10331e6442747b591861ed240bc84d10f2200a3ffc8b310ad0fc63bf877d0cbe0fc439d47fb8f321fea3f0c49f08250fc61f88c9c8f8f0a143c3c0011df6083a1fdc8c10f8d0fde11e821487e3180c2fd85850ace197c3c0877f0efa3c9439e836500ea338c63186e50dce1e1c19183291896188430a87071982335c29783f1102e1ffc401878b0f2a1f84426841d083e10d425c8cab08fe14ac24f8c371806061e0d4818687e30fdc1f882b10572087413f8c1f004e3c9c190829d07f61b0c66d43fb98c61e0c30183fb07e20c7c108829b038630dc60181a913f1205e63187830c060fec1f88221047a090c640831f038630dc10a8275053a0a6c66d8c030d8606a450347878efe1e04373830518c601d4181881710321e1c3c587c70ffe1dfc3c086e7060a1b9428a861519ae089411182b1048609fc640829b063e300c78f8c369e5300840044f2781f60022792c65f0c213c8e15c82249e4310d420d4f1f8352004c08a47f391821fca3d6c8c10f593c762398f1b8002215c78cc8b30f193c5e073801f00c6032a78aceed04413c4e00e820a9e23018c7864f0f9e0a101242cc87910b13c3601580089e17107c784ceef10a93c1e23984091e0b214c41ec8c110793c0e20584b09e03009c0044eff841a3bf60008efb8fe623043c24ef980320a2424581a901153bde0318ef5803e0022779c06300113bc624384089ddf230c4244eed91861ffa775c4bf083d) (q (ReplayFast.packedGroup 6 0x420a870c64f0c21437e0e580b09f373e6c20250dd847a3c4a86dc2430445436615c8220a1af19543084f6d8caa0a8c7b650d5804a0022869cf9d10694346038837b050529d623b8582936b26d40978a74a19f135c11150cd80161e22865c41b21931eac42750c7801617ea862c33d0475430612890c0a187194c03484a508fd43060118236a17f10d4202885d9f46106a3dec85d0f7942f6329847ea177233c3a841c1838207141ce8124a17316b41cb81c4a16f031485750b583de07c401380fb216701bc00450b185de1b52857c3c903e142b602b835f02ed42ae28f90a9888a1042853c849083542962188648a1470bb407c50a1897e11c284fc5d909c5313e6278c4d07f91ece3d9885aa13b1d347ce8830a13706a404590998f5e1e3284bc265089e41cc10a842b05ea415284ac6130c21424e2828f80a1230a141fb41858f221f940c2508f83de0342846c39b05d20ff2845c61d0855300e6018bff07f9318e6318c6107f942262858f80a10f122c2438d76a10b0bd436a5083860a085a83ec61920f921de0ae81248ae721dc2b950818b5212d283fc505085541f612982369ed33da43b1507b887e40aa83cc35904e141de1319075862a085a232c50d08c941ce132844f0c9141c638686e48ccb11c43328692a0df1e3482c87ff1f3d41b677e820a9efb13047be841aa0d7006c6ee5069830202c2833c4bd1069419628a9035a06a10227cfc4311f3d418e218840ea0c3111c207505f8fe63fd282ec0e90131416e18b86eaa0b340d42025057801a1e4282ac5050da9414e3618632a0a31164208504f806240ea826c7b31089412e7878470a09311242085047869e20ba822c4430855410e30b844708553fd61208ff4a077185c81d50418d1619aa81fc00f0bf51f3e3e78138a07b1fc41f0482b8fe220aa81dc447085940e6208840f0aaa16a4306503782ba017a782cf0508e140d641e8000a067004c2fd4f0b89823c2c2385031801a1e223b6c6570e861d043b6875507f93d2618a8f48a05f143407b431986320862816cf9d0e9912b62568412a057121c0088404a0470354044500b886e10727cfcf9f08553fee63a882e9fef091c7fac00f04153fbe06a800b0f1a1ebc0444fe18cae3cd27dec15d02453ee644188dc9f6b1d1436086669f3f12e42384f8b80d6402a7bec4711ed710c4242840e99af1dfc777841c974b019407e81b9034525ce224802500b523262458470918700bc7e348c18d8a22ee455887a91670ecc7b548ad875a3e2a3cdc7770f35228e0fc8ba4912f1ddc7cf488b8ef23ef2444c1f919ad221e4b98f7c910b153c7fd404d86be013243cc5951fdd21ce3bb8ff4907707e47dc47118ef21c420dac1f9036906de0fc81b68ec31dd43b047638eea1d8a3afc7750ebd037e0fe80de8e1f1de4387474b8eee1d2a072c1fd01c903860fe80e08d931dec364415b83f6056a0abc1fb02ad05560fd815482b307ec0ac474d8eee1d323a8c7770ea11d263bb87488e9f1ddc3a746c58ef61b12408c83b102120b644288728fe322143f84789905a1e223e6c82d0f991ece41687b28f5720b43d547d390f21f4a3e5c8790f951ec643c87b08f5321e43d44863915a218a42fc8ad10bd2036456880c90e322ec4384869917621a2411c8bb10452176464885c8fcb228c3f247c991461f22440c8b3112d1ebe45987ae90ff230c44547a791861e9a43ec8c1111117ce44385f290f722042f9483790fe17ca41ac87d0be51e5e43d85f287c320dc1f04785906a0f82000c78500011e263cb80008eff1e2400041d783ee075a0ecc1f703b1038e0fe80e283b707dc0ed43a58efe0e92232c20508c93e861028ff69f2307f47f04f858ef63e827bfc55d1efd06560ff81948f070d647c8477d8a123e1207cc20501f103ce10280f281ef081407b41c38402070a07ac20501e9070610081c0837f08040df41c5840207120f9c1ff03e507be0ff81ee8daf1e0c36b46d58f061b52369c7830da505de101817682e3080c0b84173840605ca0f6c1ff03d907c60ff81f08ee71df43b947598efe1d627b9c06720453dc61d08f709df701d477d483980423ed2403c8bb100d20be1f085f31ee620e21b7c3e106de20a44175029905e0f82813c3e1107620e2803c61d09c200ac21748d580c6039c04e44ed80d6401a273c4ed0bf2139a409c8d51025409603682c9005203427d4c06d1f51408e32a82a305011e463c88000a0430b24014823a9f4b3e9420d501f803a101a80ec06d01a1406e191852f20093cb679682248f7321e43dc4c8f848a088a1f8c6230c1e1dfc3be8c9d0e7a0dec1f88c8ea03322844255017940e0892450c8b311414056776883e99d715c423a4c9d99d61b6c64e5013844a135e00084d71005404600a820aa01b009c806500f9166228434b500d81fe07740a7500b81fe3c02804c41f1093000442488c30f11401e01381dd01a1227e461889ea00b215c11250038a5e107a390c7211745400621a840492b3004c04440ab9262256405589049fff188c16b4ffd814e02a452f4f19839602c43dbc0011e321eda7fdc1f902120d2c0ad446585e603d20bac69308e22164452404d809a05d2231c4630c0e11921d2c3a50eb13fe628485a30c191b1e3bd86c69fef144407a41c78402071a7fac3910e9d3fce2fa85f909693fc62ab85d30a06) (ReplayFast.packedGroup 6 0x273a4bdc1ff040625ec0988a92a44b009c0644799840a07fc3cc522397b610f46695221840a080c02c521f840a07fc90ec02b09b20322908c0250c120814305820308be4844030521b8442316290cc43100b5485e3c9820aa42b0fd41f783f907d2300a909c7150dcd075e0da81d70fde1f9a7cdc01d1f3548461fa83f904e6008c1354c3f83fe0804004819d187e00845e7520f8fb220ca906c3910e991efe3888ad90f7d101e41e87f3080e042c1064f978212041c7cb520b8c2a482638a864aa40f08141018ad1135600f44a152058f4e1dfa901c35906a208e28cbc2ad0431033e307826107fa0a648cb8280819b033400180cea403113c012842a920f241c09688f2a3ff13048044f21898e3c82413c34f0aa6056441380e2a3fb02941da81daa3f713e42ca8836a3f30d4c175822704e147de1a7870e8bbb17740f951f58042053a155c49f081d0aa62ae855508590a9e15582a707f90a9615282a907f947ce421888ea3e301bc26c847ea3df469c83f86d68db31b6483f8f80a2bf0bbc8b191a722bd47b632c84dd08fd0cde0168337047547ae28880f6a3d3141436950ed84720f0c1a883f09f43008c7d0835b042d3e8602c8fa121d9479e234842c9b6736cc8f384c5098e3a428f3cea109823a622d2c5a50eb1479614991e49b7b0a041418299052636d616383fc9b6736f46d984bf1b69479614c861904a609d411a83bb042e0d441fe51db8536476a8f1c50522c609fc149829d1f01478614e868486af0d5c1fe51df8c2a3c928eec89f1129476e13f8281227e46da1ccc5af073147667c086b6a3af0a6c14e84b6a3ab19841e583c121fd474e33083c3077643fa8ddc0750cc246cc10c821505020e4c8dd4399a2921d641cc8280a3a301d433091cba396466235ac6b50d7e0bbc7c051cf8b9618342ab8555082147367f885d30822155430651cb88261204207855d0b9a1684281860ca39319848cc8efb085610bc8c1c5cb2305471e361866aa38b122420251b785363f248d591b70431470e158827ea383000c8dcc28104fe085410c91b3072646e28dbc393236d46fe32d827e9e0b12247828408a37b0dec0d151bb8cc2440413f91b9877a46de17583fca36b16c40e351b384320d6410a51b184c208528d7c261042d46b621f8404a3570a6c7e483590431457e018915ea353035402351a78a1e1b5a8cfc251233d4696014861f05aa08ea8d1c3b3105d468674a84371d11467e10a839b042d467629f814aa33700c4217519980ea11fa8cbc3930431465614c8c37073a08622ecc5d90ee5464e1cb8098a32310dc202518f82a601228c6d1610c69462e3218272a2eb01b416480290cb6187c8ba8fa8a3130a0c1ca827ea30f0b0417c82f5046e000c13f51858cb6187c35f51838aae3fe28c0c4c508e945fe2598684a2e718940189172a2fb0dd41405173846e45cc141517b854622e28bcc49b088a18328bbc0750cc2189401890ff22eb08dc8b9c27f077645761a9917086630a0c8b8827e832b196c165861f22ea45741df819503e609fc016823b046e0cc48b8515d8cb60b2c30f917522ba0a0c1e29172a2eb176c2ee86bea2e701c40f851018cc244028b8c2f1072a0ff28b7c2370466183c1dd8282a2d300a48b4516d840a080c011825100b145ae10281ff22d30b2406351298c4244a282fc2410442417c3fe5167840a07fc10189c911e6029c4be5165840a080c0118058a2c7141435382ef0dad4586426888ea2bf1894215515d8596187c14180030475456e28786d2a2b300847e351578c361d9c3815155877e17440cb81ee869b00741a651538652433a8a8c06301ce235404d914f8742070a84ec657212917be2f285ed0bde1c941d6909ca29b202c147514b8cc20a0c13f839505e60aba85ec49d217945261d1867f0eb1451e122863521ca088a8a2c5570ac6052a66dc56502e51a76339869d0da918e67c086d50eb218e466d5129805e44a28a1c39f029b184432b875882930524002814ca28312bc207513f80ce09fc1de8280a27b027c04d82f301ed44ee093812306b63cfa846c6cb0d09096612c833304710fc61f8908c8edb0fc43b6503987e240e27fcc3f11ff13fc61f88ff09eef0fc47bb460d87e218321fec3f107f944e60138165224d44de36b86d305de0a5c13f513587e209fc11b823b052e0d4c1fe5133890a12e423f5131a2322aa2897c17d144d44b600e8f979f2e101a848c633212219aa895c4d9090544a629f842e993b22844464a5990fe414a4b6c9e7025a25b24b3c9db025e259a529ca33152205ec5ca43f187e232724eac9d514b205fc529512781ce016a892c65f06f60a023f5c79f0fd5448e25f878aa243292456b812f130d447e2958410a23b3fd488dc00f1df9434632f90d0a2332e8c0bd8a449fb300940698fd8a22f224c4295115850a19aa889c01d0809444656c8836a21f220c45e870ea21b01940dc809ea21706e407e8126a2132204335510780460022882ca7f14d604c44ba51038e462a22880c075050143fe03a8282a1fb01a424f847ea1f700fc43550f989821e2a87bc02f0a7e10b287ac3b90ec143ce8168834a1db008c87650f191060edc46e8760a1df234c3b050ed84a2017a1f8c3f11e4943ae1218220a1d3094410a4fab803a3eaa873c2a3096543962c28890a1c70dec7b95083847a))) (q (q (ReplayFast.packedGroup 6 0x1a2436a41b783fe0c440bd82051212498c06e81f504020db40db83d3068a0d3c1a48a73154e29a49308aa509fe1bcc51486f9153e17043b088dd11061b7c93241b7862205ec0ff80dd040206dc1d383ad14e628a46228aa903fe1bcc3cd8aa68d3b17f41f4869c988b0fbc30287590e6a1bf4308469d86d21dca2e2c60b07f21a9436a41b7862205ec1b6820503fe242406e81f504020fbc305860507f206dc17082db05ce275452f8aa50d3a1b5452286890d4e1a945468a9514521d0c27e85c50eb21d8c9328fb8836f0c440bd81ff036e29a49318205121207d41b6838310661f641f087c3103a1fb4813886d11a231143718a9d0b323faa0dbc1f5062205ec1b6838310661f649318107036e056a7f5c10902b63fac28e803720b13116188838302f603740ff926517831d345544a458c160fe43208f80903b00fc27e863b82b6100e0d480e486db07fc3bd8779154a498455341b783fe0c440bd82051212498c1f7860b0c0a0fe401f8a8d036e1dec3bb8aa50c722aa20dbc31103fe05ec9318205121200dc3c48845007e2a3401a81070706037430481f50402182c302902707c221b43f68feb14a606dc54e8403081632dc23484b10c760d9e32e8610836f182c3028599036e01dc25b83ff0a390c4693183f5040a07fc0fa820107f2080c4f488fd07560db452283670dbe1b74506812914760dfc1a4810b0a9e2f0452189f724c2290417388330fb220740ad8311006a00fc103918b1459290e01e82e3241e056a1b3c60507de08041b68a450eb207fc4f483ab24c6182c1fc8a43188a3e0452090290e6a44141c0837f06ce27fc506861124d227dc3158c9ea4d30fd41f783f904220abc135806704560a0a882c201040a23f41738553069e1de40fa9027117e47da814c20106da291430283ef173a1d62622c60507de1d643af8b9d8cbe1d0a3afc7351fa50db60ff820113d20eac931838506da290c1a785530ebd21c62a991f68ebf1ddc100820511fa03740ff81f50c1621c43138711116a22fc469902705c20b6c17389ff140a290484286a50d121d7c51448718eee080410288fd03ea182c1fc8f8124d629021b6c3850eee1d140ff820113d20eac10288fd24c603740fa860b07f20db439f8a2919e221c47c08cef14821b0c173875f11ae237c7ce90270e9a0d242cb8a0d14371b8451d487181ba080410288fd03fe27a44378be3007e00f4516864313ed21be102820310de21c4321805890e30814101805a90df007c0108c2303963152390c061007a2f8a2b7c6570e810db63a281ff040227a493180dd04061bcc3788a15029204b462a83698cbe1d0206ec1ff0402080c39083690de61bc40a480dd0ade0db4931886f02f628f450a8133188921be0ff8203029229cc54f8131188915be0ff82030c0a0fbc38f8759040a07d4100860b07f22a044a78ba3144226ec5ce8b7d0eee167c1c8854b0b860d141d887151f022e7c17384ff105d037638f85fd07d21dcc30283ef0eb207fc0fa82030ad615bc50d8969225e1ddc06e817d24d2441453f854b0e8f20dc438853481bb1ddc0ff8203029208140fa820113ba23e45078a1f025a0d141d8854b0a6a314443a886f0e8e1af4814879701ba056250dc1ff040249ca1b4c7210c0a0fbc38f875903fe08041b48a1b24e706040bf872b13dd286e38f85fd07d21dcc1028201144a49cc934817d11f213fc2798a230d46286a939c9690aa60d3c30283ef0e3e1d6489787770ade15ac938c1f5221d49be10281ff12060b9c5414a2583fe0804542817d144944be0ff8201225d49a610281ff120613fc2798a830d4629ea4b4c1ff0402080c4b4817d12e90da638f860507de1d6410281ff03ea182c1fc820324d23e0493783691502253c5d189bb17422e7c3bb870f87220d3c2a982e70e1e1f1435e902703a20734936cf910352055a1b4c20503fe07d41b4836b24c605ec5538aa9121249b4552526f840a07d410082031442291452188fd12de29041b4836b24db1ddc1a7855324d70b9c3ce470f917e1c3a934c71f0bfa0fa43908f870ee5499e521817b154d49960bd859f1551498e0ff8201040625fc0bd896e8e270d3c2a98712a4c3182c1fc863f1f011c860ff82010e4228a292fc0e30f3e1e12390c60507de1c7c3ac925d24b61c8281ec12d068a40f40ed525d83fe080439887252261496e0ff82010e4644be8978a86a4b317f4305806d00ea13a292bc20504020fbc1fc8f67055d495662f8beb0916319a929c11902e5494624f90fd090247c47bb840ea49f213c20d4fff87961abc7ff523d85d20aba8a7c5a7229d479e91e91e6a49b07e40fe81f711ee014c4ef524b8b961502042c0010f5a021235cc65b0d71492600a801d0925491e2d381c4a33319848cc51b5812e46d2922c2f301f1490e28f85250c19490624e8480a47f196c1688282a47b10b4281842ea4770e6c1905239839604d291bc4810a02120a91ac6510ea61d02350c6a10a0a1b5a8c8c011232148ce26289f8a4631454093522f859a0b0c1fe522d831e027a23ec49f08f948ae32a91c0a2bb0eec10c915d042d48a632c8482a44f42f42e68480a3ab19841bc91d50e8520ae01580c883b30eac1b8882b03b1404630b84470c913e4e14490108f27083c3c9822497230814100809a95431d9c7c949cf83fe080c5c88aa1025a) (ReplayFast.packedGroup 6 0x182c1fc877b0eea1ddc5e38a83145217b4543469f83fe073410089dd036e25a42a7854b0aa229f453f8a770de228a4188926f0d3e1b8437c86dd14ca29ac897838b020e0d241d988888d3f07fc102890304022774305860500ee01fc7ed8a788623182c1fc8310876b07fc10289030c160fe427f84fd150629dc188c63d1f010afe0db81ff040207344ee8593040a240c4b481f50c160fe444188350be6233c3f488670f8a1af415f8a831f02498431e8a4b14ee0b8c1a5881c857f06dc0ff8201039a27742c98205120625a406e82e703fe0814481820113ba483454386dd0dbe29f45328349071220747f541cd836e25a410281ff03ea08040be85bd11f20afc51487750622288c27f81cd076a289436e86df143a28242c6854f021620d44338516876b18141f781cd0eb20afc3a1865d0c1e081410081b702fa23e41888a2309fe07fc51487750b7a25a4305834f0aa61b1c3878629142e1a7c10081b702fa0c441da8a228e1f07d466587110ad24442363c70d040a080447c8a2309fe07d430586050c4e191438888bd11061a7e2c7858d14323c0c50e41cd839a081410081b702fa23e41888a2309fe07fc15f8a290eea16f44b480dd03ea44bc39f859119e233cc3618cef0d3e1c4c512469f840a080447c886f17c600fc01e8a170c8627ca0e6c205040206dc0be88f90622288c27f81ff057e28a43ba81cd0b7a25a406e81f507de1814344876311ba1aac3ac912f0b22220c2a9869f14491aae32b87428d3f235c7ce88dd03ea08042c8874d11060e2c2a78a090dc22872188c1ff04020afc51481cd040a06dc0be88f90b7a25a406e860b07f2080c36a8f810d12189c40487630e7e236456c8311144a498431e872113e50c461a785530e210afe1028201036e05f447c80dd03fe182c1fc82bf14461b547c085c50d46280c06680a5213a308a15fc1cd040206dc0be896901ba07fc101869f06220afc51286f30de2283c0a4812d0ece315215fc689040a08040be88f91406029427f82e70ef616f44b481f50aa61aac44187970be6205445787ef0f8a0afc36391fd01c618ac0968223006e135a355c201040a07fc1f786050b22289c3ac87350c221ab40668c1a862306dc0be82010d3e280c10288f90b7a25a42fe83e90ee60c445128553076a164451387350c2247dc37d86fd116a287c50787ef026647f234fc1cd036e16f40be89690bfa08041fc83e9043e1dcc1888a250aa60ed42c88a270e6a18448fb86fb1ffe1bf445a8a1f0146283c3f7813303b50ed60db89690aa60d3c102820102fa23e427f877b0b7a49c2188c3e9040205f44b483f503fe0fbc1fc82030de61bc45078149025a314462986c30e2a313a10fc6ab03a31abc30841cd840a08040db817d11f225a406e81ff07aa0ee40e881cd076a0ec45148a03141e17143798a23144a13fc413803d006e17ec4f98803188a089c10f869d0ece325a0dbc1ff040206dc540870f173e0c441dc83b5145217145a54311840206dc51081ff1502182c1fc870f173e1b547c0880922320e442cf8689040626ec1888ba10aa60d3c34f8205129e03740fa8a45145217243b188dd11be220c81384f305b62e643538b4a948b182c1fc86d5040a253c0ff8a8103ea17143518b4b17320b6c2e384f3105d20261f78605213a1d62387c203036e26ec1888ba10aa60d3c34f8201144208144a781ff15020fd40fa83ef0c0a0fe417384ff0e1e44643ac880903aa0e241c681ab035e2d9c58c886b006a00f456d82110f0609cc30c8f249013080c4dd8205129e07fc5408201077207440e683b5076228a44138b4b16fa1d7c01a803d23f22b6a0eac1d509fe0b9c41783e1035a06c43e187dd1f22072c0ab41d585ce07540e981cf07c21f0c3ee926c86231a7c0db820313760804102894f03fe2a0406e8a4506220d2c1a2834915b62df45b392610de62e7c51484ff0b92080c4dd8201144207fc54081f50dc21b7c5cd91190b32153c879469f836e07fc54080dd0402182c1fc877b0eea1ddc5e38b9f145244642f6c7350daa1a7c3084311836e2a9c5228311040626ec1008a21040a253c0ff8a8101ba07d41f088310fba3e744048adb007a22142f68b9a901306dc5538a45062208144a780dd24c2202427f8b9e954f07fc540820107720ec451486f316f9291610081b7144207fc540838907222d9c36f91189013080c4dd8201144207fc54081f507c220c43ee8f9d0bda2e6c2cc854f021220bc0e781568f7f1f743e18551103917b636e91190b3e1d32188c205129e0b8c1738adb24c22e7a0dbc0dd040a07fc0fa9263062205ec1c18909036e17b42f2854f0aa2154c54e8a8d154e092c1b6879b204e0b8c1738a51148a2a923cdc1ff06921b84534436d83fe234436e8bc0849707fc10083a7075a29cc3798a28836f07fc188817b040a24241c1926301ba07d410081b714a200f4171834b06da28a43cd8aa50ef613fc20183a714e61bcc553862b04961efc072424b86960b8c01e81ff04020fbc1fc807700fa06a44ea815b055e1f6c10388090495100e1a582e3007a0f8452187c308051e6e10281ff121207d430583f90daa1a8c2e28a95019a297c2798ffd07522efc92f436da4c60d2c10281ff02f62424171803d070607d430583f90eea0eb4521902707c206a446f87c301ca178c27f8763154a)) (q (ReplayFast.packedGroup 6 0x178c3948727172917be38a86448bdb1c5432345e38b8a0da406e81ff0402067c635856f018610645cb873317651716103856f07de18143ac865f0e86197c1fc92570c2209f4140806d1ffd15be0ff8201033e037463380c3083208143058605096a019c04c828508f631ac32f87431e4a0da4141875b0d5e1d143af82b118d219b463288950d86227c348447b840207fc0cf80dd06df1b6c62d41cd80323092061c1ff0402067c06e8efb039a198487f85fd0c16030c62c82c91eae13aa188c6c31ef6477433540c398d20fe433090ff056212e403a8c67040a0fa4101821b05ae487c0618c5d0c220dbc218805b179e10f4188436f8836212c4508f7b06231854632421f8d862b8a0e6c66121fe3bec3588610829b0dbc10f81cd029a07fc100819f01ba319c1888c690d861d7c6324419840a08042429255014230dc92b4311862207321b7c36903990c463b3821f973a073606e81ff0402067c2fe83e918d6073410f8773057f0afc395872515550afe8818a80843f07fc100819f01ba31ac0e682bf06222a0452e8723043e2a22188c1ff0e561c9452f821f15550afe0ff8201033e037463581cd040a0afc395872512122aac0db871315290afe0ff8201033e037463581cd040a2a044818723036e2a243898a7a839b07fc100819f01ba31ac30283ef0eb22aa43998a86836f0ac410281ff097207320a6c0dd03fe08040cf820507de182c30283f9029a1d6463581b70daa0c445548a87121a1cc455785c50d460afc0e68a6286230fe430581ff0c0a0fbc0a6875901ba08040cf8c6b036e3e0436a836f15021c8c1888a8886df07fc395872515560c4634c8fd2836f2a0c552872b155905365ce831103fe053432b81b7057e1c3c54b42bf83fe182c1fc8f810d46202454c414d973a0c440a680dd03fe08040cf82bf18ce31a40ff82050c160fe436a890b0eb60804347889d1126199c334848500fe0a140508bea8623053406e81ff0402067c15f8b9d0c160fe418886d5213a3e02188c4b9040a07fc4858aad0e6a0c4453081cd819a0732188c1ff040a242c552875b18ce0ac418881d118d10c4625c820504021a4444e88930cce19a4242807f08da0a1423d80a11acd0afe3a28368836f1d142b7414d81ba07fc100819f040a182c1fc89dd13d223dc0a689eb0daa3e0440489ef0e5631ac39f85c50d460afa0a6c1ff040227a44ee819f01ba05344f7872b06d231aa0a6c1ff0402067c06e8c67029a31a43618c65040a23dc27f82e7040625944f489dd178a07d41f786050eb21d7c38f89f1075a16ec0db89d90dbe1b8c4f689e50aa622b20dbc37f06920c041b7414d840208140ff88f701ba067c1f78605036e27bc3ac86ab029a1abc35682bf93ae03344f181cd8152303a0a6c60507de05320dbc1ff040227a44ee819f01ba1d14395856f18d503760ff820107de181406e81b7039a06040bf831108321a2415f8a290d560eb43ac876313de235c2c8838520590afe0db81cd030205fc2f184190622080410281ff11ee0afc4f584ff0ef603740fa83ef0c0a1d9c3ac89ef0b220e14879441983fe08040db81cd030205fc15f89eb0406259420c860f0bda1bec7e986fd0292279c4ed813118a631443618c4c8bdb10643078311040206dc0e68181040a07fc0bf88f7057e27ac27f82e70ef6080c4b280dd03ea0fbc3028a290e860eb43ac8cf119e627bc3618591070a1d3467788cf11a2186430b8883204e325c663854b0aa20d2c1a288048bc708040ff820312ca152c2a989e70de227b220cc311040206dc0e68181040a07fc0bf88f7057e27ac27f82e70ef6080c4b280dd03ea10644f78591070a1d3446788830a9e152c2a989e513ce27b437086f113b228a41a485ee883318141f78759173a18141f78759076b1cd43084311836e07340c0820103fe05fc2fe83e90b6e16ec2b689e714521a7c10081b7039a05fc0c081ff0b72278c2dd8a290c0a1ab4188838506fe27bc8a189d8862307340db818102fe07fc10085bb145216e44f186b313ae0ea4344820312ca16dc4f386f113da0d3c2f0820511ee0afc4f584ff05ce1dec06e860903ea182c66083e10c4e18a43e187dd13be10842338767006a331c072815b0832004c42442bf836e07340bf818103fe080430583f90daa0afc2dd85b914521a8c4f142bf836e07340c0817f06220afc0ff82010c160fe436a8f81101227bc1c285910eee03740fa90f2862307fc101820112ca15442a989df062227b215fc1cd03fe06dc0c0817f0402182c1fc86d51f0220244f783850eee1a2410288f70406259406e81f50bc613cc27e89e313be0ed435383111452275c4f683ad05b60d3c7b441cd836e037410281ff03ea08041f7860b0c0a0fe44b481cd13ba240c2f682bf144a0d3c36385e309fe13cc27e8a8314f629dc36a83b50d4e18e43448a2914ba44bc1db82db07223da2363c1ff039a06dc4b4820113ba0afc51285530bda164c0fa86c7145216ec390c883117a47da363c1b712d20afc5128553069e17b40ff8201039a27742c981f50d8e443a31dc6bd0f8a18ea363c1b703fe07342db856d0b7229fc53d86c70e271aa4387c6ad0c211b1e2fe83e90d3f1dcc37d836719910ed630583f90d461b5215fc5ed03fe07340db8201076a1a7c15f85b70b7629fc3788a288bdb07fc0e680dd0402) (ReplayFast.packedGroup 6 0x8140ff81b7035605ec48480ab0bfa08041f482e105b60b9c4ea8a5f0d5a19cc33d81d5057f1a943a0877283ab08140ff81b7035605ec48482e70d5a02ac10082e113aa19f4548807f0cf61a4439f82bf1ee6302a0d6c1ff036e06ac0bd838324c607d410081ad0bca152c2a78553153e2a742e286f10f3628a4813836d0dba49720d6c1ff036e06ac0bd92630156198c10081ad068a0d3c1a48a730b8a29a43798a290dbe1a44932925d10e6231446987610b821be454f41ad840a07fc0db81ab02f624241c192630156198c30481f50402182c3c2902710620f84406885f115623443f487dd0f7e2a340ea840307ba124c41792650b3a06b42cc8a5302b62a7433c803508161ab423486270e4d124e0db81ab02f607fc5288a8d040a24241c180ab0cc6182c1fc85df09921b1435686410dae124c348874f057e1a8c3528ffd1529124e10281ff036e06ac0bd89090706498c0558663040219ec33c89d5152201f41488fe9092649247cb44c9814607fc0db81ab02f602ac2fe82010c160fa434484c9152a13ac2108423153e170451487119ea61dca1eec1f503560e0c41881d5204e23443c288ab0f3e08140ff81b702f6242405586630bfa08041f4873501c2177c03e807f13aa294c33f867d0d221ab43a783710e3e0afc344877283ab08140ff81b7035605ec48483830156198c10084f909fe294c356867d13aa01f48a641ab836e02ac10281ff03ea080430583f904062a044dd894f03560f7439985c50ef2154c91a870f14520ee40ea8b9f0e22189c36b864f0e962e64350c6a10c211d2e0fa81b703fe2a04102894f040626ec39985c50ef2154c1ee81ab040202ac91a870f14520ee40ea8b9f0b92198c27980a70e6a0b8458c867b0d22167c44190ba8e6b1e14417879f03620382388c7790cc6225c3888ba3117e19ec81382e116311cce0db8aa707ba06ac102894f040626ec0ff8a810156198c0fa8201246a1c3c51487750e662e7c17381d5204e17942a788d117361d4436e8ba28e671aac05543dd835608144a78203137607fc54081b70156198c0fa820107ba0d141a783490ade17145b386f31452172436f86e10d222e6c2cf854f02121d4445188cf00fa01fc4418b1914a613fc33e8b9e835706dc05583d707b20e340d7838903560e4458c8b67174619ec5cf8733040a253c27f8203137621ac2a7855317361b842e24733963202ac33b8b67040a253c10189bb07ea0fe401a803d007e2b6c5c9872b84223e0c13947298ea213e4869472785ce13fc65547238402081447e8a21036e02ac17082e713fe19ec356470f8bfa0fa4363c36f0ee51ac633c925a8d3f13fc45d8f8481b707fc10081b7015648d435886bd02fa1a7c51485bb0eea0814481859312d207d410186dd0dbe04a453e8a650a9e04241a480da8d7b06dc3588969015648d4331820503fe07d4100820311f2277434f85bd14521dd436386dd0dbe04a450e8a090b1a153c1a4810b01b730f42b88c310a2e194c0eb886d10ce2f9c35e883501b6056a363c1ff040227741dc85bd225e496c2c886c70e911ac60559235036e198c0ff820102fe060434f8a290e6216ec1d686b113de0e14371c74b0d8f43bc46246b183fe080c10089650dba1b7c09489e513b21abe0858c3c8d5b07fc1008a4102f62a92355c60b07f21c541b786d68d3f17f41f487730dde43822e2c1b70b8a2e82348c1b703fe0804898464787f20fa4140827d00da0b5a31cc29d04f917160ff820124cd15be0db81ff04022df4535817d141d11ee0348480836f02ac91a81b688331374914437185ce1b121b7c64f1e5d0da617384ff11810a2e2a9904683b3194c0ebc069094a12020dbc1ff0402067c1b78c6a836b1d9c355414d8fd6039206ec205040201a404c40c384ca0852055c1b50ade07fc100819f01ba030c20c820507de181414280a117d602ac03e8a331432053438f872b0eb228d20a6c14d0ade07fc100819f01ba030c20c8205050a02845f580ab00fa28cc2de8a1918ce0a2c63581d90cbe1d0c053828104fa28bc3599258815707fc100819f01ba319c2b78205050a02845f5828b018610640a685fd0c1625344ae85bd036e31ac0ec80ab014613947f084e8836f08141f786050e3e1cac3ac895e815705340ff8201033e037406184190ade08144ae85bd129a319c14280a117d60a2c1fc8c6b03b2197c3a180a306e202aa0dac56f03fe08040cf80dd18ce030c62f8419029a08142e28c57186e2fac0da847b18d60da43a2866d112a226477687b110b211cc23881b711f625344ac859307561a420dbc4b903fe029c0db8c0f204a486a0dac0dd03fe08040cf80c318be081461b8beb0ade10640a683f9040606d40eb8639137227144b585bd0c8e0e0c63581d90cbe1d0c05180a513420dc67ff861083af004c84c8958836b03740ff8201033e030c62f82050ade10640a683ef0c0a1a7c31c88fb129a25742c98383036a0eac2de87e703ae20a4096812f06e225144ad871f0e621cac37f875912c51a7e2b781ff0402067c06e80c30832053410189b9138a25ac1d585930c8e1a461c181b506e220a43f3464787de1814101871f0e561d644e34639847a0814101803d179e01640018005003e009461f8c0f18ba04bc78545e38696290a2e2c1ff0402067c06e80c3083217141b48c6b0ade)))) (q (q (q (ReplayFast.packedGroup 6 0xb8416d8a2313fa280c3208673039d03660ff8201036e02ac91a870f1452035c4ee85bd040a23e406d8969069e154c3bc866303ea074c0ea8a2301b20f6417089fd0cfa19ec50c8729225d036610081f512d2081447c81ff13ba16f40ea8a230772036427c81ab0d6228620eac2e709fe03620e9c1b7015648d406b856b19cd073e1fa83f9006a09c4115861081b303642f987c501c506ae102820111f2198c0fa85e709f2286433e8679140244bc81388d10e9d05ee3158f8481bf07fc102890303ea189c32080de82ab00fc27e81058c7617ca06fc69f1505036e08280d7036e037c0be81ff02fe2a142c980ab0cc6080430583f9246a1c3c06d8a29225e16ec92d83910ea22314469815507aa49bc3b1863f0d121b5a0aac0df036e035c0bf817d03fe2a1406d912f0722164c05586630ea223144698201246a1c3c514925b0b7605541e9876082ab037c0db80d702fe05f40ff8a8501b644bc1c885930156198c3a888d1040248d43878a290eea07d48138155076615ba0aac6f721ad041606b81b701be05f40ff817f150a080c4ba82051206164c055866307ea07d410083e914960d2c171803d246a1c3c06d8a29225e1dd492d83910ea22f8c46588d10fb2409c44283b314fa15bc3708a65020e05540959165067d037e06b81b70d7a07fc1008a25030227b206bc1b70156081410080df144223f408282e70d5a035c35585c481af02ac06f8105036e0804510820511fa0b9c35680d705c227fc33983db03fe27a4101896f0aa605ec0ac812d025e285451e87010c2105ee06f81050e461a44100820511fa0b844ff80ab036e288417386ad0cfa28cc2cd84f907b20f7c0ff89e90cc607d43eb87d91f3a20dc3a785c7035628da06cc1cb03a61f040ac40d78402081447e82e313ee0b6c50282e113fe080c4b783f50c160fe401a803f01b2035c516864104e609c436b82ad05aa2f92082c1ff0402037c4f4820312de081447e8a21036e02ac1fa83f902f604140e581cf07ae0e041bf89ff141a19dc36f85c50aa607540ac8035007a00fc4fb872b14590756055820101be041405181ff13d2081447e80a5140a029c51b81db144206dc51481d503a60eac87787d483b717f41fc83e90d663ffc38841cf839e075610080df03fe06dc51081d50155041610080df144206dc0ff80ab020a075638f870f0e5e28a2082c17b0402037c510820312de081447e80ab020a00d401e803713ee17ec3fc81cf07020dfc4ff820b141a19dc3c182111f5230420e7c2030402037c4b7817b039e17141a78779144207fc4f483ab03ea20cc56c82030402037c4b781cf10e217120e7c2030402037c4b780ab246a1b7c36e8a0d147604a435741058402081406f88fd020a038c3dd88d30f8628840ff89e90756080c4b781b703aa1714413812d025e073c50a8a3d0ec21bfc51441d582f6080406f8a2103fe27a41d581f503b60a2c1f0837f03a90a2e10081b7015607fc3ba8bc714521944125c6ef0c21076e101820101be25bc1a481d58dbe28320d6c40b196d05ee10080df03fe27a40db81d5145205ec0d685df14421a441c283ab0156198c37141d5840207fc06f89e9040a23f40ea8a3703b6029450286b30d39076e06f820103aa28dc348817b0b2e28ec0ff81b70b36294c2ef8a21070a1ddc08289e90756080c4b7820511fa07d481e8a150de617141a7878507c21e7c3f880e303b600d401f812f145a28f42108f7e83ab080406f869102f6165c51d81ff036e166c52985df14420e143bb810513d20eac101896f040a23f40fa80a7207a285437985c5069e1e143cf886301c6038401a803f00ee28b43be8f7f08d6105426541ad8d2207fc10080df144206dc05585fd07d21c7c39286c7145105ee10080df14421a441c28777020a07fc4f483ab040625bc10288fd036e07d40bd8725145206ac51b80a70b8e40f41458a150de617120d5c71f0bfa0fa40ff8201036e1a4406f8a210e4a28a4389877282f7080406f8a21070a1ddc08281ff13d20eac101896f036e02ac33181f50e9e233c4689027068a0d3c1a48a150b8a28343798a290b92220c2a78a1a820b080406f8a2103fe27a41d5820312de081447e81b70156198c0fa83f90be2179c27c84ff09e6294c3568a370cfa19c433c8691140204143a788d1204e0d2c1a789f70b8a18fc3504105836e17f40ff820107d21c7c3928a290d461dca06fc1b70156198c10281ff0356498c0bd890903aa0db40d683d306d60ea412585c50aa60dc4348926510e6232c46688d10fb21e7c1c1815b0c7605640d4810509e63c6406f4383836e06ac0bd81ff040a242493181d506da06b41e980ab0cc60dac1b892650d2221cc46787bf151a233445583a914be0e9c5398035007a29448fc86270c823e143564371836e06ac931817b03aa0db40d6824b0b8a154c0ff8201075a28a41d48a5f074e29cc1028909070602ac33185fd03ea182c1ee86ad09fe100c4ea867f152201fc2ce8371115e1f0c430888301c2124426180a308d62a5435984e886e308140ff890909fe17f41f4837109271a243b986fd1e49100e27f807d051e203c40587c3115203943648035007a189c8fc8a5087bb17f430583f907d21a9436b91df0ee50db610281ff036e06ac0bd8909015608043bd87770d5a2aa433c867b1522028403f8bbc83ab) (ReplayFast.packedGroup 6 0x4162351c4b122791a861e587048d3f0eec1fe45e38932178a12bc3fd0666095a34ec7670e751a46011823884af095c11c41ed8ba207b233dc09b0742027233bc3c903e519ce1018201024119c617680f683a7019c0e946478596462231dc5a10b52120231cc435083918ae3d58890899f01a4267849908fd18a614291c28be71c348ab435780ce338c0e9835722ad17c6012844f085917be1b282b1050517b621b82412259074e14f81d28bc7128c30645df8b0e02aa2eed1830905171e242843120b1171614a82c504fd16f632a91348b7707ec81e45b38eea22ca2cec77b0d3d166e0fe85e28b23185c84b4109868604222c5c06924a116261288fa08adf07f48fd4407803a101a2b5c3bd236d1476221917889ff01d48a544f3a2e63d1a265c0ab0ed913260fd888a839f14040e744c3893a489a249c0fb1e5111f6003922c8807002c81143df858e45ba1eed1771e8d0f6e32a863887b318542f743d78c2a17b21eac55f24a50f4e0148fae84df194c920426d84de0fcc13643d18cae2a821e6c29d24550ee6037921c875b01a423e43aba2ea469212cc61504b10ea6036916a832b07fc0ca43a780da45a21d2c2cb23090e4630b9072809b080c02643858b3e21ca1c1c59f1075076e33081da82fb00b40be40d9878203621b8c3a123690db6036923e86d701bc90f43698c2e4802171c3cd0bb90b560389124857f0d8c66d428f8b5e4522145c66121fd093e2b190ac845716cc1d24227847208ec127824d1b6907d61af817283b701d424041d7874616ac3ac41d58636084a0e9c65f22f9074621a9112839f140c20741b7898e0ae480241ad87ce0fcc19f41818b1617d42c4417f914220020bec623218905ee156821482ab0fcc1f6832082130edc2a58131043a04160ac832f10421f5206fc60f01b71254207850308fd036639c85cf0ee5035e310919a815707fc10081b7020a28a406b80d9030205fc05580df01b616dc4f386fb1ea61c3a06fc71f0e1d036e0ff8201036e041451480db01ae03640bf8203030225942a9820511ee1de405586630bfa07d41f4810907a20e9c1d489db13ae05ec06f89ef0e9e233c44184f909fe27844f58671057d037e05580db0ef206dc06b80d902fe06040ff8203040225942a9810907a2041451483a713b60ea44eb817b02fa20441ea820511ee198c2fe81f507d2037c43d88ab02aa27840d689d50cf627ac2498368835b0204147415581be198c0ff82010cf219d433f815513d505ee0ff82010b22163c4f789e10cea07442fe83e90ee61bf47a94155840208140ff88f702f61b144e98689044e191a084c1ff040206dc0828a2901b6035c06c817f040606044b2834f0aa6081447b87790156198c30485fd03ea182c1f48109116205544ea838105c205f42f385910b1e16344f789e113ca19e44f587270d8a189c314868913be1dcc2058f530357188422f417d91a2198c0ff81f5040217cc3a780df13dd0556100820503fe23dc0fa81550be613e427f89e10cfa27aa0aac1ff040205f2084c0db036e035c06c817f03fe080c100818112ca0d3c10288f70ef202ac0fa815513aa04240bec5910b1e27bc33f89e0821306dc10081ff01ae03640c081f501b61de40bf820511ee080c4b2834f02aa27542a980ab0cc60fd41fc810913de037c43d88ab0cee19ec4f582e70d3e05ec417862713a60dfc4ec821102b71844311826a82ab0e0417090268213036c0db80d701b205fc0ff8203040206044b2834f0aa6081447b87790156198c0fa83850e9e409c46782e705c2220c4f589d509f219f44f0410581b606dc06b80d902fe07fc1018201030225941a78553040a23dc3bc80ab0cc607d439885bb075a04144f78591070a1d3c46788d11106409c27c84ff05c227844f5867d13a9041606c83ad01ae16ec39880db036e05fc0ff8203040206044b2834f040a23dc3bc80ab03ea04142c789e10cf219fc4f589d505ce0e047bc4105815606dc06b80d902fe060406f83ad0b761cc406d81ff040608044b285530ef207d47c440df840208140ff88f709f213fc4f0867913d5036606d877901ae06dc0558663040a07fc0fa820112d2154c1a7923501b205f42c989030e1e28a42dd80df007e13f40aa810511060f6417088cf0ea2275433d912e81bf035c0ff8201036e02ac91a80d902fa1c3c51485bb040a240c2c980db12d2154c3bc81f501be13e439040df81ae06dc06c817d03fe29dc10080ab246a1c3c51485bb0b26036c4b4834f0aa61de433186090c160fe453c80df02120ffc08286710cf244bc44b862708be3cd436b410583fe081448181f5150649bc27f8104821307fc10081b7015648d406b80d902fa1c3c51482051206164c06d8969069e154c1fa83ef07f20fa40848a7d081632dc2b8925b194619d433f81d713aa01f45fb41098212056c28e88670fad037e0ff8a7914ee081448185530ef218243058035007a00dc525905901be21c423488b70816219c53e81090a3903660559235036e035c4b48205040223e406c803f006e285c0d5858f0b1a15ac50c9059035a28720d5c0d7036e07fc10089dd040a23e44b480ab246a1c3c51483b90b7a036c1a785530ef207d40d58871117a22fc441902709f213fc50c8a230cfa19e450041ab8402081447c81b701ae25a406c803f142e00f44f980ab05ce)) (q (ReplayFast.packedGroup 6 0x113c12d82370c92017428990b08b23231c2c8469b9c1203ec71745918b22289442988b3129a240c09584870d361bec3e7c265089e27dc53086c68df72974522469b91be38d22c8c8530b221f3c344869b0df529de2b8847293ef099410b81170d8d1bee0038cd30df6005c5218d928f9f289442988fb1cd6397c7348329090e297468c83690be212e4270852f0f9d16464298a8d0cc60014548859114ee27dc0088d2b152b1b6c7928d4a95233a8c36d8f251dc12a3672f8a898db63c947384a6594ca39a2531ca631cbd1a6e54486110cae1a6c54686db1d362a1c6954a8d9dae2a1c6a54a898cc6001476a85911a922a1e2438a5c8df7001437d8ed0950b1b6c308865d1d0128964638a2495071c5410c8a818dd6075e0eb86e694ff0d9c4064a7d98c2294471b4a7b87fa48bc53cc37704f529de74d8a1f8db6287a535cbdb14a23482534ccd31cf6297c6a24a659da233245288e7894c71b6c308865d1ce1298615f864a94bf467c860825121d208e410b82e90786480c1fe4a5d800a00448374a538e2a1c0a34dc3690d360e42513c487144d294683e8253042e43b410a4a4ba4060fc24eac7090e0627542174a459a2203f46834a438cb6476a520c5af096d28ee8ed829b0d8928de14c8a3586360862517c74520e1285616484f293bf19744ef424f849e05f450a91290bb642ba513cf9f0809214e310885290ab20ec7534853918e289c4298e9b1cbe18843088a2d090e001442a8de890a7289c5118a2f0c42214c36d86111e4a28ce32d8ee690a7214c36d8f2510ff382c07e8e5090a71b0c429853f090e00140bc810110ab1b0c18f8c1f042e0a1411e866b112a226443f88591f3e414a429c487000a10b42178431097211c442a885310fe224c8484a2f8db628747384a238db6288a516c65b1d4d289e3108a25944a289c74d4a298652404a513c6db14461884512c48700362772511c621143d288629f8100943f3c9476b4a1d8c423c9250dc4dd05a213fc0654a19897212148cc4a179c4203ec6fc4a15a252093c062817c869b2354142834c941f090c4f84a0d9dfa2102127c33d0a7e43dc11c824f02911e1611e82850f0928264528f7a940b17ec40189da9407005c6b847cf88e236ac42a81cb0f9d280615c8f7a93ff004421f905893fb10fc8c744df8a76137c21749f7800a1bea4f9c4b91ef527c626b90d893df40fc12387f9108127b642188591f3e444a4f5c58103b127a62c0848084af0b0412b46958eb61a5209bc151026d279e8f987d684af0b1c12b49e589723bea4f1c4c502e9277e378857b0aea1bf23f2c7e503112776002906e8de3120c3788480889b14dc226842c93b70ca479149d9a2aa40724ebc70913ab0f1c2ec49d38a6e10b24e3c2891fdd27161b8819e937710f40a98245009126e612282208fbb121c3ee4991898227e24bac24320d905fe361817e92d338d407f8e1892cb09fc35b86bf12c70bd484944398d86213c453841b1ef61a3c21c90f08c070b44301495f9c3e03ec6f9495d9c3603ec6f04603800a001c141901d06ca180a4adcde101fa38da4acc4c11e31253e71580fb1c09253672580fd1c09243672580ff1c55242e70080fb1c45240e70080fd1c9123f68c9871291f7377c07d8e1891f3381c07d8e2c91bf03f46ef48dd9b5634646b88f1705a239ba46cc7890982235e42d847091a3216c85047b18f621fe2460c727048e1e9c3fa88409053005c41447c78f8e0b5245fce1d01f637a245ed04d011522ee70e80ff1c7522de36d8e30916b10d443748b3916603f407d8e169167375c07f8dd89163359407d8d5c915f176c0f748ad8972400a454c7eb04861ff43f98840914737a407e8e3a913b123c144808a912f090c90b90ea9117123c81a488987420a02442c885002e004c6fa48859b16006c6af487390e6005c0098df690e7363400d8d6290df123c82c486d85ea3e0240ac431102921ae247900090c73cec20d4861898e0ae478c485d803a41aa424c5810905210600c830b041920ee36d8ee68f8b10dc3e24837886220d615890168d631d143584829886a4162413c30b0f0d207636d8e70902b034c02e48119d0e203e36d8eba901b3a8c36d8ee0901310d4427884503a3106c89981d08fef131c80447f18e1a18d23f7c20b0c5243aa3f5c32921b51fa607380588fbb10d43ee47e7866608ea3eec01b20b11f5e12190528f8b21748c847c1886a346a3dfc2c902f909ce11b823b06a609ca3d5c41b22c2414a3cdc05b0f2f0164218823d1f551abe357866a8f0b0a0411c836506460c0a3c1cdb70efb1b6c6e7474f81ce00143a74777886e106a3b6c43d21961c9a3b1c43d214d1d7e243883d23211d4621e8cd68e9f449c0fac1f500b91d2e2fa860109c505ce0b980588e7f1e2421b924e8e6b44244204733886a21740e84731886e35120bfc69302fe43aa397c15313211cae12182471a411ca600780191a091c9e00c843d048e463a392c3c903dd1c8e165823a82e705bc0b9856300b91c862fa85ff0a811c4e04c809d0b62070a388c29505011c3e30485408dff06e409146fd80d2178c30684cd08fd1bee243906e8de718042d4913c8de313542f146e3813240bc04f46c7800a113c02f46c58402081404c46bd8f521fe2358c20f0cda1abe44087f68d5b10d485346ab837a0a7c04c46a5886e) (ReplayFast.packedGroup 6 0x3ece7d986610c223ff47ed83ff0c1618148eb83f507f21854908826b24413ff67ed8fb300ea441a7f8c20503fe48927f5c2b114513f6e7d983ff0c1618148eb8285090a3f6c5ed8075001200c40088c7f1dfa3fd464642fd85fa08927edcbdb00223ee682c843719793ece1ff860b0c0a439c2584faf848e09146374fab98363fbc6014fa1983648547f78bda91e3010c4784f9f8036005c5f3467387fe182410282010c16080c18f8fb30ce6303c02d845f1f3b2a6464d4f9987fe1824102860b0406001402d805919b209942c8845e9f2f0c7c3394f918ace0d940554f89818e033401584e28f370814101879a9f0b058429181228a4f1484293860c9f0700bc8ce4f7982d604927b2c3611e970bc41384f07803e42ca6c6c4891e0d08d6209845e846708d4119860f1b193cee36b836f1f01052e013814a9e6b00840a24f2d80d200220c5c18b03e13c8e2d681be99df08541904093812633ba07ac51301e93c5e033829b04f53c56149825d84ba0852785c3a107fa0bc417980589e07189452f4df58892447a6dac06909251e5600e86ac8d3f0d4434f45ad824204942d681c4859f003c1208794858b0b3c1624d8d80060a0a6c5c5050d4e42c26b3c0751abf198413f46b98c361ae2444c0711112066a66dc24d19b522be06388af0195346e1578655050533ce014823299e316b40e14cef8b62071208ec11d038503d617d80f499b70a4c10a440780361e9412084070091331e04d8507017644f2089c153001a044a34ec6570d3933062d085550b96183265bc48908e532ae8c1849b1fe2120a225c44b20fe1912378c2e90de125d614489748c5309047fa86290441325e2ed84ea94f70c7c10b4a69a46e16c425b45c18c2a29a22ddc06b14f5095e311825687630ec42dd40cf84ba033a2d9c5c10b6515de032857687bf008c1ef49bb801a26ea435c01710d516760fe859c9477019c51d4a5f8046297a09ec6170279177603785dc98d700348c74a4380ce290a2c4c3f30b112f3e0368bce8477188c11d44df8056137a226c62108991c8e30f87228d57019c355471180ce1c42323c65b0c8d171603385c48987194c2614c69803e449a4f4c07313d121260398848854301c415044cf8cb2133a2f8c6170be10eae31090f687530eac01483a898cf0be41ac826898cb00ac85946f1834a0f2416b45778aee15f437846fd8372066a2bbc6f10aee1bf2630c0291f95317e01280e700c6401c27080c91e2e175c3924c5d8596187c11b4c5ba3c61ada62cc4b905623cb2162c2c507f9285601883a900da285262ac2b10df531363a9873a82231f240884bcf8c4600a416483a90fce2f3a517c243145d311614e8c1e987f113c3254c3d8a1e4212612c61906cd1a4630c825b0d21308e03391da98233cfc2ff81c4981f099410b4c0b8c2a0da42278a6897ef01b41404bcf87a60b2411d833094d701bc26c802b14d52f1e25f841a955f2abc4fe4bc58ea63d925e0c3590dd52efe7bd901908351a1e32f86869477197c51d4bbd8ea61a0a4feceef1dda106c4fe8220976710d40e8c7ef109a210c0e843dfa33e45b412890e905260f7a343c75305461a1a4f4c65d13d1212632e88488ccf1b0c333862e826f072c09b42d38c463c9211dc33905a608ea1efc3df07f92e8e1ec8ba18c962e7e17c86d49737005c3c44a518c3229425ccc7150dc92e5e1dd837c972b19647974b938bf61fbe3fc88030fdd2df630a88c696cf16143f74ad98caa2b62150c65505420dcc1404b4b9e2a1dfa58cc23d24112b6e17b80f693fb08f48524737803627f20ecc2a31ee6076425287370d0d2b6615184a50d092abe360869289af135c7914a5b8ea61bb23e7c3191e960ff2363c1cb0572296a09ec7cf0be2099409e86c6955b0ffc0038655152e0a74302860b0d8a45fa555c6db1dad2aa636d8ce6948b2914630418983960622553cf251dc92a5e32a8a96954b1b6c7724aa18db6352a54ec5530991275631089d4953318842c886db0c22287432a8ee4952f001c14e91b88bbf0fa430283ef06fa177a127c621000a03ec07f824e8b2318842c84a2f9f32082a2c8c8c70b21235e3c484c511ad1abe357820a943f0a1415888968ccf28bc3334591943e164474d4a1f8c42287a546cf99108116463108590950f28747404a1f8b22287a3f7c2430fdd2a162ea877294ff0cf40804a27908a216c51345ab8e2a27dc37385ab0a59277600287e88b23121c2c8801d13b929f6191814894d710ac2ee842e8fcb072c3f2879093af275c38146b1860a1ac2534c71507b2192c17c905494cb005c2fd4a638b5a44f2530c65d09050c6614c831894bf45b452f4a5d8d864242512c2cb0cb613ca4fbc7150dd517761b584d90bba47c24a6c7891121240e14d8c1e9117005c445485385360862416c82d103d1bee32f82828b2318844298005144a164448189f70df625344ad8a7d14a2291607e8c3493ef0014522894e8df7240c37d859110a600140958a7f0f9e29ac00889f7150a39ca4fbc00507fe41f41298a5105620854302860b06d6306c78c91d709724662481ca630df71644429800514ca16445128853000a1bec48189f7148b25745288c3501f6311a4fbc00502562a1c3e78a6a920700145438a688df716444298663000a39ac72c8a871a320da4227825b0df608dc35386488df7))) (q (q (ReplayFast.packedGroup 6 0x19ce4a68037129a061460d83f507de0fe41f48c6300ee07fc100807105aa0dec142819b1fde2f6c5f9829d1f3106164a6842103fe08041018be90f1a1f8c01b8673030a12244bc8c0d035227844b5812f025a3c945188701142125e6244842103fe08040e589e1035230d20c2c4211862305c0d481cb03063e440c24673929a2fa4664803700ee12244bc82850ce600dc5f9cc7f1f563f6c5ed46738ce63e824bcc48914ca1fe41008203178a307c81a90590a2a04a41828c7f0862108410281ff04061e1c1068289047a308403081cb17be25e401f890497d32ffc5e1c0670f312e462b88f1c955b15c43f24a4d80de47b20c2c1cb030927d62fe86051ffd25de10282011fc525365548c9a810b06a40424913859646fa44bc617118d1e663cc8b9090570fd41fc8fd104e11ede3db80ae8f331e6c362403780da00da387c4310821170e00c894c884305246234037840a080c01b801f0f323c94210842300b5108610281ff006e007c06382d10c160fe48ef86d705621e6425c83a70cbe18241fa82032442337c11e826b00b610c422f842119b20a7424e86848843108411088030ffa213443e841b198a414c6614421991232545df8c9087630814101845900b5046e1bd8581015501fe32f8fbe806f197c01b8fbf040a07fc01b802b018e0ac406484b910560dac5ed83a700fe046c64a8c6f1922003c2fd88a51ef6324c167c62121ad046e10281ff074e2f6c01b802b06d620ac06380c9097201fc64183f507f209c4158811b07621084639800f193e0b3c639442182920fd410281ff07d2080c194833f130e2924489812f007e2b5c2109206876305241fa83ef07f20fa46278c41001e0b3e44b82850d89046e32f814907ea0fbc1fc83e90236313c5f48c4100162e4a08dcc8302362fb4007915317e1046e00582b1169501fe30583f907ea09c415882050402181461b82cf05ce12d42e1807f0862103c08d8ced087e32ba08dc431081e081410183b119963014005848b0236010402188ec876310fc6518bf3076232ca2e1cc9519222fbc6458c9307631b0c245817485cf0a7410a407f840a080461b82b100fe301400585fb100608941948c9e8237454c64f407f840a080461b860b07f21b5c1228221100620043d48859114231ac03f8f7b199e2324604407f840a080461b86090c16181408d8469096627d456e807f17e6301c556800880ff002c03f8046823708141008c370c16181410b8215053a30e425a811b08250b3e0a483f507de0fe41f48c43189e2fa4122800b169500de5ed820503fe0e9c32f814907ea08041f7860b07f20fa465e90050e1e310c8ef8271189e3ce421e824518a61b5c48a89f515c61b0c6288037188230dc14e8be900fa2aca01bcbdb197a0fe41f483f502920fbc38791df189e10f4102865f200a07fc1d382711886091448a860b1e721b5c57182e70406262401b8a4d18a62f0c05187ef109a0cfc20e841b182a170c34583b1059e0e1c44b470fa3be32f4911865f200a40644bb81490bfa1c3a80cc20503fe0e9c809c14907ea0fa419f50058c12182c7e9846699bf17f410281ff0c16032466f80c69fe348140234faf8eea20ba0a4c1491935339e0388fb299bf0b442714c8399063ebc6484c83848209146414a8f814a02a45474cb9803a0832646c30b1e3d305630483f50c160fe42338271240d2e2624e840e8f1f1e3c0574b81801e090477f4a219e4a107a499c2410441177e2238410883f17f42ef4149840a07fc10186db12662f6c67380211702016402d823d086228840a48323067a107c65e89731532329a20fcc8d01f630d400382050402088c79c841f1006337c009801b109a2ffc653841b1fca12fc6644a218db6339c169893317b61b6c6738b8101fe03ec5108cbd1e72008461a8007083e004c00c8bff147631fa5c0c02103fe080c79a814706460cf4297853f191a32f4549c2050406016402d823d086220124d1c52f19ad24ce36d8ce71266268c545ca1d1979268e07d8c35001a00140038f3905a6107e66f820503fe32344d18c1b1fe2031c25c82b1083d268e5c084c7083f107c3bf49338db6339c01a81ff04062a2c016802f004e323465e8c1b17022a4c0a48323126642748ab8cd324461c348a34933983632f464685fd040a182c1fc83e90406337c16b84eb098e24cc4d1803f202d2a4e36d8ce7151600b4646802718362e040178cbd0a5e2a4c17f82cf18fe3e5c79c8c3519be00343fb4b818c160fe415882b919be186c3b38657213a0dbc8ec4a93997a32340db8f3919bd2a2e0ff8203028a051c38086db1e4a339a34cc61b0e0a1a643224a6d99a633648e38cde92ef07fc1018a6d135625dc09989c094db2a2c5c0812f14d92a2e098812d151500ee2fe860b09ca07fc53e9167171204b45494039840a080c01c8913006e261a01cc205040600ec01c88e894fb29f465c8c15198929f626084c7199d107e0ff82031dde3bb420f82250a5e29f2801d03110b520ae10281ff09c220aa7ffc58301553ff62b3918092f707fc4bd8a709f73081410080070135305625f84c518293ece2fe81ff040218140ce819b06f6160a7d5c3f507de0fe41f48faa8f371214305860507fe475c7d982850f3631fc64d801d15323ee45ed479b800a1e6c63f4fdb803a08141019059000210c43f990dd00c1) (ReplayFast.packedGroup 6 0xfd40ff860b07d20dac097813101ae06847e085c7067e24040e6903b036e11d20e6c14907ea0fa419f83ef0c160fe413886d70c120ec40e68321007a0b9c3978be0834303741008205084204c4097820312e614bc01d81ff09d240ec23b81a089d300ec0a483f5040a07fc1fc83e904e20cfc4808a730762160401e8bd50db62f8a06bc625118e035c10285fd03fe182c3cd83a709d11e6e3128f3288eb185c62544238846103a1b5c36b08ea1b163308fd488ef185c223842708ee103a23ac03b08ea00147d9460987ea0fe413883b1042e1b1223aca1d0a5e17f430589f508ea20ac06b4475807610840a483f503fe0fa4101833f001206644bf813313650dae10281ff0056032425c836b00721e2442d8474820f00ec083811b82362532083ca8b020d11d623a8cc8820f00ec0a486090bfa0fd410281ff04020fbc30283f907d2080c2c180ab020e15043cd896f11ea20d4015806b018e09d47ba899b00fa300a41ac79b0bfa18142c18c1b040a080c47a81ff12fe17f430580a7139620ae79884e88f37080c06e8205029217f430481070a8225cc01d842100e2171c61a879982a62f6a083c5fd0c0a160c01d842102920fd40ff820107de0fa410189cd153e28f40968b8f067e01c42e38c3502a6041c5bd8bdb22da0c8220fc4c108e10ec61d8841e8e5f2f743618bde87630ec421046c599062f745e8824317a5107e21081ff040644821d8c3b1026604c47a743b1884207fc101898f025a293a0e6c42103fe080c0e689b5139d073621081ff0406273c0998131130106de01584e8830b000c02d415b897e33aa03dc6c30e5d01e6831841a807700ec20f865d01ba0fa403c85fd0c160fe44638f3100ea00dc7e9862109d611fc16b90bd090a09fc14280390f12226c536403b82920fd41f48079067e18242fe841f006e3c9479886210a8200ec60d40798c46288201cc0790072188c03d8065144101ee03c80dd040208147f280390c461b141698a4713e900ee53e85fd0c1613a4210820312f600ec099815a807305241fa83e9067e00e40db83b1000a0374100820500f23f940c2842100f6072c67381cc82b704bc4d7407b80721e6c06e8201040a01e47f28185014617f43058203036e25cc272807b084207fc3cc8019185630bc0ad8c2c8f3701ec06e8201040a01e47f28c7b003230c20e6c07b039a315a3ccc42103fe31bc63c8c7302b713041948a7080730374100820300722f6c0ad83b08073404c03d83f507f200d413480390f36108419487988f3701ec637800f17a51e6603d8c73001e2f521d8c07b01ba0fd410283f9040601641d8826a830b3cc40c245c781fa3eca0dbc07b036e2f4400c8bca836f01ec1fa83ef07f20fa4007800d1851061603c80dd040208147f28c1b00c61b1401b818504ea27d20c2c5fd040a07fc3058f8880f708041028c3700f301e406e807b030a004c00a800b184e020c5e8418580f603745f68019001e2f9c5e480838a56414203dc3e907ea0fbc1fc8c0300162f6c06e820504061164132806080f3037421082050406061403d8bff0026002c03c8bcb12e645b46178c2b010614bc7988c3b0b8e30343cc812d036d171e615820301ba08144b98c2f0842007c54983291859020e009800b179645b4615820301ba08144b98c2f084207fc04185c7025e3cc43cc801f00b61e6c21880070192031c25c88348f37007c41592208f3330ec61785fd040a07fc30583f907d2080c60682d709d6131c44388ee8b8f004c0058bcb22da05241fa83e9067e171a03cc421029218242fe83f5040a07fc10083e904061e6451086230c420cfc2a080830b8e04bc4b3807911d11e6607e8f968b8f08141008a1300f22522041c421040a07fc1008203026625b403c890680f701ec04180132429020e61a911f01b901ee0c283f507de0fe41f48c0301ba004c03d840b186a0804101831f025101ee10281ff0402020c47b807b13c1020e10281ff010601e4482418598fe00545ff415b800a3d8a06ec5c701ba25ac7e9815b0b0225320adc5c712d603740398ca7030a12140ff8201033a120c07e815b09721e6465e8cd31f3e42fa2e3c66112d5056e7ce8ca681bb25ac0c280dd194e1e6c1f783e9220228741be40dd92d60614653879b0c1618140ad80dd096d056e0c28ca70f36056c2e38214821f054c82b87c9021d171e0ad896b030a12944bc8ca7090a08f45378ca717f2005c210916d1912454c64c415b92d6194c1fa83f90b8e28c40ad45c78b8e25e46538185090a0814101806117b227fc4bb8cc294df2f644ff8a311985171e4bc8ca712d606142528bf9002e171a4bcc96b142225e2518c96b1423194c7e9497992d606142528ca70f3625e400e80171f3e307c5f64979830a329c2428789108a4004669497796fa25ae0c28ca70c0a182c5e184b2830b0614653470189163fba0c2c94d084205241fa81ff07d2061400e8017002225ac4bb8bfb1f3e2fb45e48bf122da2fbc19f8329183e0a7401b8c0717ca121c53781cb0e022faa4bbc20504023d9a4b5c185002e0fd41f783f907d225dc6014185929a06144f481db233200dc2b384b91836108403a896b07d20fbc1fa83f918c525ae3f28f190ce70d9462a4185830a19cc4b58bc317d525ae33983f507de0fe41f48ce71f72300a380c0fd19cd19ce33984891991)) (q (ReplayFast.packedGroup 6 0x15025f9d0011f4618e25f8c4d30056110c2144bef892a0682205c65d21fa0aac3f0850308151e66310879884d31c5430783d90c960be41344bed8ca2313201cc03900de13a426890bc97d70c7c60f8a7b1eca1baa542c7090e0a0f045424be98372048203ec2e100f92f9e24d849509aa0f7431089d303412f9604d914f01392f8e22181a097c310441ec850b09d12f7e7e986110c42119a5eec4d108fd20ae216842b10562aa25edc5db018a19da5ecc1dd17ab057479a4bd38862447a509ca1308fd2f4600987909797009c77945078b520682118c50704612c6630a8b189793004468c423b805208ea5e1c0fb1a1d0f161dd83c503352efe2638bbe978346543894b97890e1e2a5c7c6e104312e26031905c8c031b8c07b860103852df612f821496f72dec00d8017002233d25bdcb7b1a0a002c6ab4b7b8026003467c4b2d80360044683442f909a21647be43ad885e41141d647df80de44aa16fc2df070e0f823a6c74d0fbe145a28ec0690a39182e1c9860a95b3173428081a095af0a4c0a483c107960a0a198c2eb07e60f9c32f83309553174c0ff45558be241447eb83690aaa16a42e9882b0341294e30a8a52953f14f426a842888171974274840b0af6120254bc4af1f61277e30d89de8e3b1c74291905a95273db456c916321851c3e10c8215060a08f4089870f18d508c605e8670845f13142448470808f011c1104037845e08c401b40f385ee03ca545c0710da3195414e82e7050209fc10c91b305d625ea35ac7670cae0f4435a86d1211129f616290d094e70d7c1384a71a3660b148df4a1f85aa287c8684a6fa1920122536c021206d2946010815d0a23017c02c851108bd0f560ce83d503450b06038828104fe0ddc1b982c0949f00bc2154a4b890e43e2524c487217d291e24782891f35291625c8485217d290e1218cb8947b12144f44a31909a210c20d9133080928960398581237928868008405087e34ea160c2c1029107060e08122808f02a40234a138372331a4facf3d1b7d278617691ea829b0e4c5cb407d9fd201f40a6463f85f218fc79d49df8ece195c35b48898cba22220f8c1f322b207c20f5c18d03d50cbe1a1821d065d273e27e82da89f713f427d892505f62cb212bc02304ad27361af82688aa303ec7804159807e0d142a8815893970df41de827e938f155c0d043fd87760ff24dac3950b3f0de40a4438586fa0ef47b641f983f2167c86983848c830be432091a6936715342008f6e88ab1154208471b8e36068216dc0a505b6038a4b8c5b70e8d0d8e1b185651e7d0f561df81f28277013c7a0412f82760f5204cc50d013104b64b8812d131e04cc4c3412d825a04bc56b4971949e25c40988a488e1f14543874349821613f41a490fa935f08244cdc8311303202c148497f84da09c41788c1e92f70e4c1de8148911b0054144848b0d5f1b0c35748818d86414c3358881111900de1e1803692f301c42e34977a17a09bc0db8b888c1b19842c0837b0e810eb63f0860d075925be001847f036e12024b6c3ed07c60a0413d865b05ad25ae03681e503ba0314141918906f91e3e26382b90f1d259e0ee8144929b349421a8d269293090c68e84351a3d1f0668b87c11a29241e8d08905887a10fc741490195e6165457548f78a4e104247ac4af082523be120800f169522262ba848087432f04135408f800e0574090808f07423c8a0a3c02703ba051a443c3731111215e14a82c104f520d62de8fcc906703ec0ae814690571404228c451081d023601280c304ca04f404687cf889e009402e47b187d60d642d6479b8a5206823ccc65d14d51cbe003800501951a7e42b8220806f00dc52542c5806e0b12293c0370a4d183601b8cc08c1700dc34f4609806e32aa302c0371e1515de01b85768bfb00dc3e745e3806e29422e3c037144916f601b8a968b7700dc2dd458b806e290a2b5c0371845095e01b82568a3b00dc4ef44f3806e178a1abc03706ad13a601b9242844f00dc1134477806e162a152c0370549033e01b80ce88eb00dc6de42a7806e0a9a1e6c037079911be01b922e884300dc8ae4419806e4792198c03706610ff601b917087f300dc8e743f7806e47021fac0370ad50fc601b91cc87df00dc8dd43e9806e47421eec0370a390ee601b91c8876300dc1ee436b806e13ca102c0372395080e01b85bc840300dc1f841ff806e40e20e6c0371ff106de01b8f76834300dc3064149806e0ff208dc443092a103a083c037005601bc2148cc10905037617a91a681af01bc20c40ab8eea0ecc4194099812a491201dc215042e103c208867d0dc2193201cc06f098500de06e8201040a00dc7f2803b00ca02642e3829b050a00e461a8c7f104e326a01bc03b00e200da03cc7b1080500de03c848501ae041c01c878910b600ec0d080ab13ea159c01b8cc9183613042374107823600ea06bc0790c16181406b84b5197a326c3108f531551035e01d81ff0402035c2b3819d17fe01e4242803901ba0814101849d197a33644b983b917b6041c60d80d50efe3fbc4e387a7050a31fc1fb804480f301e401b894c80f3306c0a48079007607fc10080d70ace067c0d0c37b129901e601c8789109e03742608078829300ec4a689e91991041e01d817908421e6452240d7820e32f401d80710406037410289730a5e00ec21081490bfa) (ReplayFast.packedGroup 6 0x32439280ca81171eb441e808b0812069c91840a58512122c20140818bee17fc53a40618e2e0682021c2f904d500f601e866e807f1dd47b4403d8e1a1b0437786f50c36188c31086f70dae1b4c16c83f305ea0bbc17d82f90cc619e457a86df04261c5c36e8757046a104c0d085b5007a00fc02180a900c22acc5638adf15ca2b44570891506820e1c2ca87750a8a07f41a440618152010c2da84f500c22adc5798ad515ee2b0448d8acb0a8e1dd40fe8341070e20bc2d98aed0d1a17345784061880202940408060815302a455e40818eea321c6508cad196a2aec561891d057210f40408c1317ae23545fa40a987660ebc56140a583ee07f465888ff121e247434685db123101862ca84f50b6a26cc08182bf02ee008402e40438b6a2b74574891715922afc5778ad315d62ad42a681fd09fa0d041c383af0eea20bc2d98aed0d1a1734573403f8b6a084c1f682d9007e01841a18043014a1dd41d980a916362c1c4928b2909f62bfc2a681fd043a0414055858d165617442e680cd151e2c9420b8dac8157220c417882506120caa054c3b30eea16d42ca80a912462c8457e81fd09f215143b288830d1a209458e832f0bb604cc52a40a98b2a0d0c2a684f5080202a44d9888301c620bc08181b3104a01dc15f81c702560cbc4fd40a983fa321410e891e814b0d0c59d8b0316462cbc4948b0b0a8a0ebc10e84f5080216540fe8105190e3dbc186882e808716d402180a917522d540528b7681530d0c0558401021208245a18941075e087464380a88213100427a810518ee31d410e80e3010224da055c5950686255c5b88bb116a207f427c8387041215141d7821d18e220ba021c3430b6a1dd41d9804301561654084892f1276255410e83870412151472a8c6d105e20c42468980821316541a1854d09ea1004084892b043a041464280e3050e20ba084c38704123fea055c951127a24c4052c209043a0412021c3b30eea0d0c2da81fd015202ac27e804100862cfc10e810502120e341438381141603945b287bb1026208415e832f0146029409581eb14cd042627e854d03fa16d41f0882f0f8616344e78b750ba2299a021c1fd07661dd41a183870412010a055c34316d22d341c38209043a02ac72d8e55100e27fc12440a983fa165427c808101c602a42a28b6f070e26ba054c08109f207f443d88830f3e217c16f80e109222cf405180a908d6139c5b540e38b2a1534071406180c224e45b18b0516ba2d845ad81fd0eea165427a80810a8a038e43d885f10f101861a3806116262c3c5868b1512422bec2a2859509ea01043ba81fd076e15bc43d8765136620bc403879f021a0c3412484d701c501861a38387041204243ba8061168e2d14496859509ea10042a681fd105e398c3ae8e648213252c5c18b8709fa010404088790f7a0392030c775076e01844a189450a9a165427a84011ff501861db877503fa010e418880b051900fe01f8b8d16222e145a4894716be1dd41c3820901020edc0fe8347133500fe2da8213068600fc0218b0916e62de45a0893f09ea02041d9821d008203943dd88d310421d8436d832a808700fc1a185b500c22ccc59b8b271602249c2a38775076613d410e81fd00820414021810906120dfc1958b17104a1f0c441805d05b6163c0108a5722aa2cd2084c3b30eea16d441785b30b1e1a3459a85cd166101861c38209020a08745ac80611269041672a8e5b086a395a030c3b30eea0d0c0fe8041015620c4403880b04920a4410e808116a500fe1a18b1f175a2e9c4a98b6d070e1dd41d9808103fa26ba01ec061007e00f44788109008604144df410996222dfc5af82090f8104160218bad175604245a740438f822524691821d160208245a0403d82b21f54021803d020a1f044a48d231a6e08742008aff04122cfa082c03d0a9e041459e8afd16a2042c1c387750766166a082c34b075e08740828d1d1a46347c098862f22c218e2021c34b03f6010c491892f1276255c4aa8387075e04c40558823065d010e02187c11292348c69b821d080224c23eac7d5124224e44a1820900861f023eac54f007a1f545ad8b0d168a2e0c0858387076e1dd42cd47d58f82252469b840116ba0824587415982b226744d289ad11d226544d889ab136e0edc1a3859509ea07f41c385451f5d05660ac88e311ce239447588ed041208742008e5482b30d0c0fe8159134e267c4e089c3132e26f41d785450eea0e1c2ca834989f220ba0acc0410f8225246918d37043a10044d0403f80c2263401f89831326261c4c2898f1316262447083870eea0ecc1a085450b2a13d40fe882e807f153c0ac803f15622b4c5628ad101020d220acc54f03f6244448b891d122a042c2ca84f508021dd47b7403f868a153c0fd815909fa00fc0988af915722404566877507660e1c4174159868a153c0fd8ab3158e2b7457283870b2a13e43ba91a2807f13f401f81590f821f543ed87d910421e7c0728bfb157602045774bfb868a153c0fd8775076602ac2b7832d06122b224c6cab715e62b5457b898d15be246c565813103f60d140ac83870fb202aa57ac61b0ea61b4a478caf511e2254a57ac041007a26fa337c6110cde3cc43694aed95da163c2ca8af495db2bb42c68ae88ceb16bc33a87588a27144c17d8f810c261b520e6c1cd0af63fca5fcc5f90c0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b231bc4a91f1917563aa86e68b0f13ec71d44ed8bf217d425a87590af619743a141e780de293406b84dd0b4613b42ea81e70b0d080616182cd040225ec5fb40ed829211bc00f806d01da22ba317c4c721bd180e1828126831708f477f40b382ba0084055805f05ee02cc13583e506b2062c09045fd85fe088a2f5c2b913b617a679590de8bcf01cc2c081a48bcb130439f45e183922f52050c0d30141156e3fc88030c5101862ad80608bab009c0684465853e019c4b64095812a11922e4c3a30cfe48f22e2c04b06aa3cfa2dac6b901b116ce33082bf857e13442b7459b8aae150229bc3e70a6d1666327908c8b2f01d406b8a4d09ba0db41689155237e163604c80cc88f3019437e4477887e46a2211d1871f010eb61458efb06ca159c0c442a9800a001c24f87e105560eb47f38fd708460aa422184d909aa298c0d043ad800a11dc3078479075915be00387e1055643f42b2c63b0aba156626d81a08a871854735453785ee22ba28dc00f002a33da28cc44513a513ee75485711d35046608c89728857456c8f4842a89f3090c00c8a0c89cf446c1fc44df8ff62d9a266c00711f9044e82b87c90225130e11a82268253049409480fd1ee112461f983eb055e12364e58280889b121c7788405050f145421882868817145401f44098572278a201c0630df6074c237440187fa2aa421543fd839e41121fcc247001e08320c8c545032107ae32d81ea87eb01a4205411f952e047a1f0c61b0d690ede00886a487670a6456b439b86c225fa1c9c9051299041e26c810686af0cbc1ab41ed81f607b21c7c0171e090e361898f78870703ec7c2434381fa2fa2040c08106850e062e490f486ff00bc54f435d80ce215a0a3c0ff028d0d3e1e68834869700844194349863e108215ec61f05790d1e1a983fc838f13840e343438b462b621a0c62109bd0cce012844c865f196c2e2419587520652195c65b0c050c3666d85fc85f71c54372839f13ed0bd638485d50e090b968af815885c305241528b7c82ef05dc20742df800a041630b810485b7103c30a8be107b21c542fc8ba083db03f400386611df617440f69155216a0b3414142d98e161c143908bf90bae15640d042bf8cc243f215ec005000e1c8c16589130cb608dc3f383fd05050ab61448ff4852f0bb489f82d68497174c2ea86be83f30cec5fc41ab8ba6068429b84e283330c5c0a441578aa60d3c0ab8870832316344b8411d8982429a08bc5650e11038617286c8814f1d042e7873c807f296c3a986e506ba00fc32880a7073605243b583790e79029e14b803e812717fc30384b280fb1c6c36b40618b46172c0d040538ac2117a01fc651007e1842021ce931cce3b246fc88a91ced00fe32887530dca00fc377873c807f1d4c37286510d0618dc01f852f178a142c2428a5b06ca010c18f80530aca045c7af86ef1e723cec31086f717da0bbc17d85670b462b640d0857f0ba215ec89b80cd1eda000c259814f223e10c4030807d1d9a3a4c7228dc31cee0ca4363407d80fa39bc7278dcd1b2e00543f2407d80fa448c6e3407d898e106c42587e30ffe06248c08e4880c3388c71090f91b45014e02187530dca19443418637178a142c02983e71e75014e52d83930ea61b9432886830c6e2f141ae81490d9a0bbc02986ef17d9014e28586510b46064489b8f6d000e0702021ca5b0ea61b941c9835d06422f143a986e50ca21a0c285863f042900fe5e286510ea61a0c28586e514b60d7401f80430b46014c0d085cf0e7a0e4c31f8cee80a71d4c38b86e480871944125403f8ca21d4c372824b007e17942f0854314b60c740818bc50ca21d4c341850b0dca198c38f85a30342173c2e885cb00862edc54d8bb90e92231446990f48087142c2a185a3034215ec2e585d10afe2b642f585e50e3e15342a780430e92232c46688cf10d21e7c3f6851b07fe12cc03b838300a60474049899912fa272447980a705c20382029ca2b0c2218f40d54043975e2ce44e88bdf023a014c01a8a3f00fa258201fca5b063e0c740818bc50ca21d4c341850b0dca0d74331871f00c216d42fb82ad07fe447c25784310c7a1da47af8bed008615fc2e885cb0b9a491c3088bdf1e723cec37b913705b20bbc17d800300b249340cc803f0a3221943d088d3119e1d2455190f5177500fe5c58b57176e2ed45dc8af316660ecc346838f068600fa0ccc5e90bce06645db81f9147101865e286510ea61a0c28586e5057a168c03041998b32165c51f41918332064409142bd8ca21d4c372824b84962fb2156c2ad0ed22fb2156c5f5178a19443a986830a161b942bd84b30c2218dc79d82ef1ed90a462cb874c851b17342ba84cd0341055e7dd8156850f2e647da83d884930fa424a849b07f20fc477d423586720ccc0a4421d898a41a48c0417b893a42f42618413081e140c293411fa28212bc8cb82ad02f6114c22b823500aa02841ce811f19e1084e21b84bf214d08267b983f51ed907de274841283d70b44036827f0132032a0e3c02b211506ce00f806301ce22ba0c2c43520a505de32a82e70c8247820b7c35f02dd043e006810e82b300c431282368077099422c803a826706e47ba410d898e436415c880111421a4a084c00d0ec50416223882a81bb1d4c2078bc501ba1a02071c2b909821b0c5df8f6b02e902ae0ae81848153) (ReplayFast.packedGroup 6 0x73603a817b0a563eb488f8455086207344f290a6875b0eb426c8d8900ea197400a85fb0fde3ad2462c23d0042205245ec65d093a03721d6c83d0cba0eb443c88af09b23512457c075003a10dc518855a915b35442478dca8ab3402c7d18764808f00741208777086e011a1d6c01d107a197403a84d910f217ec3c688030fc637246c98ea3114238142498e2b1452276c1588edf075a277c1b78558914300743c887c911070c2c3c38f1f0512145401f8edc90f301d400e8bb2888b11143c347df9e723b7a29cc61b0fb1136632e8fd2888b0c14045440b881640d20e1c6070bfe127c222840d227a14840e14429852e09fa0b6c05b00ba05b4198826a87bb188453540f98cba1f7c2bd853909b247c401580f907ba10a20ecc65d03b121c652684dd07c121be229840e8acb1594434c2ab093e43f40db847a8acb01a415587e121fa037c2b245b5899e0cbc26e80d706da0b447c085b50d7520f679286211079219600e8e8681db03b423783790df5217e26a857b1df5215e6a88dcb0d5f005414486ae907b3c9403a88571b1e197400a883c90af197403483f51d5e007441ec61517263b2241cc0251e5920d614491c69067003c12089f0906301b416891be9057394c30e8e46904b208417748238c421e52410c7951042186c72748219c921e541dd88211c6a208c3118e369047392c31f8e43048638ec41184f91bb1208e295911f007e10c43d58e4c90431e543108e449033393c30e8e44902714ac01f480b895e03723c5c485224514de03391068847001c5c94407887e279c83d43bb8c2a1e5211dc0671e51080e21b8777080e211a02ac4890d4d00a6014823b07a6080c81082c900da0cf429b88af04e6015407380ef081e4204208427d86fa09f2127c03107a60b24036826904e60f9c1f682f106fa09ea0dec65f0ece0b2c1d289df0a0a108a0bec4af11a90586295911f082610c4242878a829f05f419e802d049e44a40a785db216d024688f852b01f600241ce84130a12119c2ff8161070607040de80908407195401482c900da40847b691890776080a403c2851fdd1fc624388d88fdb12fc399475788b61d5a367c6cf09c91f6e12d8c3e8fb33bb477787670cae088c11083230562338c45686be8f7b38fc3618e408dcb13a4372474f8822147c3a7474d8f7a1c222a9c6c302190b76121800f087a0fe402486330c6a154c16e874c8fab0a2488e47c3887a1eae25f87aa85f73f4c7d6852b05f619d45cc47c180da1542094c555088e04a23dec4310fe11eee03390d48d531c543dd8fbf225214fc3548a528f7744a429f89d68f2b3c9417746a78f122342350c2430bf91a6600e85fd8bf63bfc40185fc8c970ac44ef463f897e1e522ebc017217d166e41f8895089914ee00e848720ca18fa059c89f155d02ae05580b2895712147d840b397aa20e42eb80b288971eec05590d4885b2a6471d42ef9ca21b6c71d4255891220a2047c06702ba023c0908125217209f20ffcbf90b3607fa03ec7150c4600c4827807d0896096429d8255085a13a417d407d8062410c82785d3088e18940ac90110c960bbc6c586a70a0a01f427484ab081910b6311823502921a847a34057863e307c88f805701e9100618f852b13ee2faa1cec15d092603ec29584131f7a04941ce8090876b1884134c449004a09a21c8c621000a09a6200842c8253185438a8fd304d2192c1f2835306b20bd4382869924260ed43b940f58a5604a420940b5805e0412046c26506d202341c887cf016a03d2055c0ab14da0bdc1a9826a8f77435441c8bd50a7a02ca08bc6210a7e00bc7c1811723cd1e76182851513ed12ce2d784b28ef3188c52f43c78e2a0f1c5294765886e407a3b0c45b0d9e19321e3c709078e41dc19f475d862646ba1bfc43f06fd1d5e11b90b107ad1d5615c8bbe8c7310d452545758af615d4208845388ae114a2e5c431224516c600d86ac8abf123c41445078a5e1c348c68638899b003440c4397890248dc52041f583ea016a0e2c55f0aba016a0dfc5010a0d02462d880910389050e01383970012154426681be815303240548143001115262e589c689931524264474d8ef20c243ce45718ae238ea3a4c43d140e26e22c8c59115323a923a0c51f0fc11cd632e856e8e4b34846a282431a31053e29f814e8e430fb416b455980ea19842828d8b1abe21b484a908489a313442ac456f8ade3bca38dd199036e076a37ec6eb0dfa1b92338c50d0ce10dfe361837e873f0a3c3ac839f04311bf61cf87588deb158c0e0445f8a12117a377c2a91e591b7e7f984128bbb12a4207437f9372439431940f98cba046c015806f0fbe13648f885dd020e172c2c090fd06fe412407c46dd8c2e111c5d1445388a6068207cc0a901f2428c1f3908e8daf126c5f7428da3320a340ed46cd80de2f72363c4a70d8d14e68f885a30fbd0dfe01784d906fe1254214853903411b2614e82188d8f114c20742e3a1423c2477542d985c60b6235ac48f0d491ac600e8a028d4b1cd420244a1802240548d644978942125c0d0468d9bb600546a946818c3a1964308467f8352005c45e84048cf3005c437466f8cde00540058d148cdf35bc0078cf88cdb00745e44633848a18ca1e1c24119710eee1e183bb07ce0f8c68d827a8c83189486b4039893a00e4209463f93ee1ac45cc463b890e)) (q (ReplayFast.packedGroup 6 0x2f473384d91cd616d473791370d86014c68c826d087a0914571874108c5014e137860700ea007c073873502da0714029856300b20cc41d040bd8f3202ee02e80970cba02ec4348e608177017405e8e67012e02ec735821b0a8638d46d580750cba10d40e78d1901ee466423d84b90ace16c420d8ddf109636d479387e31c3206242f790de81ef017432e80bd1cce01d410d80970a8638d40c38dab03b239b405d8e6b039e346421a80f71cde133c1978f81090a416400d8ddf1b6a38640e5832907c231644ef40f78eaa10c421a82ab1cc102f602e80bb1cd6086c04b85431c6a061c6d581d91cda03dc3408e611cde2a6415c883906fe346205dc05d0cba189c05d409780ea01746b884d91cd6025c730828d01f2399c05e9199111212e426d886f1a32002c3b140bd851a017404b8e61093a02f4154801f03d502f602e84d91cd6025c730849d1cda0a3407c8e671ae2086c73786c3017a346421e90c7055b223c31940bd892a02f41b38efa817b007c24d849d00ea136c268845302da02f427f428d80ba025c73080751ae2105c71a818709b239ac50e8e67039a36ac15c84c70e9217ac68c8e1912ee124c7368ddf1ef640cc452409780ba13647358d71002e0a3402e80970f3236aa04bc05d1ae2005c26c8e6b0f12000445387a507e6346404b828d9cce10d441480c59432429a04bc05d0d02188442f8333004a39bc146849707720ae44f98e6c80bb017404b80c480bb01741568e43018a15943a0826e855b031402e865d0aea0f7472240978b0227a44248097082d0316156805d043603142a18da6818b0174156821b0a8619742cb81d91c9a1974062856f1c89031632e8681085a20e47278d1105720dfc062459790d2390a156c4170ac901e614480790559159602e865d1ad2005403a8b930ac915d632e856f90f215967e98e4a818b3efc725409786f6434416a80c5012e067a2a1c581109219741bd90d123aa1c443a186b305ad14864f48a25012e0b520dbc1b7055507ae2cb802703d514763fd88088907005400c866f1aae03f486a4417882e27a223bc581072e183220bd0d105aa1724306440d887a18ca0f5c4dd03d62932154c06f1435070e26382b9202e218c19185e081ef127c034811b03863f5c1f680f70cf5070e034851d055243540e143f3848a11da1b3c57b09d215d210fc4371461073e0088366839b3ce4737418780ba397a05dc5430c2101760e6805d039e09bc3038069107a086c32e817903b202ec20b84d90b6a44dc1f9826d0906090410f849f21fa148425c840d0862061a10fc4151d6e3ad475c8463087a087a241c7411a690fce034855103a60fcc137441780d215440e9826f0cba21e445784d91a8a0fce38e80ec81770764137865d0176105c1f98eb709b216d475a8eb9048622a44208e1f0fea2964218843d227234d220bc1d304de17fc034821b0cba21e445784d91a8a381400f80e722a20c2c0b68713090a10c41428f9a87e702ec6f943678e7e12e423f8485076d09be034865d04de11fc241857b09e509be03484db09a213cc44441cf839a017441e865d0aca09bc00e836709b209bc007801d0206076432e83f3039e072c194800f003a3ad475b82430fd6200c3fe87b90fa621f491c8139153a18d431884170d821b0c86f864b1d710fce32e81cf07e509be32e84d904de372443c836684df0764034865d0bf62e4c3fc88030c5209bc4308a291dbe0ac4267827f10da277a2b2c05d0cba159400e8019039e37ca2b2c4d900ba074c0e68069043619740bc8b931c0a0c2c3c3828504fe1c4c79c82968a23367427c8dc888ab3f4c75143f39c3e36d469a426f9c5636d46a241cd907a017426c81cd04dd0d9e0e78dbe84df197474381cf8aca3c920e6c069003a19743c488091d45061e20d884d0ab504d62f98634825f3ce474640bb80d2127c87e81cf08f615bc05d8be480bb20f409a806f00ba04bc0e6818702f615446ca8d6509b2364c3f587fd10fa224c295911f082610c4242866710e2365a0e6c18709b201bc6ae830b0cba364c12188410fea3bb411082b1231209fc1b38f2f1b2e00e406f8d95055e44dc36183f3066248ec56741878cba13646c488791b2504be6be805d826a20f4097818700de15440bd80150cba2e4c3c485fb0f1a226c3fc87af00ba073476e8e2b0a56447c79782891452104c2188edf090a4104853405d802a01747514187826a01bc00a812f0cba2e4c3c887c9030e3f4c4418e04830f00543c687af0bf61fe432e806f172637a4751818700bb3a9402e8454830f197400a8b931d4612741378fb10ace34ac0c3867311dd04be09a883d025e040c00a806f082a19740bc8b93118a136475a88af1a8a007c77a8493129e454c514823d05624624076871d02ce1442462c65d00de2e4c26c8ea2825f04d400a806f0cba2e4c26c8ea31d6a2284702405d851201bc7d8905108b2007c783848509360224069805d038a016c13384d1025e03221d6c2b1019504d641e83ad118a136446588cd0032003c6c988cf026a3542467c8cf19f504d612181cb06521fac40187fd0fa621f409a8d5d153a447c2188634919f22c47e680211ac9233603a865d1726364a465cd7d118b005426c80750cba2e4c3c68f271b923cbc76f84c7057220cc43089f1214e02bc6a288c51c55115675282ad1a55) (ReplayFast.packedGroup 6 0x10bc4014325929e04e43ef42dd895e0a8c7ae40e183120384155c6a11b9106261468db7003222fc751824303120a4679c8ea6851b001c07b8ea281cb477c072801d001e0a346e18db70a2236fc6fa8cfe851b03940078019003a014c01091df015e05e41468291025604e408082a91fc235246fa8eb885533ce47664291943a285a146c0e50032014c01091df015e3a8c45f824303123a9c7f08e928313131415c85e921b1039601091df01ca062411fc00701ed062650e8dc481cb014c01091df015e038600380f70e3e03843ef40af81ca02bc6e381cf00323a6c26385eb121502be0728dc7000a001c11f878d1e4e06244f884c7057208f48538815015d0396072801d0032003c7008ec31d6237d469e40e59b8e001c072823f9e723b6407bc65f172503963448a1d01ed03863c68f270f12216c2fd88a50572131441989f1036202c405786930d2e08fc1c084f711b61e7c45580e5119203820eccdb313f1073e79c8ed4838b3ce475c41b1898a11c20d7c00f048217f20c4c833141e34fa09cc4c50bd503de7638a0f1d89017621889a28043014c02e801d0032003c0108dc71b7e367467f8df51b8602ae0b08f39097e3732010c05d001e006400a801d00a6197c0108d3d1a0e34d467d8f8f010606bc69d40838c22109488f40218156017400c801500a6008407b8189010604e40d7c4c102c104e60078019002a3644768806704863ca409c8e228107020c0c4ce011aba13040338f291bae17ac0c3cf391c1103de00c801501ee04dc6fa8015003204dc0078d8f1d92019c1218f291c4204e60e583290fd6200c3fe911f0fa621f421881392472132431a41379bf21eec6ae40f78aaa116409b40218cbe006400a801d1d6236246f9806721aa3abc4fa80f71d6a090c0108eb90ece186c0c382b11eda25920c3c24321d61a7c401852f0f720d5c67190df0676387a010c5eb0f1e387c069802102ba48640e140f79d5e3ac44fa865f01ee184c3b38a5302da0ac435b86bf04961b3a0b6c71514a6406c38240f79d6227d475c85eb0926387a055c05d001e34ac02e8015003237a40298e9b003a3a1c0558e9301063ce42608d7d1d463a9c033824305723ca411085e91c3902ae012808f8012019c6be405d80a601740478dc71b6e1dfc0558dcd0cae186c3ec8243212a3722055c77f1dda1e244278c19183a12fc3538eeb214e27e42a3843109ea15b42b487470fd6454c58c8dc8811f0174029808f082a1dfc8ff8eed0a5e477c32f80ab0c361d9c67191570646089415889df0d7e141401e84e50b9a1a72055c11d086247fc2a3877f0f6a1e24453885b098203dc0558edf02da0ae426b866505fe1e1a055c77f1dda086c3b18a0f172613e46a48e0901561fac717416d9dbe0ae48c08693015e15b42b4859c81ef3a9c5078ea2811f05e40b68ed104863a6c8a9865f0efe17ec07b8539011d05b63bf861502da3b540c38b190fb1023e3bf87a7111e200c3fc8ed9199a389c12190db0fde43ac27c820d064a0c9c15882dd1c060c140478d4081ef1dfc3da84c7057221844198a0f09ae40240588d3f01ee38920c3c431214e335c25c852f07a218f48ab416d8c2a17ec452877f098e0ae426b900913fa0c8c29786c10d2a1c2a07bc3230a5e07248fa4089898e0ae4059405d80ba477c32f8067172601e650e8ec880bb014c02e80f700f2370c6e38dcb1aa2122c0448cff004a11242aa8dc90486215c7c98dcd0ff2422c42c84b9119102263ea8d5080f303dc02e805302da01fc0c380791afa1a846c940798312122c03c80891a8a1a846954089851217ec00087f90f5a3e4c044823d1fb106264ba8ed0830f3b745078fe11dc505b66c78ecb02da3b243508e9282db014c761848b00f234ec14484591d261e1c1858137a23e37e207bc05d012e03da07cc21b04821c9207bcd8f1d2600041fd803f0a2a14ac6468df8817b19447e9405d80a6017405e8eaf1b123ac46df8eb7091601e469a82890bf600043fc87ad1f26022411e824301a61f3c75a40bd80ba3abc3288fbf1d6a1a8474340bb845e3cdc86c405d80ba014c05e80f7012e35445fe8d91180236542fd84870f221e243fc903520b21f4442d85150862153423984710ada15a425c84bd098a21ec6cb88510c3a02ec5278427060a35942978137024903de05e805d01ee122407c816d1b960a24222800082db122481a865f0912416421880010f4a17ec44c880302061c7c10d8fbf030e3b740b6844b07e6351a0c3c48920b21534144863b0f0e0e2c148416d9d4a3b743f58e2c81f3122420540f7817a017402980010f5a03dc04b8ed281ef0a24445889d0f0e14540d38602817b01740298789017a35746be8d91061613e45c08d9319f6185c0128a271ea6365205ec0530f12216c00087ad0bf6226438f80f7091240d482c854d017a232477c8289113a11cc64084f10b7230cc31d81b1035e43ca05ec05301ee122481a851501f200fc05e8ea481f300fc70340f79d36380405ec4f900fe228204bc6211ea5017602e80530f12216c04b8d8f196e3b0a05dcb811486110204bc0530f12216c0818d8f1b863b0c244856d0ad240d482c854d0a2a32ec65f803f0a2e3b2c43390671191017600083fb1d2637e418587871b1e3c7c1448515007e3b2a029c05d0cba086c03a809703b239b405d826f0c0e))) (q (q (ReplayFast.packedGroup 6 0x49c0918091862e04ea041c179116603fc07e87eb1a0e37cc6ae88030e9e213442c84491bf20bf40c3405b8e321baa021c059001e006400a801d051a0084021805b074501e67e885511a1d016e0368f0d03e23f4469a852b223e3cc420984310f163522021c06d0486003c00c8015003a001402180fb00b6257c4588bc303a6039c0a38a1d01da23e41bf8a1702ce48643d5405b808603ec002806d001e005400e83290fd6200c03c8083012236240e980e701da3cc41f281671d7206cc02d84bf106d0246193809101ef3ce46cb409181f601b41a640839a6a0c9c7988d4880f3010c07d806d001e005400e83d103a60f2c076816713ba0d641b0817d00bb28747574043800a01b4121800f0032005400e81011a0e37cc6ae812b03a6051c073871311f20a5402e837f00861eac0b1921880bb37e468383b51be5016607b91df00a63b440a28059004201e407b828d23be43441588b4b145208f407c805d1c550166146805310421dfc0a2810300f2105407b91df0042086c6688083060e0c2415982b70256009c04883251d6a3b7c02c8380856f477c14680f700f205140818053104200840418307061201b41598e2b22a63bd407c42b399a233543c4885b109e253c7988a291dbe0acc15b84bf1dd60bf485389f90a6214cc75a8569086620ba0a2c07901ee0a348ef802100a63814185865f0106208416a837b21a20a141b682b11dbe1e4c25f8323065238ac486802703ba403444381450a5e11bc34f816301f1020e32f8cd10bf6020c1928f2f1dbd020e194808287c301b437d407981ee477c03c43d1943a363a1e5ca1d1a750a368ef802100a60a341e883cb002a006400788651d363a8c12180070256228c6f48d7d1a5605e40e980e71e7203b40a38ea702ce3a94634897308621eac749404582a601121e8c021079600540078d7d1dee34aa1e5d1df01ee3a8a1d1cd5d1dee341a1d0cd911dee34f21c0c0f90a710a368ef828d1c3a00841c08bcb1af90e2e2438ea48703477c751801501ed0a3645f801905190d5e0158fca869b074c076816713ba0d841ac817d8a561baa0a3c2a302f90496328880a80b301640a340f7804201b407b4059804e01b4073815d00b60164198804306a60d648a28124828f01b40ae814706620d5a0a3c15d14a229b42ff85570aba051c0e0412582ba29446348125047a10c422f851506990d5e13587b106a62f621a5d03f0ab50c9e426885905f90c963c488a7109e12fc3538eeb13f2429c27a85b70ad2151c3a3877b0eea1a3a17ec4bf21423dac20d40838cbe1fe4401881b01060c0a174d20b187a0f5a155c4bf02c1099e29d8ea480bb0774536805d069508fe2d4852c841f3a4c7888d7c83e334ec77b8d8e83b3018c2a84189803e039c3cb8c6882ff121c3534137891241ba041c06d06ca2fdc37d828505620bf4107407f88b20b6a021c1d30b3e100a010c0530042208403f80ff01fa010c8ef80831b9236744548da28107366c0418db88087014c010882100fe477c09b801901fa37a407f8dd7001e341c00e8df31c02001410d81d905aa010c7eb8449215602540fa4137a3be014c010882100fe04dc50f8ea2826f03fc11f90d11fd638aa041c019143d01fe02980211042062400c800f00fe020c6ce816d19fd020e03f8189002a354203fc17f00a60084410807f0312477c0418137001e00640f884c102c2014c09b8065001e00640ec8f291a0d076600c8e051bae0c9c3f54137801e006400a8d910982357467d807121a23e9c1588d6506522f4c80b408382fe014c0108821031207647e2800f0032005409b82671a76197c041426780a60084410818902fe076400a8019001e05b409b41d9801e00546c783b519f505fe8ef81890032005400e8053004220840ec8d8906f6434487182b11d623ad46f98eb70982090c0bf84790d3e3ae41e4852f06ad07c6700816d1a7907660c4800f0032005400e8053004220840ec8d851be205b469941d9803a01c424190d511860394394418980fe06248ef82aa8313014c010882123be062410d878910b63ce450f80af1ffa3b7a0bac23d02e906d63a9921281cb0dec07290d08313287c7684137826e341a0bac431241504e618b834281631f1c410407f80a60084410807f002a006400780b11a9e366c0b68cfc8163014c010882100fe003c00c8015027205d40c491df036a0dec8688ba508f20ac42bf81c9079243ac0f881f31006230c3dc8d27098202c20dac16d1a5903965d280e508f1062600a8d7c82eb35ec694816d86f643445d284790afe0f240f841399bce3554681865f00e2434487190d5056237b46f284c11fa637ac0bf8f391bdd03962bf867680ff014c0108821143e01fc75140e18ca22f145de84850d8205d203fd09d00fe014c01088210436197c05785671f7e0762057c07106f6434437882d480ff01fc02980211042197c1bd90d105aa0ac414280af20be34a43b381b50e7a15e41d18a7d0e2a294c13387610a92482a057d0d105aa0ba4158841504360b5c6d983cb015718540b6407f80a601fc7484021a3be008402980af01ca0624070801d027214440558dbe827303840078019003a062400284c1064a090c1c08329039604e43f58803109a1ee43e98f51015a48e421880d302a2016c79c8d488703257c1b3837f9e721a6a1b3d0d9064f) (ReplayFast.packedGroup 6 0x110623580430c422a521d3c0711f8503e623580f883bb00c43128a1507a60b24036865f066e09cc1f682f105ee09ec1d381dd06f910b61b78e0888471b6c69080211a95060e1858de0814312143c687e31e4e072c3f2818308da069c05080ac87770dcc13d40f9811a1b6c07c8a870cda00c431286db0f12289c86b82578c4a2a9a07cc2571ce902362208e9b076a110404680f907763a1c2c88a8b08590eee0468441004a00240388e3a81f302342208825077603f47438e5f10ba110407c85910caa108c7df8ea28847164432a842287770234220882501f23a1c0128fc508860eec75144439cbe35f424482430c4227b43fc8f93041f435c75240f9876a11047398e871e06023422080251c7603e46be8fc50b221104046820f1c7503e624484411cbe18940468e3b004a25e475389ed113203e41078ea3106a3a92220c3b5011a010c724844108172a6475843bb859e3cc46054043876a010a1b4c6db1b31010e012840b15323e54021808d05dd010e2058043011a0da454c84150776208451d8fd11ad636a400b878910b608bc4158f248087102c021836995321102021c40b0086023454c8025082a28ec7e88d691b4e005c244878d0ffe06c440c906e8087010c1b44441804a3e52219c46f07c10da61b484278c423c941cfc6db1d010dae1698e7086d3095c54c8625011a3c0c3ca86db004a3f14358813705430b4c6cc40f98be21a4437c80f884af1b6c7ab865f1d75083e03882a10caa095c1b5408d811a071e5118e9a815309a430784490822103c2d4802500da10042b584b51fe6134c5f880ef015102361da808c811f010c0108e6a811b02341b481c70862023c0bc8e87041e0e7c7f084fa841f401c2708025082a083c6be800718be039c29e80a886d3023421383691fa210042c843698866185c227836921ae1702219c08f1d4e109c72f808d082a3a8c2208e730486188486b8ea50b2210ca220c4150c4a19041e98ea50b2208f4219c88d041d109e0478e868807005c8e244018b7a3f42047c08d08162a647e8408d811a3a1c16780251d4a1644243862120de005c047408d8806100420582cf0db618840468f251b9d023631086db150e3ccc31086db153202340128f8f1e4a36647738ee5101a1224204c6c30811109600b8d9288171b6c50e8eba88073c0c200ca1d0802100c27d80251cbe36dc00e86210f1227e451384c51d4a438475344038802287440e86db0c4200740128789144e435c7724401943a20421f9c01d002e35b21e8c0170026378a1e5c1a9021d0e7e00b839e877b128464743a380da0a6c0738bc08743005c6c6439f89123c3c65b438180ea19846b39101077a1c844e5435989661a0a1a6c01b002e356a19ac07521a90c9622185dc86270c4c006801319ed0c4e681800b1aa9046608c8d03001e377208cc01902310c2672a80151ae50b765968d25001a378a15bcb2d1a7200346fb42b3856600740088d12856739740078d248557085c7a58218851b0c4c10b413d848e1cda046c13d004a023400440e581fa03920dec6230379084e38d840e83e3005c35a41cf86be1ec2094c6170d5101f603e812881eb03d460f41cd80ae10020e4c0fd0dfd070e24a8412836716bc1cf405780ae29ea0c3c0fd08f105f63108518828305042e2416381f62f520a3c6511779051600891ac8043081c010408b802e022a06ec65101b9049e008821281f3185c3ed40a38bf21a8a021ca1d0085020e68c800b1ae1010e0108e670106398421a80f90d62010c7379123090a121c3438e6c808700840418e6101f2006c6ef866d0022005c3588e67086a010c02981d3014636ac26086391ea239b44258f6d21c63c9c15882c51042437c43181671c320cd40e48f3481471a2405182d111ba3db425c8b971cd9020e0108e670086397c79c8e6f024e12fc0a28d191fa236ac2178fd11b560ae440188a513b643643498e190c5a3ca40e180670105051625f8245087a002c3a487ab028e35c2093c02118fa010c02981271a323f446d582b9145238647948071064a2082093c4bf0ec5020e6ef80131ae1010e021805300f300847344043804201e40218021024e040c47d83290106051473086b1086a3ce473784bf2246405c243814785623db473641458042049c79c82ab1cdd049e02181271532020c0108ddf1cc200341da8d18824f020c0108ddf1cce0034009801b1a3235c473081271c3203fc79c8e6f097e0c9c44c88a5028a36ac15c86931ef61b0416e8e6c828b074c32f800701ce051c3898e6d050a1b0c8e3868f0cd212143ad874517ca1cea093c0210106377c00d8e611cce010c095832902023ce473783271006089415890d08233003468940838042014c73480430106008407c8a99076a398207cc0211cce03e473086ad097e073207cc789109e216c01082fd0399020e0108d19008601640108c7d12d23ce4737832500f328747334059848a454a021ce5f0043014c8ef80211da2008402c91df008501ae08c904880870064702801d1d6a003c6a28df50a56447c76484130862121489187de804301640078019002a0074146802100a6010c7008eb10742242c3f587fd0a56447c43e8893007e104c2188ed3090a199c0e7404380b2003c00c8015003a0a34010804300d6020c1d1807900d604ac77a8d3519f600240dc852b223e)) (q (ReplayFast.packedGroup 6 0xc8421886890f12213c88f833d89a6350c21b8eb286072f4c19042e5909e3aec3bb8d4a84d31e2426383210862447c42782691d6a1ddc6a242698ec6202469a40f38db603ca10ec4c119d503ce16980f30032135a079c2d31c1603cc62e823d141903ce1698dcf05a60284311878910b61dfc3da85fb10361fe407987950616210411e823704720ac41918303067a09a44ac821d1c6509a676d862f1c5103ce185866101e5095e67f8da311823722123cd111c96230470b42139c02382468381271be503ce03a87870f0a3bfa050c0a11cbe095c050c0a101e63a4a048c52b223e442c04881c8841f121c46b40a591921ecc052413d87f21af409e41958cb60b2c62e872312260d1c14141818db637fa034c069142503ce36d80a105a63b3a06ac07512ed02861098db701e6023406a8269042600c474d8d2b001e060408284a100ce171c75380310c4a48cc8378571090e02847524181811a084c695800f1d3600c43128d7d00fa04dc25040f3912e03561348213092e02347518e9b1a56003c06a80670b8e0b9475384c501e6128421f904b090a121c752865505461a12079c4c508f63a942fd92330d862294396868e81ab02341098d2b1d3600c41698d7d01aa083c7538979032a31740c08825029e15c4079890903963872107cea3048e1894446820e84d3084c1698ea884270b4c3be844b112e09a41698213101e01d454c90d484272a84109844906d22a4c55242138d0220ec3128031077212e41d882b1101e203421f8247042511263128031089109a6134844b85a61362134c2d30c4a09a455080310dde18941d883b9056212e4225836888930ec422483b88a2300b47e3449d81aa3fc2240c49d13d1068e32e858113d201cc53481a284273dec64e9052836f001c87e849f036e120206fc65f0c2214ac88f8c2501be084c233849b0de90cd619a808c89ff1b0c21a86a489f70c2c08944d7801e3432201c4370805128675880f91d0d03a60748712875300741d44029894200a2259c015001e33ea222cb9b1011102e00c800f1a0d0f4e24387ec814f194401f8753014e13a21d4c00f1a6909f68e39117214109ce25f88c884b7195c7af424f807e148c294827d03df15ec222418b8a3a3fda0acc65d1ebd00a61648c61005219041d8859102b205e40c5840b1d0d062e16f824e82b300a416483b1068202340ac823d18c219042c883a9104a062c7438ea71d363a9416f82731d4622346be418b80520b241d884d8805312bc01484b303163a4c7438e9b07523a9c25f8bcf0c4619541e98ea5090e1f143f684d71a55062e25984af00521b6c1d48ecf1dae3aec77384bf003a188c09383d31a961ab412d8ee08053062c0bc862303de3184810802905f629fa0c5c18b075207bc2578c610db63a4c7538e9b09ee228a0c5c1ef095e31840c581790f7e188c01482fb0201062e7548c6110fe0064185862303160f4a205c0f9081513de00c82fc89e3188c3ca41ef98c200e42d981ee86830d0472f44e783c2160a270c0f91da9136607c8aaa89af096c75144d39dce3aec6a584bf0eed133e7178d0f024e387a0b9c0e702e5132674984bd8db63b3a256cea31d0e3a944358d7c88fb096c3ab920a86bb22dc70e42e58062189417282f923dd0d0607c8e68849f18941274273806204147e28625059209cc1a0839106ba0a547aa847c88930ac425c844a8683104485484ad06822f8a08dc5a70b05041e22482692092046c307810682b73c6c0ad42d7848a1f0a157c2d7055d12662449122877b1264366429789521142112c661054612947b6829722f502ae11280ab077a200225ac48f0cfd12ce3308bce895f0f8c72f44a18cbe2f3a24bc6611ebd0abe1c0923d055e0a2c1f3837c83df1984002800705923ea427f80c70e5e064c1df85db12d607ba23cc6150c910f8e1f1881d0cbe3f4c734808f08f111ee257914105463db44f088b887db17fc2fb858287c711ec40e42d78cc201d41f183ed05ae4622241c7170dc911fe8cc8efb0afa1b5a23dc0530cba11e67af8e5888db3c6c117446184b6482a22fc4611745113e0378f0085fb1e24427885b05f9112e00580d50f6d111603784d114c1110628f852509d213442bd8a608857002c3a8442380e63e9a1dec75b201d0eb638a8a8486d7001c01c897686b30c8c1de4321898e429a180c4350ea90b0600581dc854310f412290a71fe22d2c25c80d3075909f6329806f09a2125c23f4259898e0ae43a441dd848a10f43c490a716962244345863281f303e403e804303ba010c72c82578db60daa07cc04301f2077430b8a8883bb023c40e40a18caa0a8c12c82c08087010c03e80a0835f1b2c1ac85988087010c050861721ae1b6c007903f0f1222644228f25101e05be2268ee48087028423580430db6477c6a540a1814206bc23580430436108a050c4270c4211ac0218031014225e432d82cb18ba1c8c139833907da461c17889df04f9028622080310c4211ac02186db01f2435c21582a10142095c2218029142a0f4c16481dd074e197c0b787e704e60c047188ee707da0c2c0a986c3064226a2221c2d31b9d028615086db006202841d389ef06030b4c70540a18542208c0a780a08543188454840a1a07e1fe4007878910b6188486b86db048e139c7fb8301050a0b4c7188ee71dca06c444680a10541) (ReplayFast.packedGroup 6 0x70c29191570baa1d9c0a4870506760d2492584ca838718544fb87150a4617540a4876b14a61c140fc845e82f703f42f340738cba03f42c089e900e6212491b84eb0bb617d40ce81b9096d003e0078021095e086c0e641738bee07ba056c0fd06321d74056412d83be061a028c2c50d7d003e10d800f188a05ca027c6d70a4e0e32007c21b095e003c330807502f614ac88f8fad118e1f840e1860909360e6417d86210dfa186c37b818b0dae119c0f28257055e0e9c23f8051009e176c406835d048604b212bc52b223e3eb43f0866100ea05ec1cc849b1e0e007c22b80fd09a212440f6901d04021bb2125c5f709b611fa007c00f041b2aac74d4083902e4362007d11f08623cc425782fb101a2154007808304960d7410686db0fd6205c12b420d9f5a121488f843122463a4a041c4af05f62034121911f1f5a142429584670bfe15840c586eb051e0c1418b831d0eb219d447a8083041a1fd477690d90f0601b412dc20104fd003e121911f086237d402182cf1d4a414c007889084af2f1c767400f8086003c695424b892601c41ce424786ee0d0c0b38148801f003c3c441e588460e720b1c1e502c5084e253845082e7015c0b98212843b3f2414d825f0b75084e60f8a7b01ea0bc4539420b8936125422988f683fb0b1432d807114e20a0c0e5c29303830ddc0a441738a56447c53d8fad063e190c0d986e8820f007c0b9406f80de1102054c1070151020e2598082836f002c24e418b8bee120a0b6c3f306110116006804482b30afc0db4143803e1fa2021c207008503d618f80f48277162401e41278052396208cc263051900a6014803c81e33e2c0a140eda23e1d3a06fc0fd02d902b603680ec814b019c21440a38bea028a050c37308c901060788132807b12bc01e8db7068e00f601e801d00823a1c020803d0032028405284c102c237a2052c041007a006400a8d7d1d36127c7d68de8808300f400e82d3101e0b4c020803d0032028436d8ed70982049a020c03d003a05644078159007a0064020849f0db63eb4705404182b200f400a8368807b00f46db803d0efa010401e865701bd010601e877d014a00f402080a102b237346e384bf015a1ab46e4861921ad02b66e680231b96121c3f680ad1b91029601e80a51b7d00f609d803c81e71304464403d814a00f405080f31d0e3a943f88e9a81e73a1c33080750f1220247518619118d00f605280410142125c36d878910b603cc08c86230079046608e841f086210d424384611db900f63c4884f0046105476b803d08fa3b547908ed081e71e2442d86db0046105475b8ca519523ac44fa880f23fe047420f89f90c4600f423e85470b1e16dc75c84391d6902b630c847c814b02946db8497014a02843c4885b109e3df474d40a5868e0284056878910b6213c7be4041814a003c67f80a5008203cc15981190a363f74288809081e703cc1d480a481e7028407984c1014a058420540f3814a003c550800f02b234f2052c0a501e636da052c0a101e602940c58d2b09821cfc74341958a2a3e920c5c0f31d3603cc05281951d0e34ac02080730cb202844898285031603cc22a4195814a03cc0508d2b1d0e1cfc2638ea6814b04ec79880a1032a130407980411a563a940528d7d0a2238740b08de90eda429c75181bd88620b6a0cac0f31ebe198474d40f381e60d1a09dc62321ad049e0b08e0a82473f4c77040f3815a02843c687ff098201040bc82d313f211c42c786db23fe04746a58ce919ca16dc21d84f50ae502b616984971555010602080ad001e34aa056c4f1008236dc02080a1092e02b201ec2cb0c3e197c3b389df074a141427285cd04961a74529803d0e0502b63c4885b1d36130410e8d2b0ec63aa432f8f591d450106056800f19fe028424b80ad001e007402080f31a6a003c0938d490006196c16589130c8e048c1414127801e131c0b08d3c824700b4002911f0a56096c209837d1ee20f9409d812281bf187c36d90e11b9e3f4c0de40ad868e0284079819501be070409380ac83831e2433081c10c3e231a0e0c0031d7220247e98ede81bf02840ca804101be14ac20984850db6236476a8f390761037e02080f3005a001400180a1082a19840bd911f0a5625bc3f0849b01be124409d81c0832b010407980a1060606543c4884f06421b6c16981ca832b000c33086db0f12131c1728c2504d101062058040824f187c79940ad9daa35242f28eb88083010436d8f5f0cbe28ca020c0a1032a0104093804101e602840168d9d0efa309412b4041832a0284079804109e21e24190884f015a197c36d81cb8d120cf2056c02d0006131c344821306161e1c142827f05623c642678e22808302840ca80f3008200b46ec8247184a0bba020c02d0642010468784371c3d01063bf87b50fee0c842a385fb0ff2131c0e58f190a6602b415882b5057607f427e828b1ace0d9414287e50f021e1c105859307120c1c1858041179a20ba0cac195068f3d7c32f877c832b02840798497032a0c84218878910b6213c0168f7d0822145470084fb1c4506563c4885b109e3df469e40f381e6003c36d82d31a9503ce36d80f30885049e6e38cff024e36fa079c49701e6028416983470f1221141dc8ed709820fe40ca80671a963aec2018d9887f3353439f8ec0877314ac209848511b20ec67988eda868f)))) (q (q (q (ReplayFast.packedGroup 6 0x20e14e8083007d046e244829d1062086c6db8ea9098242fc5c88ea3023638ea097c0cf1d0d03ce18a8719150102b605680cf009a03cc4428d950f12216c75b848910523b7436d841f1dca072c6e540f3819e04bc009848b0f121a9c42d8845113603cc0fe8829089a20346e481ef04ad07f67988eb8826b0a14155412f825e006c243878920b2211444d8435089a364a097c0cf1b11046e32d907703fa046c09740ad9d4a033c6be8135009a075c3c4885b210e11cc07988450ae202b46db8ea9039741dc0c84135809a075c84386a71d4e01340eb878910b603cc42280ad1b6e41dc0fe40cf826a033c36882e700da08f46c88dc700260dbc4f88ed4819f04d40678ed2826b033c0268135043e1b44173806d047a072c6e189f106de3b3210fc0cf1d9604d609a86d105ce01b411e821f00260bf43c4877f109e216c7be87830a72373210fcd5106de0d9c6cb41359b2a004c17e8f311dc5033e06781351d8507f6418829903f90646036823e826b033c09a91df099104d60678d8f091604d47988ec91d9a10246e14135819e363c24580131e623b24766806d0bf6226426491c7043e04d40c8423f8322087e14983310429033e0678d91043e0bc4768421f9e623b540e78dc7043e08320e7d0330572073a10fc2c11a7a07be78a8261032301b432f821f053207ba067c0cf0322004c17e8f3123be21520c8c0cf09160ba4009878d0ffe11c425d847301e60bf43318f311b9a01b442a865f032208fc13082fb1c9e0aac142821f84b608620c8c01305fa33746708edf0efe3bb410f842b04ba323c7c5819105fe01cc72740cf85d2033c36d91df1b31033e16b8f311b2e364c36180e3019e354217dc65f05aa0a64064426184c241d2067cd9706d23c9432f84bf1e2a01b419388a50d260ac41f0827f06f2033c4da42d79e62365c6c982d719f50ba61748e9285e3477c10642e99afa0ba474d40cf819e41d2174c01305fa3cc475342b5856a3582172c6610ad50afe78a8d67220246c44bd8218857737dc6b1855f1c210ad66858fef1b410ace330807508ed0abe424858106f643443598b9c8557004c84d42a996f602340da42918626004c0468d78851f0d340098d86851b3a340ad8e3884bb003490289ba84af1e244228a2120b21cc4764421f809a1e24000889b0f4a0fec10f8e051c1207746fc421f843e3b347648ecb1c42363c361870f0916445210fc2fd1dbe26ec717415d82ba087c68342558432085c1558361150108fe69e8cfb1a9209cc6a3421f82ba004c67d41eda19a216a039c07317a103a60a482a704b9018e03182a501d205220f2c6010e25077e0a482a504b9075e1e88d55003635da0e7c4c71411072e6c780131bf106d60da8d59003636120dac017002637c20d2c4130822115c36b419b84ca0ba4061403b807601fa041c0831789058e2188a5c82bb00340058d5c826b0a148d94099908a226c2264093954234aa041c093047d01ce3e48f1e80a301c453c404d80a20134007881080a3240c6228073026a1d740f28319009a003c18f8c1f14f62a0c540823d101a014438688550992020c21a87830c6a0264447889106ba210c2c28223065202b209ac591066901ce10d804d188a01ca097c071058a02ea090c293042a0bac13d405d80ba16b208dc07105320dcc4b64119879e06940cd877102350326036846f01770a0c0e5827e80a3196c162861b0ede01444b186b68133007c07d815d0242181419d816280e70c7c53d8c1f15062fac1cd81d680bb30447a2404d81320a4453d823d183e0a4c04c805d069e0c6451d800f0436287408c8073009a36dc86c8803108602b62568e928133017404c834f1476003c50e81191e72071476f8ee31d9a157c6cb40998436003c02e8a7b047a307c149834f063228ec50e811900e6013404c8eaf1b86363c71080171409026609780ba809b0c7c53d8c1f069e01d40568beb0a4614a402684d1000a07b48cc8099019104be0978da303be3542097c2b9010610945a540bb869e003c75a8eb71c3e1b0c194810d044636fc3fe80ad10fa103469a405d80ba04bc50e8e9280bb04bc02e8a1d0551017651d805d026a29ec11e812f143a363c00b80bb22a6370c3e08e208233311432f8fbf02310176097800f00b904d60978a1d1d8504be51d800f036a073c6228c1f14f60a1411e812f04ae0a3410f8255026a360a10fc21f1d550a361318d7f1b0209a621a87aa84c712fc24485d71d45095e74e8e9f1af6087c21a848f11023a82097ce891d0a3a2c843827d025d073e0da800f188a307c53d831f050a08f412b81cf04c609a46c981351b2d09a608180170912454c1bf808a84c73b4409a8ed4839f29ec11e8c1f050a098c25f81cf1b26365421a84871101073e53d823d0436005c244838f22a6175c28a81cf1c55098e7698ed11b22123c21a888084af3ad46c48eb11d6e122c13e81c4843f04d475141b5801e105418f81b5023107e679c8e40809b3f3402685ad03470dec0d141ef936a10ca0e7c0fb063e21dc5f5408b802e022c000407381f601d45ca844f092601cc0e78270815b02b47e841e586323c543ae814883bf005c8a9408381063c8209ac4350c361d9c09a832319c6141c3824135844620143fe852f10fa04d20b4c1690285070e008821e823329ec12f8265063e046430a89f70e2a) (ReplayFast.packedGroup 6 0x7a423780d081330fa424a81b303160fbc14c82930492198403a825508ce0c5420883b302921b848e98706810713a40d24059972a014602680511c0201641048083059e0162041c04d00a201640538083025e0262053c05903fa013402880590d920c6c14e91b30132086c05686c701d2029c0c08059053a1b4403680e0814f0de405340e180b2014402686db085a367470584bf0572038202cc04d00a2016470040cd8db6385202cc059013201440268a3b025d0166066808d0132014402c804d01e10336028804d1c0e0334028804d1bf20144071848b00a20484026811d076e341c7c3819a825f1b6c7054121809a3574245804d1aba04744148e04823b01346f940cd80a201347038051009a37e40668051009a35742458f311c12172c16d40f18db6477c70540cd80a201346fc809900a2038c24580cd04c2038c245804d1c0a03c47988e0881e301342048d9d0db6064470540e3809a3572066c051009a05747028d07087a091487c91531b3a375c036802705410266028804d1bd1014604c81c700a1026604c81fd00a20264046811d01c63f2411e858b1476185c078800d0199038e0268051082a026407182a90c2e3c9408e81212062211444d812f028f1b6c0b7412f80a2026407186171e4a2042090c0510132185c0468f2515420476028808d023a28ec04c88530b16048402682dd1f9208f430b80cc82430c942ef86e10db9047602880990c2e023420a804d05223c9469580e32062226c4228811089a3a92071c44720c23fcc5f0409981320b3c02840ad853a0b9c545821920f20be418d83e705d6051c1be83da813302b404c8051011a013410d812101c635140068fc9047a0472090c0ad0132014404680f1001a40c41228891219e0c8c0908621075614fc3a64121848a04768a98a3b06b903c651d8aa0815b0144046809900b3016436d9129143a12e45508ee51b3207b44644059809a057450e86db15420d7402c8ee0813301440468099015a086c02680e39186033e14d806710a63f2418d907905ee1c4a056c051011a02640568d2b0f221f243bf87a70f1221147518ea51c3a41ec743829b0e1d02b60068d2a813301440468099005e44a41d5853f0972140c10d8f31143a27546be8d2b0e2e11a412a86e1219a104c42d8f428133013402884150522023431086110cbe3cc46be8d2b219a1dfc3c8889b0f4e1f2404c8811091227fc751409981320a143878e1c81333a8c7538ea50916471a028c09914760142044c62b0819018e13082a5146a077a028c20d013228ec02884bd01110146044809900c60144056829b01863f2411e856b0c1e162c02686db056e03365a590cf05620c8c1d68f16815b0264044806300a23f2411e858b04121b6c05684c1019a006c2d88b4b05723ba2066cebd1d82154c75f40ad9b8237446ea82691ba501467e4823d10a60c6c182858b2356019c14d8209009a02b4061829704be0b8456d86e311721c4c0d3822b090a0144158822110061f2c42c842f019a045428a811c815b162c10480ac819b00348508d00815b1b6c3be880d10aa038c772406381323f24429831b0ad6183c2c591ab009a086c056846f1e2e033403182710c160eb2031c46f1e2e0a6c10483e705ee2e2403188b90376063406740cd813246ac429831b08de3c5c2b5860f0b16033410e814d075903360268853063602b48d5846f1e2e3f2414d856b0c1e162c033821b20f20f9c17b8b8900c606ec078818d0c6e06b406683f1213e1c2a08ecf5b082102260448e92819f12c428080cc8113026402682090536214c2c58fc9063608f404480c3015a36cc08e80c31b6e033c217880321b23a9a08ec01b023a006c5a585b105723aaa08ecdb9149236ea067ce8b1d1a154c74440ad9e2a46ac14d85bb0745022604c858b04120474044801b019d022604c811d0ad6183c2c5804d015a34ac0068db70f121dfc427885b01123df474640ad9f9208f4429831b0ad6183c2c591ab00ce0a6c104821d0e26034c0758b9f1a5600347f884310c8a1b8420880ac823b02647e488530536086c83c82f71172121408e8d2b1b6e43e421e8ea2823b0264033885304363f2483c81210ad60bdc61b804d06360a6c389818f1172063417583e70c1e162c5e580cd035a176428084e30ba61c2a067c12f1b66033c21b8777023a211c3af8dba825f3f2411e88530636162c8d5806705360824026821d0e26034c06784371fe1033e697817f1a6102b61468e8e813302b476180cf009a04bc04181d5019e02b40d78f87033601340da80991d9507f632a8fd2813334ec818809883ab02b476181af025e013406780ad0cbe020c6c784891d963b244ff8d3b04c206446e184091e5e3b320d7c0cf015a3aba097c12f015a12f2097c0ad1d25046e1538a3501d102b6067804d015a0a3c0d7811b010607546c8812f1da5075605681af023601340678083051e1e244228d911da221ac76941cb87d609c40ea412f891e04ba0d7c0cf015a3ac2097c789206a416444d828682370834056c0cf009a02b408d8083025e013436d887310220da424486a71dcd04be0268083035e203c1b484891052203208dc0ad019e0134097811b01060a746be848910aa12fc13187c5018634aa08dc12f009a033c0eb80ad0106046a0d7c29d0c9e1b2c2cc81af0a120f6208dc11b1af9)) (q (ReplayFast.packedGroup 6 0x13403c411d86b60d7c10b40af819a160415780ff015d046e21e81b6822b03dc48982cb0506106430f8c5b0749041e12883df042e04ec1a882c919e503de5e7803c818b031473940f3809a014a078c47506ea167a074c4811ce9039e01080e3809a12ba070c0211ccd035e010824309f21b6c34c8e0b001e3aea065c3ef07d20a1424282aa803f0b441b680cb03d6137406b81e7003e276206ac01d086a183c03a81d0819701d40f58a4d09ba035c16888311e4a007c39c86bb019619f428940cd93d21604424837b21a20b545ed817b138902460488fdc819339e473b8e7d1cea39ec31c8dae816309ac08340ad840e00a4053403980720352053c0a71ce5029632a8f730546029435581330709029e00a820700e61b1400a407381f239e200ace7f00e639e400a839f017a02b40538e76815b0e7c00a80bd1179029e1cf8015014e081c0b684171cf639d46ba8e37007e10d428a8321203e36bc422824f0f9a03246f0401580e639e473b839f0cbe3f4c1cf80ad1cfa39ec1fa8d75002a0a2405880c583061e1a058c3f51aea00547d6911f090a126c21886af06421cac6d78173041502b603a839f0cbe39f473a8e7b003a10d40568de10616291c6ba81d30162212452289e8816339d473d84351cfa291c6ba801d0d86081c1908daf077a09bc36980b11c360314231826d0e562b8a062c5ff22a2039c0b284850e260a140c440b19bc204ac09e81011dee3482056c0750cbe10d400e83211b5e11145188d75111e09bc0c2823d02d21caa039ce7f073e031473b865f019a3f4c2358207007e204c09285151bc202b46ba830b00e602c2066c4bf23be39d473d803f003a10d40ca40c983520c2c08a40c59cee12fc062816109ee3782062d1df1cfa39d41e98e7a815b081c00c868c814f3db425290c322f60894073823081331164905408580422042041c6150759014668c800d1bbd013602882e5009a0d3c028405b97da0f0491a405984c2046a026c04d0d8a0142026c05b07fe0164028804d172a020c0cd82bf050a02640428dfb1c2622147068435019a07bc1908d9e810b013402c805b00a22e54041819b057e0a1414c82611e2a052403a86610766029c04283790e7a1d1406286c3015a19a46ac8a65113103160268e04815b1b0c21a81f11ab9021602d804d00b201445ca808303360afc14280850131029e026805900b601445ca8083033637f46b0855f1c1d02661ff8ded1aaa37946f581d71bde123c27f4083809a01640288b9500b62cb403a86611fa6020c04c8dfb1c2634247068437048a28c4401888f191e26e4206863506521a2c0ab8a6f0eed026602c805b00a219847e9804d165a03246ae40858db60ffc15d8dfe810701341ff80511bda37946818deb1bde241c0e180c480b7016c02c804d1be601440268059010601be0978de880b701640268051172a19847e98075043601bc02d820507de121414282b50132341c02883ef050a198403a8205090a086c02d8059009a02147f78d9c813301346f28d031bd609646cd406f809a37cc02cc0510d8a0264037805900a2477c02681b505663abc6c78ecb1c8a123c15580a704ad026607080ad00b201448ef8b950132006c7718edd086a0b0441483211a8e07bc45640e1815a0264247805900a2477c00d806f0566032415f8285055620a472540c9891e095a062c6c3055902b66ca80590132006c02891df0cc201d407b8d93086a1b0c5188755111e354420681ef19f502660378eb700de362402c91df00de071475a81cf058236fc0f78d3480b3026425e80588133026400980510cc23f4c03780590db6203c40688b51dc9029e14282be81330da402c406f8132004c10d805100b601341f483ef06e20a1424a84850cc23f4c5ca80590556029c03780831c8a392c72781dd1a21029e36d84bd10aa1e0c77081cf1dc90266042805881070fbc14c829307d21254330807504c20ecc4da873d09da020a02dc3ef05320a4c1f4849b092a19847e9805b013206cc130818b0292029c36b408580a20fbc14283e9090a19847e98b950db6364c6c78d971b2a36648e3805b112a354444f84c71401016602886c500a219847e98e9301c601440568085009a016415981d7018a3a8c02880c901c20afa071ce93010a07bc05680591afa3a8c064c051019220a450c85b081933a341608d24810b3a4c0568059010a031475180c9086a19e475240e1850a3a8c064843501c2123c75683211b7503267458e8d039e36c2062cd7f1b02360c6bb83011a9d021602c804d015a075c0288d7d0192014403a804d018a0afc1308f151fa20a1414c846f0292040414583bf1fda034c0428e3a818b014410d80e3050a3a8c0288393018a0382064c66100ea03246b39101059a0b0c1b98149062a1c6437385a5072d032614c80f30191038e33080751ace123416181ca81c30aac71c8e3f0f7a07c2056c05900a20fa41f78485050a02b46bc8e971d2a3a648e39033113102b602883ef050a01341f48371092a121402c80ad00b601bc0708d7f1b02360c6a784c705720c42070c2ab03f238f471f81cf1b4901be1bd88490b02325c0cf405b87d212540378191062a016a056c05107de0a641498285009a0fa41b88495090a086c0d9818b0dae02641308149015a35f415582ee815b15f40f18377033d029e03a801f09a2) (ReplayFast.packedGroup 6 0x47c73e8e771e7200ec02080631cfe39ec171827d06761dac193852f050a05845c78706811f02240478e790112257400c8e7300a639dc17e80391cfd023e04e80ff040e20940298021011e3a4c45f8e9b0b0e006417e878d13f2264475387e309720cac6db408f811e008404e80fb025e00641858b810db600846a58459163217f2047c08f013a03ec05a80d71c0902d601084f91019023e02980071d263a8c45f8e9b00320bf45168b9280a7022404e80ff016a02dc0268053076a44a425c808f104a0d0405e8043017222fc8018d2a817b0224029820c8173010c6758ea8811f0274002862107fa023c89440b78112109c73940a38042083204fc66102b1022604e80ff029e022416984c88113125c169809d005200142f180fb013e08347058ee1011202dc6a584bf0211027e169820d014602e425f8029000a178c36d809f1a5502e616980b7857a2152052c09d01fe0bba051c7790051028666d865f01e1027e7518109117d02260038089020d02761ae80e705a6386a04bc2990775024614c84c2811f2f9c26a81f6811309447e4407981121c9a022c09d013e034c0d380452106043a02cc0f91ce500fe05e80971ec200fc0298e76807f3d8404880e71cea039c03c8f61007e27a424289eb0b02023c1db80591a45023e4f48485109212e42eb8d7480f33d84073803f13d2121442484b9095e03a43998e7a80a70134029808f00f1026e5bd8788807f438c6ba8e79012239d401f85150742159c1bd923481231944048803f0ea613a42bf87690e75021e0438de08123084c2538f3901b9021e00982fd1cfe00e4739408183220572039ce790912050c1048d7480d300cc032c01500733ce41cf40258256378400981a90f1a1ebc04380d30f12211401c8e7b1ce6018473a89ff200210146908e770862009419981f48073386c6f081a9002600e469083cb0f3a019201ccde100d2049c01c861705560a2486b8e7c807337840348127002639dc3c682ab0ffe0a2473e8073007239e48508f871cfd01ce73a803d142239e2034c135018501960a9811120ad01861cf8f391cfe07346f08a3b1aea1e343c487ff109e477c50e80cb1cf639dc73c84bf1efa09cc3b18daf1cfa1004690404b94760572020c4851f5a104c033829b10a6027c18d8cf0807b378400d8e7711b236bc14288310d4e39fa019c2071ce602b43408072804f009c29580fd004e3f140e48033027e0242019c1c922160d6c013803d01fa3f1401981b900ca061c0ce837b06e60ddc1f6814902e60a5419784a900c204cc0b780d90ce2050413f860f0e1500f601381d90121009e013803d0686010407290d103a60c5c2374041806600f40e4804101020ddc1b983430372012c5c48198809700cc01e81c9008202041bb837306860a540cc4041808200f40e48027006606e403280fd0de6012c15180a302f5012e01e834300ca06e402081c90de600cc18f8029062e44340c0816d014a12c2020c03d068600cc07e8ef71f8a14dc050804b06ee0c5c0a48295008100f601980fd007a01a477b8fc502de059c06f80a10306012a034c027006606e403280fd01720a8c03480e501460f542c183ed0de644ea040cba5030e1684273406981fa01a4868837b030e02fc7c7406981fa3c44013803d06c605a401981b900d20fb489d924b0b42160c2e7870680d303f47888081004e00f405c8295139a0a8c14f836302d206e40328ba5033a0ddc13a81e102920d6c0b5910b00d202dc04d80eb0f3502de2a081bf21121ae43b9870680d33c4405b809b00d23dfc0d0850b0c9902de05b8f8e8173009c01981b901fa04cc886818100d212c47b6867101723e3a040c027006606e407e829b041244340c0816f096201a62ff85a9227500f60dc806501fa00a46308cdb053605bc3714027807a009c034830d0051009e01e8343004e0a5414f8198804f0d0c0e49159006603f4099910d030216a42588f6d0caa19c4100802706a2259a034c03d006606e403280fd02be01a41bd8373029205cc14a832f03022e2405284b10b463f7409f819c80d303f40c3813f1f1d00f61bb812c806706e403280fd0cc202040198ba5033a076c77d9237077e128c2ed81a1070607ca019c08101fa3cb433080650afa00cc0cb910105061c4414f8677079205240c28138806715f433080fd1e5a06e4019823b00d20e0c2794033830e0ddc07e8661110e020479681891ace0a6c14a803d02920304019857702d6148c0e440c1830e0ddc07e8661110e06246b38295018106260c3837701fa1984443808104ea04cc88682ed0ce203060a48317048d020607e85210cc23cb40dc80651e0e076403480c1010206240c3818b017209d47ba418b8b1a359a0c4c0bf22aa0a2a060c19d01823bea0c2c15f027e061c1ca8183852a07020c0c1330a1a44320bdc58307a905ce0dc806501360bcc886404b8372019407e8ba5030e17442c185ff0b42168c0e4809b027e012c89d416f81fa0194099804b001105b632d8071237e0a041b982c482d306e407e8065078a0cfc1aa83510685059634080ac82c73cc405641619132223c2098411090a058a0a1c1431cf105761cf8e7282af029c257414d972620320a1c4871cf904f61aa8353028504ee73a8e77086a39ea02dc04d21aa348202cc05b00b1049612982e68243008425740799cf2))) (q (q (ReplayFast.packedGroup 6 0x17c1ff81a3073d0096002849700c6049c0328b95020619840bc80cb004a39d470d8fcf1a420edc73b8a1d07ba36bc403838080cb125c02f8e7d090a123c1f48e7480c7004c24b805f1cfa0a244138e7280bf017c24b834f024e059473b405f892e39cc20a834f024e125c0324015802a12ba028c6611e5e02b2019c033017500fe205805080770da46be403788ea03da019c071012d006e32d8114800f08ec002c037000a006c0078007006600ea01ecfd3101900ee010880e80670014003801d0f12226c42280370d42008436d880d1fa607f40a386611dad001e07180058066006c03d8005000e39dc01d8e7502c6049c3688e7d120635d400b8b9b091e21144149059232239ec2188d21181e09947ef805e807701ec020807b039a006a019c037003603f4081807b153200cc01d812712b639d4030803d007e35d40058d211fae0234035809507dd00fe00d8037153200cc01d807b0096049a01ec0a91a42002c0258d74807701340078e60806700dc54c801b00f600cc010800f101d00de00d807b1ce6003c743803701223a4a01bc07b1ce6013472f801b001e21943c480211d523a1c08188a3000e3cc4753815b1d3619844048454803701ec01e801b1ce6013472f401b807a00dc03d801b010a2a640318e75076a34841c88431024e00ec266823d042e0c1403d803d006e006c0428a9900c600ec0958101024e39d41da8d21001a00fc73e807f1cf617ec36d81131d0214547f081611cfd00f600d807b007a378473980891ced00f600d808f1d2637a401e8091859e1642047c021003613240978089953200f2042ce67009a39da03fc07b00c639dc16f8e74806f00ec095810100f6378402688de803700ec0958101003600dc03f8e5f1bd23cc401e8ea7010a3a8c31f8e9b01aa231a042c03d00423a9c00c86150e2a435c4638ea51d3602242cd84bf064602cc54282b10109022601e80211d4e105400280071d3618fc25f8ea3040634ac04482b1057202146db83770326031c06880ef0e9617640d58a52811312fc0554085807a001c141827b0caa0a14133407f806e006c090812f0076006c01b8329024201fc01e88a9151a0ffc11e8241101a2a8490583d708ba116c2d581fd02aa3cc436a407f803600dc090881c806f006c03d8127006e3ce4053403780f6057200dc07b009a378473980371cea006c01d812b020200fc73e807f0a5e0e7c79c8e7f010a39e40a182e2810b01ec32e89e91fa612145f98e7a807f01ec0268e73007e0e7a03fc04d00f6378401d812b020201ec0268e73006e39d400d841500fe39ec09d87dd1cf22e542fd8e7f111e22641cf8a3d14b901fe01d812b0c2a0f1a03dc029000a01e666d807904320c6c034ccdb0c46130a01bc00500d200dc10c8217049a01e63118090806f188c00280370636089a01bc0050c4600dc10a824d063608d201bc211047200dc11b406980d201e4081803b02560404066839e80f339fc73c804b1aea004c17e40699e720af41cf4063809a0f8c01ec019040e00ec014803d1ce63a1c7988ea700d23a94031807b1d2601e47518fd300fe0b6c3308d2b08623a6c1208c6b2192021203cc207005200ec09581ad064639cc08180190c4e090c3618a2f00f204341448d2b1b6e35f409e80b080f7081c014803b0256040c00c8e73004201a47528063035a3cc47538005020a18840be83b50db220340b88d2b04da1cac03d40699e620b3c0348e9280c7081c0148e730042018c4068243007604ac7988ea70032001c361808909be3f543f788911d261ea43eb89bb021a10c46958db7081e03b424286af1af9022610380291ce600847988ea700c6203436182430c1e198474d888d1afa170c3eb863108621c34207841105ea12a427440859d4e0b7c74984bf037a106a034cea706d60bf474d403d840e00a401e806880c7185416f803b02561c5417a81ff0e1100f6010881100760ca45468241047a22a4010880d01322a8201dc03b007a0134042803d009a027407d808f007a0134257801b013e029403182cf0111029600d806306161b6c32a803d00423f4c7708efd1485027e01e80210149018e01e804d013a03fc031882501e60bba031c03d009a00ec0318085810a3982031c03d009a027407d8063011f37a447d8021025d018e00d859100c60226749803d009a397c0108ea9000e3cc4753815b1d3619845d9845480c700f402684af007a164402986db003600847728f3110aa018c0bf820c80c700f401080070cc22ecc0914053809a0384264403d811200f4020cf3102ad00f604e8089007639d40208e73153204ec07f8e3712ba03ec00386d11cfa014c01e8d75074628ec2c5829b0702032201ec48f096a00f414282bf1cf1014e04480070da239f40208e7b007639cc73a8a991cee014c2af8d7480a7022404e80fb01fe033a020c0891ce6477c1cf403b813a01040298127011200ec07f8e3712ba0fbc1f4809f050a12141558d7480a7022404e803b06d6010473e895d01f6006404f8d7505120312020c04d095e010401d80f3013a03ec09780410076198407986db1fa613e477040418076027c330804d06d6001c45d88bf1cbe3a946be801920660a245c9855b05563a8c2558d2a8077023c0718089011e049c7398e79073e022404e895d01fe38dc7398061001a348402980131aea) (ReplayFast.packedGroup 6 0x1dc0158a0f1b6d0026051800a800f0044000801500160084049800b003a0ffc00480131e62000403d801b001600740108ea71d3601546be804f004e001c00b82ee80270004798800b004221547988005001600741ff801f0026195474d8db7041e3a9200fcf31000a000403d801b001600841ff804f0026195474d8d7d1d4a18fc144853b101900560088001009a12bc0008021012600540278007003a00040108f3110aa1e0c502835c802b007400080211e620ffc049836910aa0024106808d0912006c3f68499101a05d42fe40098cc23f4c03d800900350046000800b0022198403a834a802300040058021041a005400580110046005400d800b00860004010803507fe0b3c7528129090e20341ac80628023002c0008021002a006c00f8823041a002c0008021002a006c00880430f123aa442d8a77059e0e2a00fc001001609040108015003601c400f883f108a210c77687fb0ab624cc1118f13059e083432d82b106460ca414288551d4a09ec20380831d45008e00d8e230086387200fc0010016008400a801b002200d402682cf041a010c752907b20563bc475184310a2a007c4fb4015800201342578023086e00440008241004a080c3bb87c5108e213c2ca87a50fe6161402483c31e26088c2a78345070e0bfc00a4025804a00443bf4025886e0004011802522261654277824100223bbc3d38eed083a011c02482230a5e15142df815103f604c41918747183a02146244025848210dc008883f108a3bbc3d38eed0ff61074024822307863c4c2a285bf021604c41a282ff070e14d4416830e804710dc0088001001615642f682410eca3e9441f85bf0f4e3bb402489330446152c0988345075e0bfc29a832d0f4621d200fc0292416319c1ec401b80a6000200bcdb71d5238745568b9106ca121c7b98ea4802b0c3c28b87a1103d004e00580130002008442a4013802600547498015000a3a6c0008017001618fc010803c802f3a1c00ac0130016001400080210db63b5c36d80211d9e204431f803c802700040058021000a0234167820d1f7e204440688550126101c0218ea4801b1384753400b81c60002004c00100ea1984079881117662032002c00300020134257801900ea198407988c70c2a0532001c001009a12bc010806e8003000400680230006002c002805119b63d24004801b02920ddc009829b03c9004e000805119b63d240048015002e004a00dca3700a1005e006800300a2000432d89130766006a00ac60b0841004e0048051001a000c0008f4901420f34011802d0062002c0028cdb003e004c18d814907821e0c00b809b10b6005410640178c462a1438586e10dbe07fa009c00100a2002410c82791ebd0026000800d004601447a48003014200c40058cdb006e004c14c829b04ee052419c8009046608f43c184c9101a024c08d803a802b2154408822f0075004e006800300a2000410a822904f5003602880790001002e0358000801300040288cdb024a094c90583d71f0e143c36a400580a2240c000806b0002014400f800500e2017c7a48a7b061a028416383770066183c19b8fc3045a0b64044400580a20c640288005000200b40344005800201447a4800500a2000418c8fb700b9001618f8050800300040208009000a35d2004c017002639d40e68de0800b012c02040019ce6000400f8e79000a019c038806d1aea38dc6d788d9091239d4030800a800b39cc00280090017000420a803900290026000801f1cf21b4473e804b1aea122c0048d2100ae021a004c01f00c238dc0008e79001223646d74009800202047c5811d20ee41d470d80f51cf608f46f0843d09990016000801f1cea01040398005076e3482002ce75003e01cc0008e7911b200946d74001800239dc00f80591cf1000673b8001003e39d40398e7900fe36bc0468d2100221e343ff81b11f8239fa000ce77003e02340008e77009601fc6d7801f1cf234846ba8e730016018471b8a8b1cfa122c46b40019cee012c03f8daf0002007c73c8e7f1bc234846ba8319001639cc0308e3700e22a2c5388e7d050a1c02000c0011aea004c00f8e791f8239fc002807f1b5e1e24262885b0362232424281771cf900160008d750026007c73c8e7500e60024036802b000a1e2442281451cf6185c09b4009803e39d40008d75002639e47e08e7f08da36ba000cfc11cfe007c73c8067053600140328009001a36bc01780011c361e9446b84850089007e24b801f1aea19842b5805182c6049a00fc01f00a2049a002c00500b50226002811880bb001402e4085800a052a03fc00506ad01ee002833480ef00147c7406b800a3182032c0051e19018e002811680bf00147a6404f800a3bda012c0051fa100260028008803f001424b805f1cfa01d4330820700ca013c73a8025003e3f446328e7f1a4202140e18437111e22647e98a5d1cf5009624b8daf000a125c0278e75002e017c73e80251bc201d400480650cc20fdc14287891fde19e4045889b00b610c4108866b02761b0423c404f892e00946f08063001639cc0308e37009e02bc1cf404f800a125c0128de100c6002c03a8e7300c238dc33080db040a092c027808080c7125c02b8d20804b001424b80750cc2040c03181271ce6009471b806b1cea08141f78371144a0e7a035c005092e009471b8e7300ee)) (q (ReplayFast.packedGroup 1 0x2152002c001001e0014004400d8002003c0058021009a001426c8001001e0134002808d007e002c74d8d2b048201f41678f311d463a94006888d1afa) (ReplayFast.packedGroup 0 0x1c000800b00422044002800b0002003c79880030032003400d802105fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29135 : (runProg 6 (evenMask 217) (s29135,get4 s29135 0) p29135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h41 h50 h57 h66 h85 h89 h97 h105 h114 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s29135 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3501,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5100,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,(R (R Z6075 u41 41) u105 105),Z1723,Z1723⟩,⟨(R u112 Z2478 112),(R (R Z7265 u41 41) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z263,Z3761,Z263,Z263⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5263,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨(R Z1922 u97 97),(R (R Z6376 u41 41) u105 105),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2781 u114 114),(R (R Z7617 u41 41) u105 105),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4772,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u57 Z1261 57),Z5424,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u112 Z2058 112),Z6744,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u123 Z3045 123)⟩,⟨⟨Z634,Z4933,Z634,Z634⟩,⟨(R u32 Z1521 32),Z5666,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2341,(R Z6987 u89 89),Z2341,Z2341⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5143,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z6150,Z1796,Z1796⟩,⟨(R u123 (R u113 Z2615 113) 123),(R (R Z7363 u41 41) u105 105),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨(R Z299 u66 66),Z3821,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u85 Z1130 85),Z5299,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1958,Z6535,Z1958,Z1958⟩,⟨Z2819,(R Z7708 u89 89),Z2819,Z2819⟩⟩,⟨⟨(R Z506 u66 66),Z4801,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R Z1354 u89 89),Z5467,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2177,(R (R Z6811 u41 41) u105 105),Z2177,Z2177⟩,(R u57 Z3106 57)⟩,⟨⟨Z668,Z4970,Z668,Z668⟩,⟨(R u96 Z1559 96),Z5744,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),Z7049,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3337⟩⟩,⟨⟨⟨Z160,Z3635,Z160,Z160⟩,⟨Z992,Z5183,Z992,Z992⟩,⟨Z1843,Z6238,Z1843,Z1843⟩,⟨Z2673,(R Z7440 u89 89),Z2673,Z2673⟩⟩,⟨⟨Z344,Z3866,Z344,Z344⟩,⟨(R u85 Z1175 85),Z5333,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1990,(R (R Z6576 u41 41) u105 105),Z1990,Z1990⟩,⟨Z2840,Z7765,Z2840,Z2840⟩⟩,⟨⟨Z546,Z4837,Z546,Z546⟩,⟨(R u32 Z1414 32),Z5514,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2237 u105 105),Z6859,(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R Z3156 u121 121)⟩,⟨⟨Z719,Z5015,Z719,Z719⟩,⟨(R u96 Z1602 96),Z5887,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),Z7136,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3395⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3677,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1029,Z5231,Z1029,Z1029⟩,⟨Z1866,(R (R Z6322 u41 41) u105 105),Z1866,Z1866⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R Z7524 u41 41) u105 105),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z377,Z4735,Z377,Z377⟩,⟨(R u32 Z1215 32),Z5376,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2022,(R (R Z6639 u41 41) u105 105),Z2022,Z2022⟩,⟨(R u122 Z2988 122),(R (R Z7822 u41 41) u105 105),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z595,Z4892,Z595,Z595⟩,⟨(R u96 Z1457 96),Z5592,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z6913,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3234 u59 59)⟩,⟨⟨Z765,Z5064,Z765,Z765⟩,⟨(R u32 Z1642 32),Z6014,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),(R (R Z7220 u41 41) u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3512,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z894,Z5116,Z894,Z894⟩,⟨(R (R Z1737 u33 33) u50 50),Z6086,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R (R Z7274 u41 41) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z270 u5 5),Z3793,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1114,Z5267,Z1114,Z1114⟩,⟨Z1931,Z6414,Z1931,Z1931⟩,⟨Z2787,(R Z7691 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z472,Z4779,Z472,Z472⟩,⟨Z1312,Z5436,Z1312,Z1312⟩,⟨(R u112 Z2067 112),Z6759,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u123 (R Z3049 u121 121) 123)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4942,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5681,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2346 u105 105),(R (R Z6994 u41 41) u105 105),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z968,Z5147,Z968,Z968⟩,⟨(R Z1813 u97 97),Z6180,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2645,Z7376,Z2645,Z2645⟩⟩,⟨⟨Z310,Z3827,Z310,Z310⟩,⟨Z1138,Z5305,Z1138,Z1138⟩,⟨Z1963,(R (R Z6543 u41 41) u105 105),Z1963,Z1963⟩,⟨Z2827,(R (R (R Z7717 u41 41) u89 89) u105 105),Z2827,Z2827⟩⟩,⟨⟨(R Z511 u66 66),Z4812,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1374,Z5475,Z1374,Z1374⟩,⟨(R u122 Z2181 122),(R Z6831 u89 89),(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R u57 Z3112 57)⟩,⟨⟨Z676,Z4987,Z676,Z676⟩,⟨(R u32 Z1574 32),Z5760,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),Z7076,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3357⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3644,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1010,Z5196,Z1010,Z1010⟩,⟨Z1848,(R (R Z6267 u41 41) u105 105),Z1848,Z1848⟩,⟨(R Z2677 u114 114),(R (R Z7461 u41 41) u105 105),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z348,Z3875,Z348,Z348⟩,⟨(R u85 Z1186 85),Z5343,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1997,(R (R Z6602 u41 41) u105 105),Z1997,Z1997⟩,⟨Z2866,(R (R Z7776 u41 41) u105 105),Z2866,Z2866⟩⟩,⟨⟨Z561,Z4843,Z561,Z561⟩,⟨(R u32 Z1425 32),Z5525,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),(R (R Z6865 u41 41) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3179 u58 58)⟩,⟨⟨Z724,Z5030,Z724,Z724⟩,⟨(R u96 Z1606 96),Z5954,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),(R (R Z7152 u41 41) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3710,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1036,Z5242,Z1036,Z1036⟩,⟨Z1870,Z6334,Z1870,Z1870⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7539 u41 41) u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z382,Z4739,Z382,Z382⟩,⟨(R u96 Z1229 96),Z5383,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2027,(R (R Z6651 u41 41) u105 105),Z2027,Z2027⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7839,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z606,Z4910,Z606,Z606⟩,⟨Z1476,Z5608,Z1476,Z1476⟩,⟨Z2304,(R (R Z6939 u41 41) u105 105),Z2304,Z2304⟩,(R u123 Z3249 123)⟩,⟨⟨Z770,Z5068,Z770,Z770⟩,⟨(R u96 Z1646 96),Z6038,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2463 48),(R (R (R Z7241 u41 41) u89 89) u105 105),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3534,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z920,Z5129,Z920,Z920⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6114,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z7282,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨Z282,Z3800,Z282,Z282⟩,⟨Z1121,Z5280,Z1121,Z1121⟩,⟨Z1948,Z6426,Z1948,Z1948⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7697 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z481 u9 9),Z4786,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1333 u58 58),Z5447,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2074 112),(R (R Z6786 u41 41) u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3077 u59 59)⟩,⟨⟨Z654,Z4948,Z654,Z654⟩,⟨(R u32 Z1535 32),Z5694,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),(R (R Z7009 u41 41) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,Z5159,Z980,Z980⟩,⟨Z1818,Z6202,Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7382 u41 41) u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3832,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1148,Z5315,Z1148,Z1148⟩,⟨Z1971,Z6553,Z1971,Z1971⟩,⟨Z2832,(R (R Z7741 u41 41) u105 105),Z2832,Z2832⟩⟩,⟨⟨Z522,Z4817,Z522,Z522⟩,⟨Z1394,Z5481,Z1394,Z1394⟩,⟨Z2198,(R Z6835 u89 89),Z2198,Z2198⟩,Z3121⟩,⟨⟨Z680,Z4996,Z680,Z680⟩,⟨(R u32 Z1578 32),Z5778,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R Z7118 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3378⟩⟩,⟨⟨⟨Z177,Z3656,Z177,Z177⟩,⟨Z1018,Z5203,Z1018,Z1018⟩,⟨Z1856,Z6274,Z1856,Z1856⟩,⟨(R u113 Z2712 113),(R (R Z7473 u41 41) u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z352,Z3879,Z352,Z352⟩,⟨(R u85 Z1190 85),Z5353,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2007,(R (R Z6629 u41 41) u105 105),Z2007,Z2007⟩,⟨Z2876,(R (R Z7797 u41 41) u105 105),Z2876,Z2876⟩⟩,⟨⟨Z565,Z4859,Z565,Z565⟩,⟨(R u96 Z1440 96),Z5550,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R (R Z6894 u41 41) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3184 u58 58)⟩,⟨⟨Z738,Z5045,Z738,Z738⟩,⟨(R u32 Z1627 32),Z5974,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2431 112),Z7162,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3719,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1040,Z5250,Z1040,Z1040⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6351,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2763,(R (R Z7551 u41 41) u105 105),Z2763,Z2763⟩⟩,⟨⟨Z391,Z4744,Z391,Z391⟩,⟨(R u96 Z1238 96),Z5390,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2035 48),Z6686,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u123 Z3031 123)⟩,⟨⟨Z613,Z4921,Z613,Z613⟩,⟨(R Z1490 u21 21),Z5616,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2315,(R (R Z6952 u41 41) u105 105),Z2315,Z2315⟩,(R u123 Z3256 123)⟩,⟨⟨Z774,Z5072,Z774,Z774⟩,⟨(R u96 Z1651 96),(R Z6058 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2468 48),Z7248,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3555,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5139,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6141 u41 41) u105 105),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2605 113),(R (R Z7313 u41 41) u105 105),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3816,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u85 Z1126 85),Z5290,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1954,(R Z6498 u89 89),Z1954,Z1954⟩,⟨Z2815,(R Z7701 u89 89),Z2815,Z2815⟩⟩,⟨⟨Z489,Z4791,Z489,Z489⟩,⟨Z1350,Z5459,Z1350,Z1350⟩,⟨(R (R Z2160 u41 41) u58 58),(R (R Z6799 u41 41) u105 105),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,(R u123 (R u122 Z3082 122) 123)⟩,⟨⟨Z663,Z4960,Z663,Z663⟩,⟨(R u96 Z1549 96),Z5727,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2361 48),(R (R Z7021 u41 41) u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3328⟩⟩,⟨⟨⟨Z153,Z3619,Z153,Z153⟩,⟨(R Z986 u81 81),Z5172,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1824,Z6214,Z1824,Z1824⟩,⟨Z2660,(R Z7434 u89 89),Z2660,Z2660⟩⟩,⟨⟨Z332,Z3860,Z332,Z332⟩,⟨Z1167,Z5321,Z1167,Z1167⟩,⟨Z1977,Z6570,Z1977,Z1977⟩,⟨Z2836,(R (R Z7750 u41 41) u105 105),Z2836,Z2836⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4826,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u123 Z1404 123),Z5497,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2224,Z6847,Z2224,Z2224⟩,Z3147⟩,⟨⟨Z702,Z5003,Z702,Z702⟩,⟨(R u32 Z1582 32),Z5842,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R Z7122 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3388⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3668,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1024,Z5217,Z1024,Z1024⟩,⟨Z1860,Z6298,Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R (R Z7494 u41 41) u105 105),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,Z3883,Z365,Z365⟩,⟨Z1201,Z5362,Z1201,Z1201⟩,⟨Z2016,(R (R Z6634 u41 41) u105 105),Z2016,Z2016⟩,⟨Z2892,Z7804,Z2892,Z2892⟩⟩,⟨⟨Z590,Z4868,Z590,Z590⟩,⟨(R u96 Z1450 96),Z5571,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),Z6908,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3208⟩,⟨⟨Z748,Z5060,Z748,Z748⟩,⟨(R u32 Z1633 32),Z5994,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2435 112),(R (R Z7195 u41 41) u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩⟩,⟨⟨⟨Z258,Z3756,Z258,Z258⟩,⟨(R u85 Z1077 85),Z5259,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1911,Z6366,Z1911,Z1911⟩,⟨Z2774,(R (R Z7605 u41 41) u105 105),Z2774,Z2774⟩⟩,⟨⟨Z405,Z4757,Z405,Z405⟩,⟨(R u96 Z1245 96),Z5407,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),Z6721,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u123 Z3035 123)⟩,⟨⟨Z618,Z4928,Z618,Z618⟩,⟨(R u85 Z1507 85),Z5637,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2331,(R Z6983 u89 89),Z2331,Z2331⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5084,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z6066,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),(R (R Z7258 u41 41) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5104,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1734 u33 33),(R (R Z6076 u41 41) u105 105),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2479 112),Z7268,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z265,Z3762,Z265,Z265⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5264,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨(R Z1923 u97 97),Z6378,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2782 u114 114),(R Z7688 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z459,Z4773,Z459,Z459⟩,⟨(R (R Z1275 u9 9) u17 17),Z5430,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2061 112),(R Z6753 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u123 (R Z3046 u121 121) 123)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4937,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5671,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2342 u105 105),(R Z6988 u89 89),(R Z2342 u105 105),(R Z2342 u105 105)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5144,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1797,Z6166,Z1797,Z1797⟩,⟨(R u123 (R u113 Z2616 113) 123),(R (R Z7370 u41 41) u105 105),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨(R u85 Z1131 85),Z5301,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1959,Z6538,Z1959,Z1959⟩,⟨Z2821,(R (R (R Z7712 u41 41) u89 89) u105 105),Z2821,Z2821⟩⟩,⟨⟨(R Z507 u66 66),Z4803,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1360,Z5472,Z1360,Z1360⟩,⟨(R u122 Z2178 122),Z6812,(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3108⟩,⟨⟨Z669,Z4971,Z669,Z669⟩,⟨(R u96 Z1560 96),Z5745,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2376 112),(R (R Z7061 u41 41) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3339⟩⟩,⟨⟨⟨Z161,Z3639,Z161,Z161⟩,⟨Z993,Z5184,Z993,Z993⟩,⟨Z1845,Z6242,Z1845,Z1845⟩,⟨Z2674,(R (R Z7446 u41 41) u105 105),Z2674,Z2674⟩⟩,⟨⟨Z345,Z3868,Z345,Z345⟩,⟨(R u85 Z1177 85),Z5339,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1992,Z6578,Z1992,Z1992⟩,⟨Z2841,(R (R Z7769 u41 41) u105 105),Z2841,Z2841⟩⟩,⟨⟨Z551,Z4839,Z551,Z551⟩,⟨(R u32 Z1418 32),Z5520,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2242,Z6862,Z2242,Z2242⟩,(R Z3157 u121 121)⟩,⟨⟨Z720,Z5020,Z720,Z720⟩,⟨(R u96 Z1603 96),Z5891,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2408 48),(R (R Z7138 u41 41) u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1030,Z5233,Z1030,Z1030⟩,⟨Z1867,(R (R Z6324 u41 41) u105 105),Z1867,Z1867⟩,⟨Z2734,Z7527,Z2734,Z2734⟩⟩,⟨⟨Z378,Z4736,Z378,Z378⟩,⟨(R u32 Z1218 32),Z5378,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2024,(R (R Z6640 u41 41) u105 105),Z2024,Z2024⟩,⟨(R u122 Z2991 122),(R (R Z7823 u41 41) u105 105),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z599,Z4903,Z599,Z599⟩,⟨(R u96 Z1458 96),Z5597,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),Z6916,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3235⟩,⟨⟨Z766,Z5065,Z766,Z766⟩,⟨(R u96 Z1643 96),Z6026,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),(R Z7238 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3528,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z906 u17 17) u50 50),Z5118,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1749,Z6098,Z1749,Z1749⟩,⟨(R u112 Z2485 112),(R (R Z7277 u41 41) u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z272 u5 5),Z3794,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1115,Z5271,Z1115,Z1115⟩,⟨Z1934,Z6418,Z1934,Z1934⟩,⟨Z2797,(R Z7692 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z475,Z4780,Z475,Z475⟩,⟨Z1315,Z5442,Z1315,Z1315⟩,⟨(R u112 Z2070 112),Z6760,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u123 (R Z3051 u121 121) 123)⟩,⟨⟨Z646,Z4943,Z646,Z646⟩,⟨(R u32 Z1532 32),Z5687,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2347 u105 105),Z6996,(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,Z5151,Z969,Z969⟩,⟨(R Z1814 u97 97),Z6182,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2646,(R (R Z7377 u41 41) u105 105),Z2646,Z2646⟩⟩,⟨⟨Z320,Z3829,Z320,Z320⟩,⟨Z1139,Z5306,Z1139,Z1139⟩,⟨Z1967,(R (R Z6544 u41 41) u105 105),Z1967,Z1967⟩,⟨Z2828,(R Z7719 u89 89),Z2828,Z2828⟩⟩,⟨⟨Z512,Z4813,Z512,Z512⟩,⟨(R Z1382 u59 59),Z5476,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u122 Z2182 122),(R (R (R Z6832 u41 41) u89 89) u105 105),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3115⟩,⟨⟨Z677,Z4992,Z677,Z677⟩,⟨(R u32 Z1575 32),Z5768,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),(R (R Z7088 u41 41) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3359⟩⟩,⟨⟨⟨Z172,Z3645,Z172,Z172⟩,⟨Z1015,Z5197,Z1015,Z1015⟩,⟨Z1850,(R (R Z6268 u41 41) u105 105),Z1850,Z1850⟩,⟨(R Z2678 u114 114),(R (R Z7468 u41 41) u105 105),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z349,Z3876,Z349,Z349⟩,⟨(R u85 Z1187 85),Z5345,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1999,Z6606,Z1999,Z1999⟩,⟨Z2867,(R (R Z7777 u41 41) u105 105),Z2867,Z2867⟩⟩,⟨⟨Z562,Z4848,Z562,Z562⟩,⟨(R u32 Z1430 32),Z5537,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R (R Z6868 u41 41) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3180 u58 58)⟩,⟨⟨Z735,Z5031,Z735,Z735⟩,⟨(R u96 Z1607 96),Z5962,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),(R (R Z7153 u41 41) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3713,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1037,Z5247,Z1037,Z1037⟩,⟨Z1871,Z6346,Z1871,Z1871⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7546 u41 41) u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z4741,Z383,Z383⟩,⟨(R u96 Z1232 96),Z5384,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2028,(R (R Z6652 u41 41) u105 105),Z2028,Z2028⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,⟨⟨Z607,Z4912,Z607,Z607⟩,⟨Z1482,Z5609,Z1482,Z1482⟩,⟨Z2305,Z6940,Z2305,Z2305⟩,(R u123 Z3250 123)⟩,⟨⟨Z771,Z5069,Z771,Z771⟩,⟨(R u96 Z1648 96),Z6042,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),(R Z7242 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z5132,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6131,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u113 Z2602 113),Z7283,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z288,Z3810,Z288,Z288⟩,⟨(R u85 Z1122 85),Z5286,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1950,Z6430,Z1950,Z1950⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z7698 u41 41) u89 89) u105 105),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z483 u9 9),Z4787,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1347,Z5448,Z1347,Z1347⟩,⟨(R u112 Z2076 112),(R Z6795 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3078 u58 58)⟩,⟨⟨Z656,Z4951,Z656,Z656⟩,⟨(R u96 Z1546 96),Z5712,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),(R (R Z7016 u41 41) u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3325⟩⟩,⟨⟨⟨Z139,Z3616,Z139,Z139⟩,⟨(R Z983 u81 81),Z5160,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1819,(R (R Z6205 u41 41) u105 105),Z1819,Z1819⟩,⟨(R (R Z2651 u50 50) u51 51),Z7394,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z328,Z3854,Z328,Z328⟩,⟨Z1155,Z5317,Z1155,Z1155⟩,⟨Z1972,Z6554,Z1972,Z1972⟩,⟨Z2833,Z7747,Z2833,Z2833⟩⟩,⟨⟨Z531,Z4818,Z531,Z531⟩,⟨(R u123 Z1395 123),Z5488,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2207,Z6839,Z2207,Z2207⟩,(R u57 Z3124 57)⟩,⟨⟨Z688,Z4997,Z688,Z688⟩,⟨(R u32 Z1579 32),Z5809,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),(R Z7119 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3380⟩⟩,⟨⟨⟨Z185,Z3661,Z185,Z185⟩,⟨Z1019,Z5211,Z1019,Z1019⟩,⟨Z1857,Z6278,Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z7475,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨Z1191,Z5354,Z1191,Z1191⟩,⟨Z2010,(R (R Z6630 u41 41) u105 105),Z2010,Z2010⟩,⟨Z2887,(R (R Z7798 u41 41) u105 105),Z2887,Z2887⟩⟩,⟨⟨Z567,Z4861,Z567,Z567⟩,⟨(R u96 Z1444 96),Z5552,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z6904,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u122 Z3189 122)⟩,⟨⟨Z739,Z5057,Z739,Z739⟩,⟨(R u32 Z1628 32),Z5978,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2432 112),Z7166,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3722,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1041,Z5253,Z1041,Z1041⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6358 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2764,(R (R (R Z7581 u41 41) u89 89) u105 105),Z2764,Z2764⟩⟩,⟨⟨Z400,Z4745,Z400,Z400⟩,⟨(R u96 Z1241 96),Z5397,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z6698,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u123 Z3032 123)⟩,⟨⟨Z614,Z4923,Z614,Z614⟩,⟨(R u85 Z1500 85),Z5618,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2318 u41 41),Z6961,(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3261⟩,⟨⟨Z775,Z5077,Z775,Z775⟩,⟨(R u96 Z1652 96),Z6062,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R (R Z7250 u41 41) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3560,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z5140,Z936,Z936⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6142 u41 41) u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R (R Z7325 u41 41) u105 105),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨(R Z295 u66 66),Z3817,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u85 Z1127 85),Z5292,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1955,(R (R (R Z6506 u41 41) u89 89) u105 105),Z1955,Z1955⟩,⟨Z2816,(R (R (R Z7705 u41 41) u89 89) u105 105),Z2816,Z2816⟩⟩,⟨⟨Z495,Z4792,Z495,Z495⟩,⟨(R u122 Z1351 122),Z5464,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R (R Z2161 u41 41) u58 58),Z6800,(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,(R u122 Z3092 122)⟩,⟨⟨Z665,Z4961,Z665,Z665⟩,⟨(R u96 Z1556 96),Z5733,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2362 48),(R Z7042 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3331⟩⟩,⟨⟨⟨Z155,Z3620,Z155,Z155⟩,⟨(R Z988 u81 81),Z5173,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1827,Z6218,Z1827,Z1827⟩,⟨Z2664,(R (R (R Z7437 u41 41) u89 89) u105 105),Z2664,Z2664⟩⟩,⟨⟨Z333,Z3861,Z333,Z333⟩,⟨Z1168,Z5326,Z1168,Z1168⟩,⟨Z1978,(R (R Z6573 u41 41) u105 105),Z1978,Z1978⟩,⟨Z2837,(R (R Z7753 u41 41) u105 105),Z2837,Z2837⟩⟩,⟨⟨Z539,Z4828,Z539,Z539⟩,⟨(R u123 Z1405 123),Z5498,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u123 Z2232 123),(R (R Z6849 u41 41) u105 105),(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R Z3152 u121 121)⟩,⟨⟨Z706,Z5007,Z706,Z706⟩,⟨(R u96 Z1599 96),Z5862,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2404 48),(R Z7123 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3392⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3670,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1025,Z5223,Z1025,Z1025⟩,⟨Z1863,(R Z6306 u89 89),Z1863,Z1863⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7495,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z366,Z3884,Z366,Z366⟩,⟨(R u32 Z1209 32),Z5368,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,(R (R Z6636 u41 41) u105 105),Z2018,Z2018⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7814,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z591,Z4870,Z591,Z591⟩,⟨(R u96 Z1451 96),Z5588,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),Z6909,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3211⟩,⟨⟨Z749,Z5061,Z749,Z749⟩,⟨(R u32 Z1636 32),(R (R Z6002 u41 41) u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),Z7202,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩⟩,⟨⟨⟨Z260,Z3758,Z260,Z260⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5260,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R Z1918 u97 97),Z6370,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2775,(R (R Z7612 u41 41) u105 105),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z4759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1247 96),Z5419,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),(R (R Z6724 u41 41) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u123 Z3042 123)⟩,⟨⟨Z621,Z4929,Z621,Z621⟩,⟨(R u85 Z1512 85),Z5638,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2335,(R Z6984 u89 89),Z2335,Z2335⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5088,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z6070,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),Z7260,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5110,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6078,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2480 112),(R (R Z7272 u41 41) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z268 u5 5),Z3763,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1095,Z5265,Z1095,Z1095⟩,⟨Z1924,Z6409,Z1924,Z1924⟩,⟨(R Z2783 u114 114),(R Z7689 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z470,Z4775,Z470,Z470⟩,⟨Z1307,Z5431,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z6754,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u123 (R Z3047 u121 121) 123)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4939,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5673,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2343 u105 105),Z6992,(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5145,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1801,Z6174,Z1801,Z1801⟩,⟨(R u113 Z2617 113),Z7371,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z3824,Z308,Z308⟩,⟨Z1133,Z5303,Z1133,Z1133⟩,⟨Z1960,(R (R Z6541 u41 41) u105 105),Z1960,Z1960⟩,⟨Z2822,(R (R (R Z7713 u41 41) u89 89) u105 105),Z2822,Z2822⟩⟩,⟨⟨(R Z509 u66 66),Z4804,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1362,Z5473,Z1362,Z1362⟩,⟨(R u122 Z2179 122),(R Z6829 u89 89),(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3109⟩,⟨⟨Z670,Z4979,Z670,Z670⟩,⟨(R u96 Z1561 96),Z5746,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2377 112),(R Z7071 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3351⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3641,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z999,Z5185,Z999,Z999⟩,⟨Z1846,(R Z6250 u89 89),Z1846,Z1846⟩,⟨(R Z2675 u114 114),(R (R Z7454 u41 41) u105 105),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z346,Z3873,Z346,Z346⟩,⟨(R u85 Z1178 85),Z5340,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1993,Z6586,Z1993,Z1993⟩,⟨Z2864,Z7770,Z2864,Z2864⟩⟩,⟨⟨Z559,Z4840,Z559,Z559⟩,⟨(R u32 Z1419 32),Z5522,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),(R (R Z6863 u41 41) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3158⟩,⟨⟨Z721,Z5024,Z721,Z721⟩,⟨(R u96 Z1604 96),Z5895,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z7139,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3707,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1031,Z5236,Z1031,Z1031⟩,⟨Z1868,Z6326,Z1868,Z1868⟩,⟨Z2750,Z7530,Z2750,Z2750⟩⟩,⟨⟨Z379,Z4737,Z379,Z379⟩,⟨(R u32 Z1219 32),Z5381,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,(R (R Z6649 u41 41) u105 105),Z2025,Z2025⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R (R Z7826 u41 41) u105 105),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z600,Z4904,Z600,Z600⟩,⟨Z1466,Z5599,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R (R Z6925 u41 41) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3236 u59 59)⟩,⟨⟨Z767,Z5066,Z767,Z767⟩,⟨(R u96 Z1644 96),Z6030,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),(R Z7239 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3531,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z5122,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6102,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2487 112),Z7278,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z276,Z3795,Z276,Z276⟩,⟨(R Z1117 u21 21),Z5272,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1937,(R (R Z6422 u41 41) u105 105),Z1937,Z1937⟩,⟨Z2807,(R Z7693 u89 89),Z2807,Z2807⟩⟩,⟨⟨Z479,Z4782,Z479,Z479⟩,⟨Z1324,Z5444,Z1324,Z1324⟩,⟨(R u112 Z2071 112),Z6763,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3052⟩,⟨⟨Z647,Z4945,Z647,Z647⟩,⟨(R u32 Z1533 32),Z5692,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),Z7000,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,Z5152,Z970,Z970⟩,⟨(R Z1815 u97 97),(R Z6190 u89 89),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2647,(R (R Z7378 u41 41) u105 105),Z2647,Z2647⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3830,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1140,Z5308,Z1140,Z1140⟩,⟨Z1968,Z6547,Z1968,Z1968⟩,⟨Z2830,(R Z7723 u89 89),Z2830,Z2830⟩⟩,⟨⟨Z518,Z4814,Z518,Z518⟩,⟨(R Z1383 u59 59),Z5477,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R Z2184 u105 105),(R Z6833 u89 89),(R Z2184 u105 105),(R Z2184 u105 105)⟩,(R u57 Z3117 57)⟩,⟨⟨Z678,Z4993,Z678,Z678⟩,⟨(R u32 Z1576 32),Z5773,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2387 112),Z7098,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3372⟩⟩,⟨⟨⟨Z175,Z3649,Z175,Z175⟩,⟨Z1016,Z5198,Z1016,Z1016⟩,⟨Z1853,Z6270,Z1853,Z1853⟩,⟨(R Z2680 u114 114),(R (R Z7469 u41 41) u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z350,Z3877,Z350,Z350⟩,⟨(R u85 Z1188 85),Z5346,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2004,Z6613,Z2004,Z2004⟩,⟨Z2870,(R (R Z7778 u41 41) u105 105),Z2870,Z2870⟩⟩,⟨⟨Z563,Z4850,Z563,Z563⟩,⟨(R u32 Z1431 32),Z5542,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),Z6880,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3181 u58 58)⟩,⟨⟨Z736,Z5042,Z736,Z736⟩,⟨(R u96 Z1608 96),Z5963,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),(R (R Z7154 u41 41) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3715,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1038,Z5248,Z1038,Z1038⟩,⟨Z1873,Z6349,Z1873,Z1873⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7547 u41 41) u105 105),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z385,Z4742,Z385,Z385⟩,⟨(R u96 Z1235 96),Z5385,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2029,Z6654,Z2029,Z2029⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩,⟨⟨Z611,Z4915,Z611,Z611⟩,⟨Z1485,Z5610,Z1485,Z1485⟩,⟨Z2310,Z6946,Z2310,Z2310⟩,Z3252⟩,⟨⟨Z772,Z5070,Z772,Z772⟩,⟨(R u96 Z1649 96),Z6046,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2466 48),(R Z7243 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3542,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5133,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1765,Z6134,Z1765,Z1765⟩,⟨(R u123 (R u113 Z2603 113) 123),Z7286,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z289,Z3811,Z289,Z289⟩,⟨(R u85 Z1124 85),Z5287,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1951,Z6434,Z1951,Z1951⟩,⟨(R Z2812 u51 51),(R Z7699 u89 89),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R Z484 u9 9),Z4789,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u122 Z1348 122),Z5453,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2136,Z6796,Z2136,Z2136⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨Z658,Z4954,Z658,Z658⟩,⟨(R u96 Z1547 96),Z5720,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),(R (R Z7017 u41 41) u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3326⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨(R Z984 u81 81),Z5163,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1821,(R (R Z6206 u41 41) u105 105),Z1821,Z1821⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7404 u41 41) u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z330,Z3858,Z330,Z330⟩,⟨Z1158,Z5318,Z1158,Z1158⟩,⟨Z1974,Z6555,Z1974,Z1974⟩,⟨Z2834,(R (R Z7748 u41 41) u105 105),Z2834,Z2834⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4819,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u123 Z1396 123),Z5489,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z6841 u41 41) u105 105),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3133⟩,⟨⟨Z694,Z4998,Z694,Z694⟩,⟨(R u32 Z1580 32),Z5817,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2401,(R Z7120 u89 89),Z2401,Z2401⟩,Z3384⟩⟩,⟨⟨⟨Z186,Z3663,Z186,Z186⟩,⟨Z1022,Z5212,Z1022,Z1022⟩,⟨Z1858,Z6290,Z1858,Z1858⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7491,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨Z1193,Z5356,Z1193,Z1193⟩,⟨Z2014,(R (R Z6631 u41 41) u105 105),Z2014,Z2014⟩,⟨Z2890,(R (R Z7799 u41 41) u105 105),Z2890,Z2890⟩⟩,⟨⟨Z586,Z4862,Z586,Z586⟩,⟨(R u96 Z1445 96),Z5558,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R Z6906 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u122 Z3191 122)⟩,⟨⟨Z740,Z5058,Z740,Z740⟩,⟨(R u32 Z1629 32),(R Z5986 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2433 112),Z7169,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3432⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3724,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1070 85),Z5254,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6361,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2768,(R (R Z7590 u41 41) u105 105),Z2768,Z2768⟩⟩,⟨⟨Z403,Z4746,Z403,Z403⟩,⟨(R u96 Z1242 96),Z5398,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),Z6714,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u123 Z3033 123)⟩,⟨⟨Z616,Z4926,Z616,Z616⟩,⟨(R u85 Z1501 85),Z5620,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2329,(R (R Z6964 u41 41) u105 105),Z2329,Z2329⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z777,Z5078,Z777,Z777⟩,⟨(R u96 Z1653 96),Z6063,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),Z7252,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,Z5141,Z941,Z941⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6143 u41 41) u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R (R (R Z7346 u41 41) u89 89) u105 105),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3818,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u85 Z1128 85),Z5293,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1956,(R (R (R Z6508 u41 41) u89 89) u105 105),Z1956,Z1956⟩,⟨Z2817,(R Z7706 u89 89),Z2817,Z2817⟩⟩,⟨⟨Z497,Z4798,Z497,Z497⟩,⟨(R u122 Z1352 122),Z5465,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R Z2162 u58 58),Z6808,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u122 Z3094 122)⟩,⟨⟨Z666,Z4967,Z666,Z666⟩,⟨(R u96 Z1557 96),Z5738,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2363 48),(R (R Z7046 u41 41) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3333⟩⟩,⟨⟨⟨Z158,Z3632,Z158,Z158⟩,⟨Z989,Z5178,Z989,Z989⟩,⟨Z1828,Z6230,Z1828,Z1828⟩,⟨Z2671,(R Z7438 u89 89),Z2671,Z2671⟩⟩,⟨⟨Z336,Z3863,Z336,Z336⟩,⟨(R Z1169 u21 21),Z5328,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1981,(R (R Z6574 u41 41) u105 105),Z1981,Z1981⟩,⟨Z2838,Z7758,Z2838,Z2838⟩⟩,⟨⟨Z542,Z4829,Z542,Z542⟩,⟨(R u123 Z1406 123),Z5511,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2233,(R (R Z6856 u41 41) u105 105),Z2233,Z2233⟩,(R Z3153 u121 121)⟩,⟨⟨Z714,Z5012,Z714,Z714⟩,⟨(R u96 Z1600 96),Z5879,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2405 48),(R Z7124 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3393⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3672,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1027,Z5224,Z1027,Z1027⟩,⟨Z1864,Z6314,Z1864,Z1864⟩,⟨(R u113 Z2724 113),(R Z7512 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z372,Z3885,Z372,Z372⟩,⟨(R u32 Z1210 32),Z5373,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2019,(R (R Z6637 u41 41) u105 105),Z2019,Z2019⟩,⟨(R u122 Z2984 122),(R (R Z7818 u41 41) u105 105),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z593,Z4871,Z593,Z593⟩,⟨(R u96 Z1452 96),Z5589,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R (R Z6910 u41 41) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3226⟩,⟨⟨Z761,Z5062,Z761,Z761⟩,⟨(R u32 Z1638 32),Z6006,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2437 112),(R Z7204 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩⟩,⟨⟨⟨Z261,Z3759,Z261,Z261⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5261,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R Z1919 u97 97),(R (R Z6373 u41 41) u105 105),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2776,(R (R Z7613 u41 41) u105 105),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z437 65),Z4763,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1255,Z5421,Z1255,Z1255⟩,⟨(R u48 Z2048 48),(R Z6737 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u123 Z3043 123)⟩,⟨⟨Z622,Z4931,Z622,Z622⟩,⟨(R Z1515 u89 89),Z5658,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2336,(R (R (R Z6985 u41 41) u89 89) u105 105),Z2336,Z2336⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5091,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),(R (R Z6073 u41 41) u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),Z7261,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3510,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z5111,Z883,Z883⟩,⟨(R (R Z1736 u33 33) u50 50),Z6082,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R Z7273 u41 41) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z269 u5 5),Z3764,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1112,Z5266,Z1112,Z1112⟩,⟨Z1930,Z6411,Z1930,Z1930⟩,⟨(R Z2785 u114 114),(R (R (R Z7690 u41 41) u89 89) u105 105),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z471,Z4778,Z471,Z471⟩,⟨Z1309,Z5434,Z1309,Z1309⟩,⟨(R u112 Z2065 112),(R (R Z6757 u41 41) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4940,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5679,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2344 u105 105),Z6993,(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z967,Z5146,Z967,Z967⟩,⟨(R Z1812 u97 97),Z6178,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2628,Z7373,Z2628,Z2628⟩⟩,⟨⟨Z309,Z3825,Z309,Z309⟩,⟨Z1134,Z5304,Z1134,Z1134⟩,⟨Z1962,(R (R Z6542 u41 41) u105 105),Z1962,Z1962⟩,⟨Z2823,(R (R (R Z7714 u41 41) u89 89) u105 105),Z2823,Z2823⟩⟩,⟨⟨(R Z510 u66 66),Z4806,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1371,Z5474,Z1371,Z1371⟩,⟨Z2180,(R Z6830 u89 89),Z2180,Z2180⟩,(R u57 Z3111 57)⟩,⟨⟨Z671,Z4981,Z671,Z671⟩,⟨(R u32 Z1573 32),Z5754,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2378 112),(R (R Z7075 u41 41) u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3352⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3642,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1005,Z5186,Z1005,Z1005⟩,⟨Z1847,(R (R Z6266 u41 41) u105 105),Z1847,Z1847⟩,⟨(R Z2676 u114 114),Z7455,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z347,Z3874,Z347,Z347⟩,⟨(R u85 Z1185 85),Z5342,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1996,Z6598,Z1996,Z1996⟩,⟨Z2865,Z7772,Z2865,Z2865⟩⟩,⟨⟨Z560,Z4842,Z560,Z560⟩,⟨(R u32 Z1424 32),Z5523,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),(R (R Z6864 u41 41) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3167⟩,⟨⟨Z723,Z5027,Z723,Z723⟩,⟨(R u96 Z1605 96),Z5951,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),(R (R Z7145 u41 41) u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3412⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3708,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1035,Z5238,Z1035,Z1035⟩,⟨Z1869,Z6330,Z1869,Z1869⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7532 u41 41) u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z380,Z4738,Z380,Z380⟩,⟨(R u32 Z1221 32),Z5382,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2026,(R (R Z6650 u41 41) u105 105),Z2026,Z2026⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R (R Z7829 u41 41) u105 105),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z605,Z4909,Z605,Z605⟩,⟨Z1472,Z5603,Z1472,Z1472⟩,⟨Z2295,Z6938,Z2295,Z2295⟩,(R u123 Z3248 123)⟩,⟨⟨Z768,Z5067,Z768,Z768⟩,⟨(R u96 Z1645 96),Z6034,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),(R Z7240 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3533,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z5127,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6110,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u113 Z2511 113),Z7279,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3799,Z281,Z281⟩,⟨(R Z1119 u21 21),Z5277,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1943,(R (R Z6424 u41 41) u105 105),Z1943,Z1943⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7696 u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z480 u9 9),Z4785,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1330 u58 58),Z5445,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2073 112),(R (R Z6772 u41 41) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z650,Z4946,Z650,Z650⟩,⟨(R u32 Z1534 32),Z5693,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R (R Z7002 u41 41) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,Z5157,Z979,Z979⟩,⟨(R Z1817 u97 97),Z6198,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7379 u41 41) u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3831,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1147,Z5312,Z1147,Z1147⟩,⟨Z1969,Z6550,Z1969,Z1969⟩,⟨Z2831,(R (R Z7734 u41 41) u105 105),Z2831,Z2831⟩⟩,⟨⟨Z519,Z4816,Z519,Z519⟩,⟨(R Z1385 u59 59),Z5480,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2189,(R Z6834 u89 89),Z2189,Z2189⟩,(R u57 Z3118 57)⟩,⟨⟨Z679,Z4994,Z679,Z679⟩,⟨(R u32 Z1577 32),Z5777,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2388 112),(R (R Z7100 u41 41) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3375⟩⟩,⟨⟨⟨Z176,Z3651,Z176,Z176⟩,⟨Z1017,Z5202,Z1017,Z1017⟩,⟨Z1854,Z6272,Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R (R Z7470 u41 41) u105 105),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z351,Z3878,Z351,Z351⟩,⟨(R u85 Z1189 85),Z5348,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2006,Z6614,Z2006,Z2006⟩,⟨Z2872,(R (R Z7781 u41 41) u105 105),Z2872,Z2872⟩⟩,⟨⟨Z564,Z4854,Z564,Z564⟩,⟨(R u32 Z1432 32),Z5544,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z6890 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3182⟩,⟨⟨Z737,Z5043,Z737,Z737⟩,⟨Z1624,Z5970,Z1624,Z1624⟩,⟨(R u112 Z2430 112),(R (R Z7157 u41 41) u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1039,Z5249,Z1039,Z1039⟩,⟨(R (R Z1893 u5 5) u33 33),Z6350,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2762,(R (R Z7548 u41 41) u105 105),Z2762,Z2762⟩⟩,⟨⟨Z386,Z4743,Z386,Z386⟩,⟨(R u96 Z1236 96),Z5389,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2032 48),Z6670,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u123 Z3030 123)⟩,⟨⟨Z612,Z4916,Z612,Z612⟩,⟨Z1489,Z5611,Z1489,Z1489⟩,⟨Z2311,Z6949,Z2311,Z2311⟩,(R u123 Z3255 123)⟩,⟨⟨Z773,Z5071,Z773,Z773⟩,⟨(R u96 Z1650 96),Z6050,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2467 48),(R Z7244 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3553,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5138,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1770,Z6138,Z1770,Z1770⟩,⟨(R u113 Z2604 113),(R (R Z7300 u41 41) u105 105),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z293,Z3813,Z293,Z293⟩,⟨(R u85 Z1125 85),Z5288,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1953,Z6446,Z1953,Z1953⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7700 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z488,Z4790,Z488,Z488⟩,⟨(R u122 Z1349 122),Z5457,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6797,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨Z660,Z4956,Z660,Z660⟩,⟨(R u96 Z1548 96),Z5723,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R (R Z7018 u41 41) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3327⟩⟩,⟨⟨⟨Z152,Z3618,Z152,Z152⟩,⟨(R Z985 u81 81),Z5167,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1822,(R (R Z6208 u41 41) u105 105),Z1822,Z1822⟩,⟨Z2659,(R (R Z7416 u41 41) u105 105),Z2659,Z2659⟩⟩,⟨⟨Z331,Z3859,Z331,Z331⟩,⟨Z1166,Z5320,Z1166,Z1166⟩,⟨Z1976,Z6566,Z1976,Z1976⟩,⟨Z2835,(R (R Z7749 u41 41) u105 105),Z2835,Z2835⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4825,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1403,Z5493,Z1403,Z1403⟩,⟨(R u123 Z2223 123),Z6842,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3141⟩,⟨⟨Z697,Z5001,Z697,Z697⟩,⟨(R u32 Z1581 32),Z5841,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7121 u41 41) u89 89) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3385⟩⟩,⟨⟨⟨Z187,Z3665,Z187,Z187⟩,⟨Z1023,Z5215,Z1023,Z1023⟩,⟨Z1859,Z6294,Z1859,Z1859⟩,⟨(R u113 Z2718 113),Z7492,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z359,Z3882,Z359,Z359⟩,⟨Z1199,Z5357,Z1199,Z1199⟩,⟨Z2015,(R (R Z6632 u41 41) u105 105),Z2015,Z2015⟩,⟨Z2891,(R (R Z7802 u41 41) u105 105),Z2891,Z2891⟩⟩,⟨⟨Z588,Z4867,Z588,Z588⟩,⟨(R u96 Z1446 96),Z5566,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z6907,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u122 Z3201 122)⟩,⟨⟨Z747,Z5059,Z747,Z747⟩,⟨(R u32 Z1632 32),Z5991,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2434 112),(R (R Z7181 u41 41) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩⟩,⟨⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u85 Z1072 85),Z5258,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1899,Z6363,Z1899,Z1899⟩,⟨Z2769,(R (R Z7598 u41 41) u105 105),Z2769,Z2769⟩⟩,⟨⟨Z404,Z4751,Z404,Z404⟩,⟨(R u96 Z1244 96),Z5402,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),(R Z6720 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u123 Z3034 123)⟩,⟨⟨Z617,Z4927,Z617,Z617⟩,⟨(R u85 Z1506 85),Z5624,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2330,(R Z6982 u89 89),Z2330,Z2330⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5083,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z6064,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),Z7256,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3569,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5142,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6144 u41 41) u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2614 113),(R (R Z7355 u41 41) u105 105),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3820,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u85 Z1129 85),Z5298,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1957,(R Z6510 u89 89),Z1957,Z1957⟩,⟨Z2818,(R Z7707 u89 89),Z2818,Z2818⟩⟩,⟨⟨Z504,Z4799,Z504,Z504⟩,⟨(R u122 Z1353 122),Z5466,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u122 Z2176 122),Z6809,(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3105⟩,⟨⟨Z667,Z4969,Z667,Z667⟩,⟨(R u96 Z1558 96),Z5743,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2364 48),Z7048,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3335⟩⟩,⟨⟨⟨Z159,Z3633,Z159,Z159⟩,⟨Z990,Z5181,Z990,Z990⟩,⟨Z1834,Z6234,Z1834,Z1834⟩,⟨Z2672,(R Z7439 u89 89),Z2672,Z2672⟩⟩,⟨⟨Z343,Z3864,Z343,Z343⟩,⟨Z1173,Z5331,Z1173,Z1173⟩,⟨Z1989,(R (R Z6575 u41 41) u105 105),Z1989,Z1989⟩,⟨Z2839,Z7762,Z2839,Z2839⟩⟩,⟨⟨Z543,Z4831,Z543,Z543⟩,⟨(R Z1407 u89 89),Z5512,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u123 Z2235 123),Z6857,(R u123 Z2235 123),(R u123 Z2235 123)⟩,(R Z3154 u121 121)⟩,⟨⟨Z718,Z5014,Z718,Z718⟩,⟨(R u96 Z1601 96),Z5883,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2406 48),(R (R Z7130 u41 41) u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3394⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3675,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1028,Z5230,Z1028,Z1028⟩,⟨Z1865,Z6318,Z1865,Z1865⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R (R Z7515 u41 41) u89 89) u105 105),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z374,Z3886,Z374,Z374⟩,⟨(R u32 Z1212 32),Z5375,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,(R (R Z6638 u41 41) u105 105),Z2021,Z2021⟩,⟨(R u122 Z2985 122),(R (R Z7819 u41 41) u105 105),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z594,Z4874,Z594,Z594⟩,⟨(R u96 Z1456 96),Z5591,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z6912,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3233 u59 59)⟩,⟨⟨Z762,Z5063,Z762,Z762⟩,⟨(R u32 Z1640 32),Z6010,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2456 48),(R (R Z7208 u41 41) u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3439⟩⟩,⟨⟨⟨Z262,Z3760,Z262,Z262⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5262,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R Z1920 u97 97),(R (R Z6374 u41 41) u105 105),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2780,(R (R Z7614 u41 41) u105 105),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z443 65),Z4768,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 Z1258 57),Z5422,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u48 Z2050 48),(R (R Z6741 u41 41) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u123 Z3044 123)⟩,⟨⟨Z628,Z4932,Z628,Z628⟩,⟨(R u32 Z1520 32),Z5665,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2337,(R Z6986 u89 89),Z2337,Z2337⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5097,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,(R (R Z6074 u41 41) u105 105),Z1712,Z1712⟩,⟨(R u112 Z2477 112),Z7264,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29135 ok29135)
