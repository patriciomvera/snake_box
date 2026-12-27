import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36996 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3195173) (lf 8781596017478249103382) (lf 286731)) (node (lf 1071961176731410598) (lf 7822347307946563190800) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121509793849541) (lf 7822239234749645635624) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958055) (lf 127554154610714) (lf 1958055) (lf 1958055))) (node (node (lf 113261375897743) (lf 3195219) (lf 115460666966066) (lf 113261375897743)) (node (lf 93696104730989123407855638) (lf 7896107267041817853976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1522266157846528083) (lf 7600869301964008489006) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507192107241) (lf 16778215457) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10404224882845128286218) (lf 3244411) (lf 8781713136357328388164) (lf 10404224882845128286218)) (node (lf 4094124085) (lf 7379508363183486566428) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 8043744288718243676218) (lf 5973385289) (lf 5973385289)) (node (lf 68727732002875) (lf 15570403340) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1315079681179164706) (lf 7600743184681767469072) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1613893) (lf 7600833264370896437278) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 17248124940) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 1062940778772611092) (lf 1056881) (lf 1056881)))) (node (node (node (lf 5033271307) (lf 3162419) (lf 15570518042) (lf 5033271307)) (node (lf 11879702673) (lf 7379400274593406222360) (lf 11879702673) (lf 11879702673)) (node (lf 8707854109071898083468) (lf 9298086847040151207976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742795) (lf 1107975679092113444) (lf 7315742795) (lf 7315742795))) (node (node (lf 936845490254913676) (lf 3391835) (lf 15570911306) (lf 936845490254913676)) (node (lf 9076653869361651925142) (lf 9298140881439586730008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972254741) (lf 7896134300734210031662) (lf 48933972254741) (lf 48933972254741)) (node (lf 1675405039931916340) (lf 1062960573539254346) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 85835946946058649289785356) (lf 3539327) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091061) (lf 8855274910680699322396) (lf 16980091061) (lf 16980091061)) (node (lf 9150562459341049888920) (lf 9372081006510169096264) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2072701) (lf 1044917586451677198) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 9371648630159615164432) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 7822239229252087496734) (lf 1646665) (lf 1646665)) (node (lf 6376087583) (lf 9529729038) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 909834881834975252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9887797121271134789642) (lf 3522875) (lf 129753378816036) (lf 9887797121271134789642)) (node (lf 12215287987) (lf 8855148807692109463576) (lf 12215287987) (lf 12215287987)) (node (lf 131405532717199) (lf 6862999537914772619308) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 1125991177113255974) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1252047979033116695) (lf 3178861) (lf 16779116666) (lf 1252047979033116695)) (node (lf 12416639145) (lf 8855148809891132719132) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 9372026949020989390894) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684412239320891446) (lf 1157559260625666158) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 86441664369572614550798358) (lf 963856087935901724) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325111) (lf 7896134290838605381660) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 9298122900026426048596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 130851414065166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1417261) (lf 6420241635954756255760) (lf 1417261) (lf 1417261)) (node (lf 43435877294091) (lf 7600959365160463040542) (lf 43435877294091) (lf 43435877294091)) (node (lf 17114587295) (lf 1318932) (lf 17114587295) (lf 17114587295)) (node (lf 3440913) (lf 137454523727892) (lf 3440913) (lf 3440913)))) (node (node (node (lf 25840603750411) (lf 3211591) (lf 137450094542886) (lf 25840603750411)) (node (lf 134702591025317) (lf 7822203197156533583896) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965257) (lf 8855274919476792344620) (lf 7583965257) (lf 7583965257)) (node (lf 13503584176538449985582) (lf 17248698450) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 119309428007063) (lf 3342709) (lf 1044946176170344498) (lf 119309428007063)) (node (lf 94905178124558541550665754) (lf 7600833263271384809500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748119) (lf 9371873831031705026614) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259286072) (lf 1044917586317459468) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1318945) (lf 1144026463994478627) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 9298239962830412316700) (lf 1564861) (lf 1564861)) (node (lf 138003407790235) (lf 134151224172660) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711701987074490430) (lf 127553415331860) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1062952877763625100) (lf 7822239221555506102288) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14631403723) (lf 8043744273325080887326) (lf 14631403723) (lf 14631403723)) (node (lf 1826977) (lf 127554154577942) (lf 1826977) (lf 1826977)) (node (lf 3162395) (lf 111060741341206) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1613989) (lf 3326245) (lf 1108013061749260310) (lf 1613989)) (node (lf 3288719405) (lf 8855391997673941401616) (lf 3288719405) (lf 3288719405)) (node (lf 121509793849485) (lf 7379535391378320605224) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175145161) (lf 1157562553523453978) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288473615) (lf 3342675) (lf 134152364916786) (lf 3288473615)) (node (lf 135802102669491) (lf 9371846792941266337816) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410953392339) (lf 8855256906177794457646) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507057856721) (lf 882803394304573490) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10404369013426501148682) (lf 3391869) (lf 9224434997425697816650) (lf 10404369013426501148682)) (node (lf 4094074925) (lf 7822239228152575868956) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 9371927876426256826426) (lf 5973286937) (lf 5973286937)) (node (lf 13946306041455445885018) (lf 135249326424076) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 12148088997) (lf 9297843639466133225488) (lf 12148088997) (lf 12148088997)) (node (lf 178126521434181) (lf 7379481342685233922078) (lf 178126521434181) (lf 178126521434181)) (node (lf 16980353243) (lf 909804099200434188) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 11945787412) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1155085) (lf 3326259) (lf 135250265948186) (lf 1155085)) (node (lf 16174686381) (lf 8043483061248158040088) (lf 16174686381) (lf 16174686381)) (node (lf 5302214671) (lf 9298113868637915480104) (lf 5302214671) (lf 5302214671)) (node (lf 1941613) (lf 11140382753) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3408225) (lf 135253487173706) (lf 46732801187861)) (node (lf 1515577) (lf 6198817663272125448220) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 9298086850338686091310) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641074869) (lf 1107996569813041226) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 121506572230797) (lf 702645107102547992) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298010295745849426076) (lf 7527172387765978988572) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626206978075) (lf 9372081008709192351820) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366109) (lf 1044919785474965518) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3288670247) (lf 7379409277394614468624) (lf 3288670247) (lf 3288670247)) (node (lf 663625) (lf 9297978755151535980574) (lf 663625) (lf 663625)) (node (lf 8523604047) (lf 801729253887852558) (lf 8523604047) (lf 8523604047)) (node (lf 3514795) (lf 1126007667169984532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13758505101) (lf 3440961) (lf 137449960325156) (lf 13758505101)) (node (lf 33538661834789) (lf 6715371531134182948888) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071971074416656526) (lf 7822230229749414133804) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 138554573168812) (lf 17248436274) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 118209782210711) (lf 3285391) (lf 137454792163436) (lf 118209782210711)) (node (lf 12416622745) (lf 6862945485923151052828) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 8043618184630142189620) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 1157562559697469558) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 105014032031895) (lf 918828887084204067) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819292319) (lf 7896161312436369653788) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439131) (lf 9372081013107238862932) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 9076599803072016171022) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 90673421238059478307602444) (lf 7600833256674315042832) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 58829979639883) (lf 8855337962174994251806) (lf 58829979639883) (lf 58829979639883)) (node (lf 1056863) (lf 111061479538708) (lf 1056863) (lf 1056863)) (node (lf 3178773) (lf 84672461881366) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9961448981879765196810) (lf 3342663) (lf 7748515307749944885286) (lf 9961448981879765196810)) (node (lf 1098981675520925874) (lf 7379517368183718068248) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14027448521) (lf 8855337969871575646252) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735759) (lf 2105576) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118759605141657) (lf 3309943) (lf 1099005864373551154) (lf 118759605141657)) (node (lf 138001394393243) (lf 9297933718055750565916) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804653068439) (lf 8855401025763917086774) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775456473) (lf 90169349013516) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270353) (lf 1144031961552699427) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 6715371534432717832222) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029609626) (lf 141296639574028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578824415) (lf 747682203089190932) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 61026184060967) (lf 8043618164838932889616) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 8855419026968287068190) (lf 42336231399437) (lf 42336231399437)) (node (lf 1810593) (lf 1098966829831716886) (lf 1810593) (lf 1810593)) (node (lf 3375389) (lf 130851950936086) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 4899282961) (lf 3260711) (lf 7231871359099246788634) (lf 4899282961)) (node (lf 3288703017) (lf 9298239956233342550032) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 7822320299542938452008) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638012073) (lf 11007172644) (lf 15638012073) (lf 15638012073))) (node (node (lf 5436219409) (lf 3473749) (lf 115461874925636) (lf 5436219409)) (node (lf 135802505322675) (lf 9298086838244058185752) (lf 135802505322675) (lf 135802505322675)) (node (lf 14631469267) (lf 8043618181331607306286) (lf 14631469267) (lf 14631469267)) (node (lf 9445818464107209818288) (lf 127556503478340) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 119857371906203) (lf 3506557) (lf 1108013065775792210) (lf 119857371906203)) (node (lf 8389107757) (lf 9297978754052024352796) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 9298086864632337252424) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140411) (lf 9224479999337111142412) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 30239724216359) (lf 6862891436130552741904) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295834821) (lf 8043564129339985739806) (lf 14295834821) (lf 14295834821)) (node (lf 14832803997) (lf 1107974028415385612) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 1900564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42333143932939) (lf 3408183) (lf 91270471270436) (lf 42333143932939)) (node (lf 8855234388183685070992) (lf 6198817661073102192664) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7449731087) (lf 9371909852132142661672) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478765) (lf 882796797234806822) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1243039680132513813) (lf 3514795) (lf 130855977467986) (lf 1243039680132513813)) (node (lf 8120639543) (lf 6715326497336932417564) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530437) (lf 9298113871936450363438) (lf 119311307530437) (lf 119311307530437)) (node (lf 136355885252788) (lf 141303083761772) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 990895282853224588) (lf 819738698689306648) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341791) (lf 8043681221830785957916) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195851) (lf 9298122896727891165262) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792889672658288700) (lf 91268994875406) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104447402149) (lf 8043492064049366286352) (lf 128104447402149) (lf 128104447402149)) (node (lf 118761216090308) (lf 7600896314765679738910) (lf 118761216090308) (lf 118761216090308)) (node (lf 14967070927) (lf 945844441963970574) (lf 14967070927) (lf 14967070927)) (node (lf 3260681) (lf 1098989367538040852) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13758734477) (lf 3547567) (lf 107763280150566) (lf 13758734477)) (node (lf 64324987297813) (lf 9297915701458217795608) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 9150395803058917769260) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 17248583748) (lf 1957999) (lf 1957999))) (node (node (lf 117659959230615) (lf 3441009) (lf 135256305746036) (lf 117659959230615)) (node (lf 1531963) (lf 7895963154052764991516) (lf 1531963) (lf 1531963)) (node (lf 6376054867) (lf 8043618185729653817398) (lf 6376054867) (lf 6376054867)) (node (lf 17114783959) (lf 693631310173995020) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014031999119) (lf 1080959575597105187) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 8043744272225569259548) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066955) (lf 9372026973210245202010) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243729007) (lf 1071984264193359886) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 103915460010125) (lf 9150359758868735950864) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328519692063703115) (lf 7896134291938117009438) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 729169) (lf 135250735710228) (lf 729169) (lf 729169)) (node (lf 3326229) (lf 6125057705276382412822) (lf 3326229) (lf 3326229)))) (node (node (node (lf 96217938927759) (lf 3260747) (lf 9076680881059448520742) (lf 96217938927759)) (node (lf 1499191) (lf 8855256894083166552088) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 9371864818334892130348) (lf 16174948557) (lf 16174948557)) (node (lf 17114718383) (lf 17248911468) (lf 17114718383) (lf 17114718383))) (node (node (lf 50029859676187) (lf 3424633) (lf 9076897060438632464434) (lf 50029859676187)) (node (lf 138001260109979) (lf 7527055294175667142684) (lf 138001260109979) (lf 138001260109979)) (node (lf 1108004270019068054) (lf 9372062982216054931510) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445854497302812360888) (lf 1044926382410612748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319057) (lf 5756068777307456864272) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 7895963155152276619294) (lf 2105533) (lf 2105533)) (node (lf 6241869909) (lf 1157509776025010188) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099734106302) (lf 747687700647411732) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11142328850567662002190) (lf 7896107262643771342864) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 59928551661581) (lf 9298239963929923944478) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105553) (lf 10335035418) (lf 2105553) (lf 2105553)) (node (lf 3490077) (lf 7231925400095752077334) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 145140367032336) (lf 3457325) (lf 97866870046746) (lf 145140367032336)) (node (lf 7583703081) (lf 6346382606463792283672) (lf 7583703081) (lf 7583703081)) (node (lf 8117504253868195217548) (lf 9371864816135868874792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835670185) (lf 127554355994660) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114910844559503) (lf 3424599) (lf 134153572876356) (lf 114910844559503)) (node (lf 105015642742935) (lf 9371900836136794882072) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995624981) (lf 7822320302841473335342) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 1126007669787672644) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 3408255) (lf 1126035162343096438) (lf 1286173)) (node (lf 12685107357) (lf 7600896313666168111132) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 8855401035659521736776) (lf 14564368537) (lf 14564368537)) (node (lf 139654890217658) (lf 1107963581577723918) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 100617059377319) (lf 7895909104260166680592) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167328840) (lf 8043591150937750011934) (lf 179226167328840) (lf 179226167328840)) (node (lf 1826911) (lf 725162012908371982) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 16509747220) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217805837) (lf 3359035) (lf 107763145932836) (lf 42334217805837)) (node (lf 1378133375302656034) (lf 7600770210677578252312) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 114912858300559) (lf 6641611587432091074604) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722466349) (lf 141302814785574) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447000599) (lf 3228003) (lf 15839592556) (lf 47832447000599)) (node (lf 3825541145) (lf 7600770212876601507868) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 9298122879135705120814) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511255) (lf 137454524047482) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52228882915351) (lf 1116976278524944408) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341879) (lf 7600977378459460927516) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 9372026966613175435342) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245757) (lf 111060204470286) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 828759099802173604) (lf 7822176171160722800656) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1044953874766045380) (lf 8855274911780210950174) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 17114587351) (lf 84671052595220) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 1126015363751493652) (lf 3293453) (lf 3293453)))) (node (node (node (lf 17043571204107) (lf 3260741) (lf 129753513033766) (lf 17043571204107)) (node (lf 134702591025331) (lf 7527046284777389129752) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465169) (lf 9297978762848117375020) (lf 5436465169) (lf 5436465169)) (node (lf 62129856700463) (lf 17248632906) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 31337759301653) (lf 3539313) (lf 1044942877635412018) (lf 31337759301653)) (node (lf 34638576115739) (lf 6641602571436743295004) (lf 34638576115739) (lf 34638576115739)) (node (lf 65427317907479) (lf 7822347328837284118582) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144050661371592886) (lf 1125976880844013580) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8191075032088930599054) (lf 1144014369366392867) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 499761) (lf 8855419025868775440412) (lf 499761) (lf 499761)) (node (lf 138003676356763) (lf 88520082333708) (lf 138003676356763) (lf 138003676356763)) (node (lf 69826975227967) (lf 747680004065902612) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 846773498580074636) (lf 7600842263873569800208) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12175328519692063694858) (lf 9371873817837565493278) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1827037) (lf 10805755926) (lf 1827037) (lf 1827037)) (node (lf 3326231) (lf 7748380190965030502422) (lf 3326231) (lf 3326231)))) (node (node (node (lf 95668115996815) (lf 3457357) (lf 9002956955159259398182) (lf 95668115996815)) (node (lf 65424633258023) (lf 8043618169236979400728) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948497) (lf 8855419034664868462636) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161132323242064) (lf 16375881844) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 32437673615371) (lf 3539321) (lf 9076743947946906239044) (lf 32437673615371)) (node (lf 1126004373065261210) (lf 8043564128240474112028) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401685) (lf 8043708259921224646714) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 97865930522636) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 6420151563962208682000) (lf 1351717) (lf 1351717)) (node (lf 1450145) (lf 6420241643651337650206) (lf 1450145) (lf 1450145)) (node (lf 6241820749) (lf 1157516373094875148) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 801731996492808212) (lf 2105473) (lf 2105473))) (node (node (lf 105015105872015) (lf 9298059812248247402512) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 7379481348182792060968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958121) (lf 882794047985975322) (lf 1958121) (lf 1958121)) (node (lf 3473695) (lf 9002893895968383074326) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 17314365450) (lf 3227941) (lf 9002956946363166375958) (lf 17314365450)) (node (lf 1071961176731410574) (lf 7896134284241535614992) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130305886871749) (lf 7896026211044618059816) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023591) (lf 141302814687258) (lf 2023591) (lf 2023591))) (node (node (lf 1187857) (lf 3227987) (lf 15570714674) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 8043681219631762702360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 185823237144659) (lf 7600878309163263246382) (lf 185823237144659) (lf 185823237144659)) (node (lf 132507192107217) (lf 16778535034) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10404368998033204142090) (lf 3277179) (lf 9076861041537218084932) (lf 10404368998033204142090)) (node (lf 4094124077) (lf 8043591149838238384156) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 8855419042361449857082) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 129751768203276) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1315079681447600162) (lf 7822104113566684741648) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 46734412161093) (lf 8043555122140730982430) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 882794047046451212) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 1071947978161569812) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1812062219) (lf 3195187) (lf 129752707727386) (lf 1812062219)) (node (lf 16174686383) (lf 7526974227183351070744) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 9371873823335123632168) (lf 1695823) (lf 1695823)) (node (lf 8255299691) (lf 1157560355171254308) (lf 8255299691) (lf 8255299691))) (node (node (lf 29139004497941) (lf 3473755) (lf 129755928952906) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 9298239960631389061144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51132995510293) (lf 8043708253324154880046) (lf 51132995510293) (lf 51132995510293)) (node (lf 1675407238955171892) (lf 1071967772794011722) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 85837127663781805736280084) (lf 684626310546522128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 9150422815860589019164) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 9371873843126332932172) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 8781325797102559870990) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26940786663461) (lf 6198817656675055681552) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416069) (lf 7896026205547059920926) (lf 5436416069) (lf 5436416069)) (node (lf 6376054863) (lf 10805690382) (lf 6376054863) (lf 6376054863)) (node (lf 3416479) (lf 945863679390810132) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9887797121271134814221) (lf 3350935) (lf 130852890460196) (lf 9887797121271134814221)) (node (lf 12483723443) (lf 9297870665461944008728) (lf 12483723443) (lf 12483723443)) (node (lf 131406606491791) (lf 7379508371979579588652) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057627309) (lf 1157562554328760358) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985504407) (lf 3244397) (lf 130857722298476) (lf 100615985504407)) (node (lf 12416639129) (lf 9150296715071022415900) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109380) (lf 9372062977818008420398) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1684415537855774774) (lf 1108019659557224564) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 86441664369572614550798350) (lf 1116978477548199964) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325103) (lf 8043708243428550230044) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 9371909876321398472788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104127525053) (lf 134149948997646) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 59926403915789) (lf 6641602564839673528336) (lf 59926403915789) (lf 59926403915789)) (node (lf 58829979623499) (lf 7822320294045380313118) (lf 58829979623499) (lf 58829979623499)) (node (lf 778333) (lf 1056788) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 1071986461069115412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 43432789794827) (lf 3227975) (lf 7231925408891845099558) (lf 43432789794827)) (node (lf 134702859460773) (lf 7895990173451506008088) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436416017) (lf 7527172396562072010796) (lf 5436416017) (lf 5436416017)) (node (lf 17114734831) (lf 1900577) (lf 17114734831) (lf 17114734831))) (node (node (lf 101165808427158) (lf 3211639) (lf 9002920932959310135346) (lf 101165808427158)) (node (lf 11585104751533025091610) (lf 7822194192156302082076) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804250415255) (lf 7896161326730020814902) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872528070710125068344) (lf 6125012663782550487052) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 270367) (lf 1080977167783411747) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 9372026939125384740892) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675210) (lf 725157614727577612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889967) (lf 1098960780235292692) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8707709976289488437388) (lf 7896026197850478526480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14631420107) (lf 8855401012569777553438) (lf 14631420107) (lf 14631420107)) (node (lf 1810649) (lf 141302814654486) (lf 1810649) (lf 1810649)) (node (lf 3244315) (lf 115458787917846) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 13154680972) (lf 3162407) (lf 9224443976037650251798) (lf 13154680972)) (node (lf 3288719401) (lf 9298113855443775946768) (lf 3288719401) (lf 3288719401)) (node (lf 130305886871693) (lf 7822257249148155150376) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145129) (lf 747687708901818404) (lf 16175145129) (lf 16175145129))) (node (node (lf 5435957263) (lf 3375445) (lf 135251876560946) (lf 5435957263)) (node (lf 101717107859607) (lf 9371864807339775852568) (lf 101717107859607) (lf 101717107859607)) (node (lf 119861130461395) (lf 9150404811357684154414) (lf 119861130461395) (lf 119861130461395)) (node (lf 132507057856689) (lf 141302814883890) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073885339) (lf 3416479) (lf 9076870052035007725642) (lf 120409073885339)) (node (lf 4094074909) (lf 7896026204447548293148) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 9372026955618059157562) (lf 8120901657) (lf 8120901657)) (node (lf 13946297033705294348346) (lf 137448349712396) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 12148121765) (lf 5829873768000938803216) (lf 12148121765) (lf 12148121765)) (node (lf 178126521466949) (lf 7600842271570151194654) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853149) (lf 1157540562351046668) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 13153894420) (lf 3162371) (lf 3162371)))) (node (node (node (lf 24740152582155) (lf 3391797) (lf 137449289236506) (lf 24740152582155)) (node (lf 11879653521) (lf 8855139800492854706200) (lf 11879653521) (lf 11879653521)) (node (lf 52232104534031) (lf 9371900844932887904296) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727060930667) (lf 11141390374) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1243022086335823893) (lf 3440993) (lf 137452510462026) (lf 1243022086335823893)) (node (lf 3825655861) (lf 6346391615862070296604) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632852) (lf 9371873826633658515502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 141302815146066) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 121508719730843) (lf 756688302966595608) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564735) (lf 7600959364060951412764) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 7896161339924160348238) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727329366077) (lf 8781343811501069385742) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825541159) (lf 7526983229984559317008) (lf 3825541159) (lf 3825541159)) (node (lf 128107132035269) (lf 9371765731446508404766) (lf 128107132035269) (lf 128107132035269)) (node (lf 6375989279) (lf 882794047180668942) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 127556905418772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552868493) (lf 3473729) (lf 8781559996377811468324) (lf 112711552868493)) (node (lf 29140480991253) (lf 7379454317788934766616) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 7896017206044386557996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957301805228) (lf 13153894433) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 100066162573463) (lf 3342703) (lf 134156391448686) (lf 100066162573463)) (node (lf 16711622837) (lf 7379454319987958022172) (lf 16711622837) (lf 16711622837)) (node (lf 5973401683) (lf 9371864822732938641460) (lf 5973401683) (lf 5973401683)) (node (lf 16712130775) (lf 78074720927756) (lf 16712130775) (lf 16712130775))) (node (node (lf 122606218076311) (lf 1080958476085461027) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325175) (lf 8043735265026314502172) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139083) (lf 9298239994716249522262) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 7748542316153569624078) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 97318390243469) (lf 7895981161854204739600) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033081278475) (lf 7600977379558972555294) (lf 50033081278475) (lf 50033081278475)) (node (lf 761945) (lf 129753177489428) (lf 761945) (lf 761945)) (node (lf 3195157) (lf 7231817313704694988822) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9961593097067841052682) (lf 3162443) (lf 1044942876830105638) (lf 9961593097067841052682)) (node (lf 1098979476296319140) (lf 7600878297068635340824) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16174948559) (lf 9150485875051465343020) (lf 16174948559) (lf 16174948559)) (node (lf 140203907735727) (lf 15838576673) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269787) (lf 3342711) (lf 1126027462137823282) (lf 1269787)) (node (lf 105015911276699) (lf 6715398554930970476572) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568621101266) (lf 9371909859828724056118) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905641238745) (lf 91268860657676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319071) (lf 1135039055815114787) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 6862945487022662680606) (lf 1548473) (lf 1548473)) (node (lf 9224362949183415074970) (lf 725162012774154252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204578824383) (lf 10334978068) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 34637770711055) (lf 7527172381168909221904) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710733) (lf 9150566932148176764958) (lf 59928551710733) (lf 59928551710733)) (node (lf 1777873) (lf 1107974029086474262) (lf 1777873) (lf 1777873)) (node (lf 3391773) (lf 134150485868566) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 4899282969) (lf 3309863) (lf 1044926383350136858) (lf 4899282969)) (node (lf 3288702993) (lf 9372026932528314974224) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 7896107275837910876200) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803273) (lf 17248321572) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072140) (lf 3490133) (lf 15570862148) (lf 82209907429036952849072140)) (node (lf 100617327796375) (lf 9371873814539030609944) (lf 100617327796375) (lf 100617327796375)) (node (lf 14631485651) (lf 9297996778346138517550) (lf 14631485651) (lf 14631485651)) (node (lf 9445818464106941382832) (lf 141302815031364) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 981886983952629915) (lf 3539325) (lf 9076870056433054236754) (lf 981886983952629915)) (node (lf 8389107741) (lf 9371765730346996776988) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 7896161336625625464904) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 738668406630416398) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1324083581899038754) (lf 7379400270195359711248) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14295867589) (lf 9371729702649489375262) (lf 14295867589) (lf 14295867589)) (node (lf 16980353229) (lf 1125988426924900364) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 15838576660) (lf 3227907) (lf 3227907)))) (node (node (node (lf 24740957921293) (lf 3424567) (lf 6567788577942053109796) (lf 24740957921293)) (node (lf 1466419) (lf 6420178589958019465240) (lf 1466419) (lf 1466419)) (node (lf 61029271330831) (lf 9298239969427482083368) (lf 61029271330831) (lf 61029271330831)) (node (lf 59930564993069) (lf 1157532867514368038) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1237015) (lf 3539297) (lf 134154512400466) (lf 1237015)) (node (lf 3825639465) (lf 6862900449926877265948) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771155) (lf 9371900848231422787630) (lf 134704738771155) (lf 134704738771155)) (node (lf 138554908508340) (lf 141303217979502) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1302559) (lf 918817891967852568) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 8855337961075482624028) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 9371909873022863589454) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672121417788) (lf 7453232281387094294542) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 128104984289447) (lf 6420223621556246741008) (lf 128104984289447) (lf 128104984289447)) (node (lf 127557309112516) (lf 7822257243650597011486) (lf 127557309112516) (lf 127557309112516)) (node (lf 17114587355) (lf 127554154512398) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 1107996566926999572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 111061815083046) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 9371702677753190219800) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465229) (lf 9297969755648862617644) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574827) (lf 13556596769) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117659959279767) (lf 3457393) (lf 137455329034356) (lf 117659959279767)) (node (lf 33539064487963) (lf 8043537106642709839900) (lf 33539064487963) (lf 33539064487963)) (node (lf 7986667603) (lf 7896107283534492270646) (lf 7986667603) (lf 7986667603)) (node (lf 17114783927) (lf 9395404812) (lf 17114783927) (lf 17114783927))) (node (node (lf 122606218043535) (lf 1144009971319816227) (lf 122606218043535) (lf 122606218043535)) (node (lf 516157) (lf 8855401011470265925660) (lf 516157) (lf 516157)) (node (lf 138003676356819) (lf 9372063014101892137072) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243728991) (lf 1108013061212389390) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 130304812884133) (lf 9297933711458680799248) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175256455500821782538) (lf 8043708244528061857822) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1056857) (lf 137449758998548) (lf 1056857) (lf 1056857)) (node (lf 3211543) (lf 90170020102166) (lf 3211543) (lf 3211543)))) (node (node (node (lf 113810124972175) (lf 3293515) (lf 1044946175365038118) (lf 113810124972175)) (node (lf 31339772796967) (lf 9297978751853001097240) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432081) (lf 8043708252224643252268) (lf 14027432081) (lf 14027432081)) (node (lf 140203773255855) (lf 15972810785) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 32437539397643) (lf 3449251) (lf 8781560013969997512772) (lf 32437539397643)) (node (lf 855787295844221082) (lf 7600842270470639566876) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108007568621101206) (lf 9372080996614564446262) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445854497302812229816) (lf 8707610877302113878028) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 303139) (lf 5829855753602429288464) (lf 303139) (lf 303139)) (node (lf 1515697) (lf 8043537107742221467678) (lf 1515697) (lf 1515697)) (node (lf 6241869901) (lf 738678858970333196) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 11006148628) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 91277957943850287122137102) (lf 8043681215233716191248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 9372026940224896368670) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1712289) (lf 10805788698) (lf 1712289) (lf 1712289)) (node (lf 3522845) (lf 9002812831175090257942) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 145140367032344) (lf 3506477) (lf 107762474844186) (lf 145140367032344)) (node (lf 7583703057) (lf 6420169582758764707864) (lf 7583703057) (lf 7583703057)) (node (lf 8707800064226900869260) (lf 7822347321140702724136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1117024664621220008) (lf 141302814769188) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 792721505079378060) (lf 3490135) (lf 135253084520516) (lf 792721505079378060)) (node (lf 135801968320663) (lf 8855401009271242670104) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 8855337970971087274030) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 945866983227408458) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944730714125) (lf 3441023) (lf 9224444023316650246252) (lf 15944730714125)) (node (lf 16980091067) (lf 7822257242551085383708) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 9298122893429356281928) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663316666) (lf 6124994650483552600078) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12282306727) (lf 8043483056850111528976) (lf 12282306727) (lf 12282306727)) (node (lf 21878128712) (lf 6863008537417445982238) (lf 21878128712) (lf 21878128712)) (node (lf 6376087639) (lf 725164211931660302) (lf 6376087639) (lf 6376087639)) (node (lf 3293443) (lf 16778215444) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9887652997286160605194) (lf 3391803) (lf 111061680865316) (lf 9887652997286160605194)) (node (lf 1378133375436873762) (lf 7822131139562495524888) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 131405666967695) (lf 7527055302971760164908) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792233005) (lf 1071947981584711718) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447049751) (lf 3260771) (lf 15973810286) (lf 47832447049751)) (node (lf 8120639529) (lf 7822131141761518780444) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771141) (lf 9371909855430677545006) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827109511223) (lf 141304023285882) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696870927) (lf 1134990677302861848) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 8043699236229295472668) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 9372062995410194464846) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067180253) (lf 115458251046926) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8560118009301034123428) (lf 7895963147455695224848) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 9150422816960100646942) (lf 1663051) (lf 1663051)) (node (lf 14967038111) (lf 141297579147284) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 130857453862932) (lf 3211535) (lf 3211535)))) (node (node (node (lf 25840603766799) (lf 3293509) (lf 130853024677926) (lf 25840603766799)) (node (lf 103915996995749) (lf 7822194189957278826520) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448841) (lf 9371765739143089799212) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324303) (lf 14093533217) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5972893717) (lf 3178869) (lf 8781532982476628590642) (lf 5972893717)) (node (lf 67624193450035) (lf 6862963500321660567580) (lf 67624193450035) (lf 67624193450035)) (node (lf 7986667543) (lf 7896134305132256542774) (lf 7986667543) (lf 7986667543)) (node (lf 2039929) (lf 82472767504396) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 954873077803057187) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 466993) (lf 9150566931048665137180) (lf 466993) (lf 466993)) (node (lf 138003407855819) (lf 10805583892) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634747966) (lf 10066509844) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1062952877965025444) (lf 7822203192758487072784) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 120410416455883) (lf 7896161313535881281566) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827033) (lf 17248206870) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 9076545764274534137878) (lf 3408153) (lf 3408153)))) (node (node (node (lf 113260302041231) (lf 3490125) (lf 9076861025044543668262) (lf 113260302041231)) (node (lf 65424633258007) (lf 7527172385566955733016) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728595) (lf 9372026947921477763116) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 17248977012) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50029859659787) (lf 3187075) (lf 1071984267817238596) (lf 50029859659787)) (node (lf 1126003273486450842) (lf 8855220867485170778140) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 5973401673) (lf 9298086856935755857978) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979499) (lf 107761535320076) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 29140078370853) (lf 6715299469142098378768) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105521) (lf 6641602572536254922782) (lf 2105521) (lf 2105521)) (node (lf 8389369941) (lf 9395511308) (lf 8389369941) (lf 8389369941)) (node (lf 1056895) (lf 882796790993436692) (lf 1056895) (lf 1056895))) (node (node (lf 131403384938639) (lf 7600977371862391160848) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 7822203205952626606120) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023657) (lf 909815645750247450) (lf 2023657) (lf 2023657)) (node (lf 3490079) (lf 9076680872263355498518) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1351821) (lf 3260709) (lf 9076743922658138800150) (lf 1351821)) (node (lf 8781505959783715618958) (lf 9298086833846011674640) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 9297978760649094119464) (lf 112713566560397) (lf 112713566560397)) (node (lf 135255904026790) (lf 1071945232335880218) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 1140973581) (lf 3277139) (lf 129754318340146) (lf 1140973581)) (node (lf 101717107957927) (lf 8855337958876459368472) (lf 101717107957927) (lf 101717107957927)) (node (lf 185823505580115) (lf 7822239238048180518958) (lf 185823505580115) (lf 185823505580115)) (node (lf 132507192107185) (lf 16778272890) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10404369013426501156891) (lf 3342715) (lf 1126027463748436042) (lf 10404369013426501156891)) (node (lf 4094124061) (lf 6863008536317934354460) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 9150566947541339553850) (lf 5973385241) (lf 5973385241)) (node (lf 69827243630651) (lf 130851279847436) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 99517413531813) (lf 7895891089861657165840) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270853) (lf 9297933719155262193694) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853205) (lf 1157532865769537548) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 1098969576328445972) (lf 2105597) (lf 2105597)))) (node (node (node (lf 5033287691) (lf 3277107) (lf 130852219371546) (lf 5033287691)) (node (lf 11879686313) (lf 7600761203478323494936) (lf 11879686313) (lf 11879686313)) (node (lf 5436465167) (lf 7896161319033439420456) (lf 5436465167) (lf 5436465167)) (node (lf 7449960523) (lf 1125990077601628196) (lf 7449960523) (lf 7449960523))) (node (node (lf 46731190542357) (lf 3318163) (lf 130855440597066) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 9372026936926361485336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 8855364992568851546158) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 1157555959674814538) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 756683904920084496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 9297996768450533867548) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278171) (lf 9372026965513663807564) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732019293) (lf 84671925010446) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 31338833174565) (lf 6346391609265000529936) (lf 31338833174565) (lf 31338833174565)) (node (lf 5973286981) (lf 8043600158137004769310) (lf 5973286981) (lf 5973286981)) (node (lf 8523604055) (lf 9530515470) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 1071964470836232212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10537279629) (lf 3375425) (lf 134151425392676) (lf 10537279629)) (node (lf 12483739827) (lf 9371657641756916432920) (lf 12483739827) (lf 12483739827)) (node (lf 1071978771065200842) (lf 7527082324569524437036) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 139104127393965) (lf 11945787425) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118208171548823) (lf 3211631) (lf 134156257230956) (lf 118208171548823)) (node (lf 16711622839) (lf 9297870667660967264284) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364932) (lf 9372080992216517935150) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114800375) (lf 1157562559563251828) (lf 17114800375) (lf 17114800375))) (node (node (lf 86441664369572614550765582) (lf 1144000075715076124) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 8855364982673246896156) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 9298239993616737894484) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 135249460641806) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 59927477723149) (lf 6862963493724590800912) (lf 59927477723149) (lf 59927477723149)) (node (lf 50032947060747) (lf 7896107270340352737310) (lf 50032947060747) (lf 50032947060747)) (node (lf 778329) (lf 2105364) (lf 778329) (lf 778329)) (node (lf 3490065) (lf 1099009158747635732) (lf 3490065) (lf 3490065)))) (node (node (node (lf 43433863536651) (lf 3260743) (lf 7748434242956652068902) (lf 43433863536651)) (node (lf 846777897163571364) (lf 8855220865286147522584) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7583965201) (lf 7896107278036934131756) (lf 7583965201) (lf 7583965201)) (node (lf 16175194319) (lf 1900705) (lf 16175194319) (lf 16175194319))) (node (node (lf 972878685320454294) (lf 3252619) (lf 9224317890641246437426) (lf 972878685320454294)) (node (lf 103916399648923) (lf 7895981168451274506268) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976631447) (lf 8855392018564662329398) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775554793) (lf 84671790792716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270365) (lf 1144027563506122787) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 9372080982320913285148) (lf 1564849) (lf 1564849)) (node (lf 8191345281055680184474) (lf 88520081440780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578889951) (lf 1107967979624251412) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1433647) (lf 9297978747454954586128) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9298122870339612098590) (lf 1679437) (lf 1679437)) (node (lf 1810641) (lf 1062938032812687382) (lf 1810641) (lf 1810641)) (node (lf 3277083) (lf 15570485270) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 2751668241) (lf 3211559) (lf 90170288537626) (lf 2751668241)) (node (lf 3288719377) (lf 9371900831738748370960) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323589) (lf 8043618178033072422952) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016073) (lf 1157516374705487908) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288473613) (lf 3391829) (lf 137450899849266) (lf 3288473613)) (node (lf 105015642841255) (lf 7896134288639582126104) (lf 105015642841255) (lf 105015642841255)) (node (lf 119861130461395) (lf 9371765740242601426990) (lf 119861130461395) (lf 119861130461395)) (node (lf 132507057660081) (lf 1157559256599134258) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073901723) (lf 3441021) (lf 9224444004624952574026) (lf 120409073901723)) (node (lf 8389107765) (lf 8043600157037493141532) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 7822347338732888768584) (lf 14564384981) (lf 14564384981)) (node (lf 13946306040904549089338) (lf 1126027459587686412) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 98967590600869) (lf 6198808649475800924176) (lf 98967590600869) (lf 98967590600869)) (node (lf 117111747322053) (lf 7822203200455068467230) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 1062938032141598732) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 13556596756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42332338626571) (lf 3424565) (lf 9076743924857162055706) (lf 42332338626571)) (node (lf 16174686377) (lf 9297861658262689251352) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556239) (lf 8855401018067335692328) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722712141) (lf 11141128230) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1243039678521868309) (lf 3473761) (lf 15570976850) (lf 1243039678521868309)) (node (lf 3825655849) (lf 6420178592157042720796) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726246480931749908) (lf 7896161322331974303790) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 138555110105300) (lf 1157555960211685458) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 990895282853224602) (lf 783709901133471768) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341815) (lf 7822320292945868685340) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195859) (lf 8855392031758801862734) (lf 67626341195859) (lf 67626341195859)) (node (lf 114852675792889672658419804) (lf 9076491716680959082510) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 97318121824421) (lf 7822131135164449013776) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 7379535385880762466334) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523603999) (lf 1157532865903755278) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 1062960569982205972) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11611119757) (lf 3506497) (lf 9002920925262728740900) (lf 11611119757)) (node (lf 64324987412517) (lf 7895963151853741735960) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065200782) (lf 8043591158634331406380) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 138554371571884) (lf 13154656324) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 117658348617879) (lf 3375473) (lf 135255903092846) (lf 117658348617879)) (node (lf 16711622825) (lf 7600815248872875294748) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254355) (lf 9372026952319524274228) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130743) (lf 1044913188270882828) (lf 16712130743) (lf 16712130743))) (node (node (lf 105014032031887) (lf 1135001672419213347) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 8855392004271011168284) (lf 12819226783) (lf 12819226783)) (node (lf 121510733373595) (lf 9372026971011221946454) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872510601273245884) (lf 9076707889463073259534) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 130304007577765) (lf 8043555114444149587984) (lf 130304007577765) (lf 130304007577765)) (node (lf 58829174300683) (lf 8043699237328807100446) (lf 58829174300683) (lf 58829174300683)) (node (lf 761937) (lf 141303082745876) (lf 761937) (lf 761937)) (node (lf 3277077) (lf 7748326147769501958166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9961593105863934074890) (lf 3195211) (lf 8707745999584586399782) (lf 9961593105863934074890)) (node (lf 1098981675319574692) (lf 7822239225953552613400) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027448465) (lf 9371846803936382615596) (lf 14027448465) (lf 14027448465)) (node (lf 132507191861423) (lf 15839010924) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 17044376608779) (lf 3375481) (lf 8781713126461723738162) (lf 17044376608779)) (node (lf 138001528610995) (lf 6862972507520915324956) (lf 138001528610995) (lf 138001528610995)) (node (lf 999917878962176150) (lf 9298239977124063477814) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136905641238713) (lf 7231871351402665394188) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319069) (lf 1144046255204073507) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 7379454321087469649950) (lf 1548465) (lf 1548465)) (node (lf 9224371956382669815962) (lf 1157507577001721868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578693311) (lf 882790193923571732) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 61027123585063) (lf 7600959357463881646096) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535388872717) (lf 9298140884738121613342) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105561) (lf 738678859909857306) (lf 2105561) (lf 2105561)) (node (lf 3440925) (lf 135249997512726) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 145138219417616) (lf 3326247) (lf 8707610884998695272474) (lf 145138219417616)) (node (lf 7583703085) (lf 9372080975723843518480) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629901) (lf 8855337967672552390696) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803241) (lf 882795697723179044) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015053) (lf 3539285) (lf 129755526299716) (lf 97316511015053)) (node (lf 135801968418983) (lf 7896161310237346398232) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 9371783754641110941742) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 1157554859760517188) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 119859250954395) (lf 3359103) (lf 9076897078030818508882) (lf 119859250954395)) (node (lf 12685107381) (lf 7379535384781250838556) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 8855392028460266979400) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 9529622542) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1324087979945549858) (lf 7600761199080276983824) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 116561924391109) (lf 6862999530218191224862) (lf 116561924391109) (lf 116561924391109)) (node (lf 14832738461) (lf 1157562552583929868) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 15972810772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42333143965709) (lf 3473719) (lf 8781397866791225835556) (lf 42333143965709)) (node (lf 32439284441139) (lf 6862900447727854010392) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 9372026945722454507560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 909818394999078950) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30238650343447) (lf 3162467) (lf 135254024044626) (lf 30238650343447)) (node (lf 3825639449) (lf 7379409283991684235292) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 8855401021365870575662) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982617780) (lf 141303620632692) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 17044242358287) (lf 963853888912646168) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 9298059818845317169180) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 9298140911126400680014) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792886373586534460) (lf 97866064740366) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 128104984289445) (lf 7379454313390888255504) (lf 128104984289445) (lf 128104984289445)) (node (lf 127557845983428) (lf 7896044219945569435678) (lf 127557845983428) (lf 127557845983428)) (node (lf 14967070879) (lf 1107974028549603342) (lf 14967070879) (lf 14967070879)) (node (lf 3178765) (lf 1071972167417741332) (lf 3178765) (lf 3178765)))) (node (node (node (lf 918828892453732493) (lf 3195205) (lf 115459861659686) (lf 918828892453732493)) (node (lf 93091568025198314593222676) (lf 6641602569237720039448) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465225) (lf 9371756731943835041836) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 13557309514) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253401) (lf 3482023) (lf 137455463252086) (lf 1253401)) (node (lf 67624059232307) (lf 9297915703657241051164) (lf 67624059232307) (lf 67624059232307)) (node (lf 5839151127) (lf 9371846809433940754486) (lf 5839151127) (lf 5839151127)) (node (lf 140204310192311) (lf 909804095509004300) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122608365592719) (lf 963870381587218467) (lf 122608365592719) (lf 122608365592719)) (node (lf 516153) (lf 9298122869240100470812) (lf 516153) (lf 516153)) (node (lf 138003676356811) (lf 9372081028500401651824) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243663455) (lf 9076870019049658892302) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 130303739076749) (lf 7379481334988652527632) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328513094859710474) (lf 8855364983772758523934) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 663585) (lf 738678859641421846) (lf 663585) (lf 663585)) (node (lf 3277079) (lf 91269531746326) (lf 3277079) (lf 3277079)))) (node (node (node (lf 113811198713999) (lf 3342667) (lf 9002920926362240368678) (lf 113811198713999)) (node (lf 34638307680295) (lf 9371765728147973521432) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948553) (lf 7896161321232462676012) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788145326) (lf 15973228654) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 50029725442059) (lf 3473785) (lf 1044950575424880708) (lf 50029725442059)) (node (lf 1126004373065261234) (lf 7822203199355556839452) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1108007568553951382) (lf 8043681238323460374586) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302006923448) (lf 8781397853597086302220) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 319523) (lf 6198790635077291409424) (lf 319523) (lf 319523)) (node (lf 1515681) (lf 8855193846986918133790) (lf 1515681) (lf 1515681)) (node (lf 8389369947) (lf 1157515273583230988) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099197104318) (lf 909817289648668692) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 97318524477583) (lf 8855337954478412857360) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 9372080983420424912926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9445732885817342951584) (lf 17248239642) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 7748515298953851863062) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1006739467) (lf 3359023) (lf 111061009776666) (lf 1006739467)) (node (lf 11879702701) (lf 6715317487938654404632) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 7896134297435675148328) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 1157555957124677668) (lf 7449976939) (lf 7449976939))) (node (node (lf 7674638256168252850316) (lf 3539287) (lf 137452107808836) (lf 7674638256168252850316)) (node (lf 7010591510958326464662) (lf 9298122867041077215256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 9298059828740921819182) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 127556906131530) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069845) (lf 3473791) (lf 9224480052113669275756) (lf 51129237069845)) (node (lf 12685058221) (lf 7896044218846057807900) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 9298239987019668127816) (lf 14564270233) (lf 14564270233)) (node (lf 138555311210682) (lf 82472901722126) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 12282355879) (lf 8855139796094808195088) (lf 12282355879) (lf 12282355879)) (node (lf 21878194248) (lf 7379517371482252951582) (lf 21878194248) (lf 21878194248)) (node (lf 6376087631) (lf 738678859104550926) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 127555294609428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9887797112474236461066) (lf 3473723) (lf 115459727441956) (lf 9887797112474236461066)) (node (lf 102816619602099) (lf 7895918115857467949080) (lf 102816619602099) (lf 102816619602099)) (node (lf 131406606491851) (lf 7600842279266732589100) (lf 131406606491851) (lf 131406606491851)) (node (lf 13429788191944845393964) (lf 1157555957258895398) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1252030385236410391) (lf 3309923) (lf 16376463476) (lf 1252030385236410391)) (node (lf 8120639513) (lf 7895918118056491204636) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 8855419035764380090414) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440148023) (lf 1157559260491448428) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882915343) (lf 1143997876691820568) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 9371864809538799108124) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 9372081009808703979598) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067180221) (lf 15570419726) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1044936280432255142) (lf 8855193839290336739344) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 50033081294923) (lf 9297996769550045495326) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114587343) (lf 91270269943828) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 134155988795412) (lf 3244303) (lf 3244303)))) (node (node (node (lf 43432789811215) (lf 3342661) (lf 134151559610406) (lf 43432789811215)) (node (lf 134702859460787) (lf 7895981166252251250712) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965261) (lf 7379535393577343860780) (lf 7583965261) (lf 7583965261)) (node (lf 69826438094895) (lf 14094180434) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 48932092846101) (lf 3277173) (lf 9076680887656518287410) (lf 48932092846101)) (node (lf 67624193450011) (lf 7379472334386467536924) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215151126) (lf 8855364996966898057270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259515480) (lf 7231799293808627335180) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 8191210140627843104910) (lf 1080976068271767587) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1056825) (lf 9298140883638609985564) (lf 1056825) (lf 1056825)) (node (lf 120410684874907) (lf 1319041) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186634616894) (lf 882787994900283412) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1062946280693858444) (lf 7379508356586416799760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119860593524939) (lf 8043735266125826129950) (lf 119860593524939) (lf 119860593524939)) (node (lf 1827025) (lf 882794047717539862) (lf 1827025) (lf 1827025)) (node (lf 3424537) (lf 97866601611286) (lf 3424537) (lf 3424537)))) (node (node (node (lf 113261375783055) (lf 3359055) (lf 107764085456946) (lf 113261375783055)) (node (lf 65424633159703) (lf 7600959361861928157208) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033618231379) (lf 9372080991117006307372) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323012656) (lf 16510099574) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 50031738740763) (lf 3195259) (lf 1108013064836268100) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 9297942725255005323292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901719) (lf 9371873833230728282170) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979483) (lf 111060070252556) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10773132750418941878306) (lf 7379382255796850196496) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105505) (lf 6862963501421172195358) (lf 2105505) (lf 2105505)) (node (lf 6241820701) (lf 10805673996) (lf 6241820701) (lf 6241820701)) (node (lf 1056893) (lf 945847186716147732) (lf 1056893) (lf 1056893))) (node (node (lf 131404458745999) (lf 7896125277042280857616) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323595) (lf 9297942731852075089960) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908903) (lf 909811795781828634) (lf 1908903) (lf 1908903)) (node (lf 3522847) (lf 8781559988681230073878) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1613965) (lf 3309861) (lf 1071984264730230806) (lf 1613965)) (node (lf 1450033) (lf 7896161305839299887120) (lf 1450033) (lf 1450033)) (node (lf 130306960629963) (lf 9371765736944066543656) (lf 130306960629963) (lf 130306960629963)) (node (lf 16712081641) (lf 1107974029354909722) (lf 16712081641) (lf 16712081641))) (node (node (lf 26939175854093) (lf 3293523) (lf 130853829984306) (lf 26939175854093)) (node (lf 101717107957911) (lf 9298059816646293913624) (lf 101717107957911) (lf 101717107957911)) (node (lf 185823505596499) (lf 7896026214343152943150) (lf 185823505596499) (lf 185823505596499)) (node (lf 132507191877809) (lf 17249026170) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404369013426366930954) (lf 3375485) (lf 8781713139655863271498) (lf 10404369013426366930954)) (node (lf 8389107771) (lf 7379517370382741323804) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 9298140900131284402234) (lf 8120901705) (lf 8120901705)) (node (lf 69827243499579) (lf 134149814779916) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 11611218085) (lf 8855121781696298680336) (lf 11611218085) (lf 11611218085)) (node (lf 178125984563269) (lf 6862972508620426952734) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832853197) (lf 909804095509110796) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 1107976775717404692) (lf 2105593) (lf 2105593)))) (node (node (node (lf 5033385995) (lf 3309875) (lf 134150754304026) (lf 5033385995)) (node (lf 11879686289) (lf 7895909108658213191704) (lf 11879686289) (lf 11879686289)) (node (lf 7449731147) (lf 8855392010868080934952) (lf 7449731147) (lf 7449731147)) (node (lf 8255266891) (lf 1157562554194542628) (lf 8255266891) (lf 8255266891))) (node (node (lf 46732801155093) (lf 3375457) (lf 134153975529546) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 9372080980121890029592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 9150512897748741242926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028021) (lf 1098989370558283850) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736230924) (lf 900799095143424016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 9371783744745506291740) (lf 16980091037) (lf 16980091037)) (node (lf 51133398212635) (lf 9372062994310682837068) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732019261) (lf 7453178238191565750286) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2751782949) (lf 6862900443329807499280) (lf 2751782949) (lf 2751782949)) (node (lf 598085) (lf 8855256897381701435422) (lf 598085) (lf 598085)) (node (lf 6376054815) (lf 17248141326) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 1107993268392067092) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11611021453) (lf 3408193) (lf 135250937036836) (lf 11611021453)) (node (lf 1482805) (lf 6420223625954293252120) (lf 1482805) (lf 1482805)) (node (lf 999913480378728590) (lf 7600869300864496861228) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138554573168844) (lf 11946696754) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 118209782161559) (lf 3244399) (lf 135255768875116) (lf 118209782161559)) (node (lf 12416622761) (lf 9371657643955939688476) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716100) (lf 9371765743541136310324) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672215) (lf 1126035157578367094) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421577519247) (lf 774711497837576227) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 9298086840443081441308) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 9372026969911710318676) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131196) (lf 137448483930126) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11068532865974057410572) (lf 7379472327789397770256) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 58829040082955) (lf 8043681222930297585694) (lf 58829040082955) (lf 58829040082955)) (node (lf 778321) (lf 107762944606228) (lf 778321) (lf 778321)) (node (lf 3522833) (lf 1108016358136594452) (lf 3522833) (lf 3522833)))) (node (node (node (lf 43433863667727) (lf 3293511) (lf 8707664934791293583398) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 7379508360984463310872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448525) (lf 8043681230626878980140) (lf 14027448525) (lf 14027448525)) (node (lf 16175194287) (lf 1900673) (lf 16175194287) (lf 16175194287))) (node (node (lf 972878685320454294) (lf 3277175) (lf 1062977067354521650) (lf 972878685320454294)) (node (lf 138001394393267) (lf 8043555121041219354652) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804116164759) (lf 9371900852629469298742) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554777) (lf 6567734521552385032204) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270361) (lf 1117010363385823267) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 6420223629252828135454) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029675162) (lf 76974471151628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578889919) (lf 738675003700232212) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 26941189316623) (lf 9371765723749927010320) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 9371909846634584522782) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105565) (lf 1071945232067444758) (lf 2105565) (lf 2105565)) (node (lf 3293467) (lf 129752439291926) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 4899151889) (lf 3227943) (lf 91269800181786) (lf 4899151889)) (node (lf 7583703087) (lf 9298122862643030704144) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323533) (lf 7600959370658021179432) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016041) (lf 11006148641) (lf 16712016041) (lf 16712016041))) (node (node (lf 5435957261) (lf 3424597) (lf 111063828348996) (lf 5435957261)) (node (lf 105015642841239) (lf 8855364980474223640600) (lf 105015642841239) (lf 105015642841239)) (node (lf 14363033811) (lf 7600896323561772761134) (lf 14363033811) (lf 14363033811)) (node (lf 9445818464107210014896) (lf 909834887673495620) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 102265185861787) (lf 3473789) (lf 9224480033421971603530) (lf 102265185861787)) (node (lf 4094009373) (lf 8855256896282189807644) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 8855365006862502707272) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140443) (lf 9076870017950147264524) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1368103) (lf 6420169578360718196752) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 7895990176750040891422) (lf 13758963909) (lf 13758963909)) (node (lf 16980353237) (lf 1157554856002420748) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 14093533204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 24740957888523) (lf 3359031) (lf 1126027460527210522) (lf 24740957888523)) (node (lf 16174686353) (lf 9371648634557661675544) (lf 16174686353) (lf 16174686353)) (node (lf 6375989263) (lf 9298122875837170237480) (lf 6375989263) (lf 6375989263)) (node (lf 68726792478797) (lf 17248337958) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1243039680132481045) (lf 3490145) (lf 129756465823826) (lf 1243039680132481045)) (node (lf 3825655833) (lf 6641539521041959993372) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400518164) (lf 8855392014166615818286) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138555110105268) (lf 1108000967859552338) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 8117414157133615939724) (lf 810731499300347928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 7896107269240841109532) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905947) (lf 8855401038958056620110) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672658419772) (lf 90169483231246) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101716168335525) (lf 7895918111459421437968) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874766045380) (lf 7527109338470707314718) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 14967070935) (lf 909815644944941070) (lf 14967070935) (lf 14967070935)) (node (lf 3211529) (lf 1071967769371164692) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13758603405) (lf 3522881) (lf 97867675353126) (lf 13758603405)) (node (lf 64324987412501) (lf 8855193843688383250456) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978770998050958) (lf 8855247897879028072492) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135039063399170220) (lf 13154394180) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 963870386419859607) (lf 3408241) (lf 137454926381166) (lf 963870386419859607)) (node (lf 16711622809) (lf 7822176177757792567324) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587159) (lf 9372080995515052818484) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775308983) (lf 9076437672385918910476) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122606218076303) (lf 927837185984806947) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 9371900838335818137628) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139035) (lf 9372081014206750490710) (lf 138003542139035) (lf 138003542139035)) (node (lf 2089087) (lf 9076743918260092289038) (lf 2089087) (lf 2089087))) (node (node (lf 130304007577741) (lf 8855211853688846254096) (lf 130304007577741) (lf 130304007577741)) (node (lf 58829979607051) (lf 7822347315643144585246) (lf 58829979607051) (lf 58829979607051)) (node (lf 1056861) (lf 141303619682324) (lf 1056861) (lf 1056861)) (node (lf 3293461) (lf 1044919786011836438) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9961593105864873598986) (lf 3244363) (lf 9002893904764476096550) (lf 9961593105864873598986)) (node (lf 1098981675520925860) (lf 7896026202248525037592) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432137) (lf 7600977387255553949740) (lf 14027432137) (lf 14027432137)) (node (lf 17114718415) (lf 15838748780) (lf 17114718415) (lf 17114718415))) (node (node (lf 32437673631771) (lf 3408249) (lf 9076861031641613434930) (lf 32437673631771)) (node (lf 138001528610971) (lf 7379481341585722294300) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076798002144061571222) (lf 9372026953419035902006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 7748380185467472363532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319065) (lf 1144050653250650147) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 7822176178857304195102) (lf 1548449) (lf 1548449)) (node (lf 1810525) (lf 725164211797442572) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 1107970178647539732) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 61026049777679) (lf 7822320286348798918672) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458639373) (lf 9371927861033094037534) (lf 51132458639373) (lf 51132458639373)) (node (lf 1777825) (lf 747686059164614682) (lf 1777825) (lf 1777825)) (node (lf 3473693) (lf 137449020801046) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 145140366901264) (lf 3391789) (lf 9076545766473557393434) (lf 145140366901264)) (node (lf 3288670225) (lf 5829873772398985314328) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132676) (lf 9298059825442386935848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 909817295487451172) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059469) (lf 3359063) (lf 130855037943876) (lf 114908697059469)) (node (lf 135801968418967) (lf 8043735262827291246616) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972369429) (lf 7600959373956556062766) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 1071964474259128388) (lf 2007157) (lf 2007157))) (node (node (lf 119859250970779) (lf 3383707) (lf 9224471030620763357266) (lf 119859250970779)) (node (lf 12685107373) (lf 7527109337371195686940) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 9298113886230101524552) (lf 16711885013) (lf 16711885013)) (node (lf 139654890217690) (lf 1071934784021889038) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1324087980348203042) (lf 7822122127965194256400) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5839118409) (lf 7379508364282998194206) (lf 5839118409) (lf 5839118409)) (node (lf 16980353181) (lf 88520215658510) (lf 16980353181) (lf 16980353181)) (node (lf 3260675) (lf 16375513108) (lf 3260675) (lf 3260675)))) (node (node (node (lf 42334217707533) (lf 3522871) (lf 97867541135396) (lf 42334217707533)) (node (lf 1378131176279400482) (lf 7379409281792660979736) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 131405666967755) (lf 9372080988917983051816) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930605) (lf 127554490212390) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830836387863) (lf 3195235) (lf 137453047332946) (lf 47830836387863)) (node (lf 8120639541) (lf 7526983236581629083676) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 9150548926545760272430) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023543) (lf 141303754850422) (lf 2023543) (lf 2023543))) (node (node (lf 34636696870935) (lf 1080947480969109528) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 9371846795140289593372) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 9371927887421373104206) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 107761669537806) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128105521160357) (lf 7600815242275805528080) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557846040777) (lf 8043618172535514284062) (lf 127557846040777) (lf 127557846040777)) (node (lf 14967038159) (lf 88521021014036) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 1108000964973576212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171471) (lf 3227973) (lf 15570616358) (lf 1171471)) (node (lf 101716973740197) (lf 7379472332187444281368) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965263) (lf 7896026213243641315372) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574767) (lf 13557047370) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1677910037) (lf 3506545) (lf 7748515314347014651954) (lf 1677910037)) (node (lf 67624059232283) (lf 9371702679952213475356) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003799) (lf 9371864823832450269238) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577650871) (lf 945832893064839180) (lf 16577650871) (lf 16577650871))) (node (node (lf 7010483411371519295630) (lf 1116992771199516707) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516145) (lf 9371909845535072895004) (lf 516145) (lf 516145)) (node (lf 122610245001371) (lf 9372081032898448162936) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826975227999) (lf 738672804676943892) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 130304812884109) (lf 7527055287578597376016) (lf 130304812884109) (lf 130304812884109)) (node (lf 12175328519691929477130) (lf 9150512888952648220702) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 106390194915959185433296928) (lf 747686058896179222) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293463) (lf 7453232285785140805654) (lf 3293463) (lf 3293463)))) (node (node (node (lf 113811198828687) (lf 3391821) (lf 8781596026274342125606) (lf 113811198828687)) (node (lf 30239992635415) (lf 7379535382582227583000) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 9298122878036193493036) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 17248927854) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 3506553) (lf 9002956971651933814852) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 7895990175650529263644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 8043699252721969889338) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 9076545758776975998988) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 417827) (lf 6346364587667236257808) (lf 417827) (lf 417827)) (node (lf 2105529) (lf 9297915704756752678942) (lf 2105529) (lf 2105529)) (node (lf 6241869853) (lf 747686058225090572) (lf 6241869853) (lf 6241869853)) (node (lf 9445881518900173848766) (lf 11140382740) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 131403519221903) (lf 9150485859658302554128) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 6641602578033813061672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 23757406242) (lf 801729254693158938) (lf 23757406242) (lf 23757406242)) (node (lf 3408159) (lf 1044942875756363798) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1812045835) (lf 3457327) (lf 115459056353306) (lf 1812045835)) (node (lf 11879702697) (lf 6862891440528599253016) (lf 11879702697) (lf 11879702697)) (node (lf 8707854107422429315212) (lf 8855364989270316662824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8255283307) (lf 1157559255659610148) (lf 8255283307) (lf 8255283307))) (node (node (lf 936845490254913678) (lf 3359067) (lf 115462277578826) (lf 936845490254913678)) (node (lf 9076653869361651925158) (lf 9371909843336049639448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158293) (lf 7822347324439237607470) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407239156768820) (lf 141302815080522) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 51129237069837) (lf 3506559) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 8043618171436002656284) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 9372026963314640552008) (lf 16711884953) (lf 16711884953)) (node (lf 139654822838458) (lf 6567716508253387145230) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 100067236446375) (lf 9297861653864642740240) (lf 100067236446375) (lf 100067236446375)) (node (lf 21878194254) (lf 7600878300367170224158) (lf 21878194254) (lf 21878194254)) (node (lf 8523604059) (lf 747686058359308302) (lf 8523604059) (lf 8523604059)) (node (lf 3326211) (lf 1107983372787269652) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9887797121270329483274) (lf 3506491) (lf 15570599972) (lf 9887797121270329483274)) (node (lf 102266796671155) (lf 8043492068447412797464) (lf 102266796671155) (lf 102266796671155)) (node (lf 122609439694991) (lf 6715425585324827770924) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104396091597) (lf 1157559255793827878) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1252047979033067543) (lf 3342691) (lf 16510681206) (lf 1252047979033067543)) (node (lf 12416639157) (lf 8043492070646436053020) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 9298239972726016966702) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69826975031351) (lf 1126029660020228204) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431771) (lf 756690501989851164) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 7822347314543632957468) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961290) (lf 9150548947436481200212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067049149) (lf 129751902421006) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1044936280432255140) (lf 9297915697060171284496) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 58829174317131) (lf 9371783745845017919518) (lf 58829174317131) (lf 58829174317131)) (node (lf 14966972575) (lf 270356) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 135255500439572) (lf 3375377) (lf 3375377)))) (node (node (node (lf 43433863553039) (lf 3162439) (lf 135251071254566) (lf 43433863553039)) (node (lf 134702322573477) (lf 7600842268271616311320) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 8043618180232095678508) (lf 5436448785) (lf 5436448785)) (node (lf 13503521126143666798638) (lf 14093918290) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 84628054252200188107210772) (lf 3309941) (lf 9224254840246463135794) (lf 84628054252200188107210772)) (node (lf 67623924949019) (lf 7527046286976412385308) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415315) (lf 9298086854736732602422) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 7748308127873434304524) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843072142) (lf 1135019264605519907) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 9371927859933582409756) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407855771) (lf 111061479989322) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186097745982) (lf 945838390622994452) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1062952877965025420) (lf 7822230214356251344912) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 13826097355) (lf 8855392005370522796062) (lf 13826097355) (lf 13826097355)) (node (lf 2105567) (lf 909815645481811990) (lf 2105567) (lf 2105567)) (node (lf 3490073) (lf 107762206408726) (lf 3490073) (lf 3490073)))) (node (node (node (lf 927837191354318991) (lf 3162451) (lf 111062620389426) (lf 927837191354318991)) (node (lf 93694038668630720082395158) (lf 7822320290746845429784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1522266157846528083) (lf 7379508373079091216430) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13577380161132188794928) (lf 17248993398) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 50031738707979) (lf 3219847) (lf 1126027463345782852) (lf 50031738707979)) (node (lf 1548349) (lf 6862999529118679597084) (lf 1548349) (lf 1548349)) (node (lf 5973401625) (lf 8043735281518988918842) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979451) (lf 115458116829196) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315075283132653602) (lf 7526956208386795044880) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 9445588753034933305504) (lf 7527046288075924013086) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369933) (lf 9396297740) (lf 8389369933) (lf 8389369933)) (node (lf 1056889) (lf 127554489204756) (lf 1056889) (lf 1056889))) (node (node (lf 855780697969049742) (lf 9371864802941729341456) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082829) (lf 7379508369780556333096) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023663) (lf 945844442769276954) (lf 2023663) (lf 2023663)) (node (lf 3178789) (lf 9224281846451064619030) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p36996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c3c38cf10bda0df41bb850b0f21202e0be87890f0a191c3c1878719e233cc2f685e70d2e1a6467384c7071a186c73448098f1a279c006879181d229d23c6c5f106fa0dec02580a082fb1e243c2864707ca19240e0878312b21e1c1bb83710342202435686af092a12e4123818504ca09141688e1b0bfa17ec2fc817d06f60ddc1b883691c1a388c70e91a70f2238920bec17d0ffe201c3c6879d1016216c1c581951c65386e70d8e930f3205f2646c80711fb229442d48098f0648f43c487850c920ddc1b88c8d0f4348e4663479990121e841c54791832a188c40688110f221e6447e88e70e1a1b0c71fc5230992124a646c7830f0e33c466a85070f1233bc23087850c5233cc3bc837b06d21a6c15b8eb50dc617f42fc88f11c7e3b043d288d10cfe07a41008c8ca47b18443c187890f0a191c920878719e233cc75a869b247a331a920c7870f0a17c42f686ad245b0e34746c611075d387e746922d1c3d48fe3288202a47b1e243c2837b06ee19240c281bea47723cc4865239830a09ba91bc1850375214e2fb8853246b23ec45a523383b21922918c5e706fa0dc4098522f82622c4a916c24b1b9d48ae1788244a45300941ea52278f121e143234885890e1e5e001888511921e5a912c2f1021d488e0a38110a443006440587ad91f61eb290fd177032d469e3c287830e2e157c3ca4815902a469c1ce521d84a2060a90dc7830b7a17d290cc6150ded485e2bb859b23f12ba690b830706062ba290bcadb06222c9290ac4fd0efe0ac419a86bd24270d7c37091fb109147e68fc8126a4230da42ef815c825b05b4096520d8bae48343ae520f8bae4714906c915114d482e2478564a413017c02e8a329b0b08740ef4d839b0636141bf5207871a163420c46958f121a52902ca3900b6297a901c84706bd325e05d8a6a97830f6c20e4b899782017c02e8b8897832f0402d8c96a3df47bc1af520184ee3e1a8ffc4fd23f147f63d588b2a3f71e9447851f98bae1fac48588a8a3b7476c09051f79216205a097c16d0b2a014c09751f592162232457c7a9115e175a8f9c311103715fc31d81c907f2206c43dc8b110f50aae15586bf23e30d7c8e291ef908a245648b8914a3db0f6c2b247d391fe1f4a415c90b105547ae12a835f1056242c42351e98a361bd28f3c8830fc723943f151e585da478e14682449aeb186437b4d739aea35cc1bf4e27844a0c740c281d89c4b3894713837ea3c305bc07385ed06fd20b6479882ca3bf0c74112837e81c705bc07151dd871a0ee28edc7f106be1ea442651d98b261d328ebce491c8e0dfa8eace2b1c5e0dfa8e9c6211f2537166e08dc506fd039e0b780e6a3a30d0c17c415782d60d140ab51cf90de220a8e6c7bd10c5472e18991c2a393203c3dec8e50f791d863bd85a50ec120e648b8838a38f1dec2d48760a38b1dec3b051c38efa160c1af8127108e470648587eaa37f1e0433e91bd86be234c46a884aa377242c46751b9910646de4728900a36b175c44f8917114d225e48b889690fb245c43e48c191f623028d9d177032522de45b85f6a36320443eac8c90fa946be1bd83710012001c0f151a3a3460e6a433c8a510cd1e4e3c987e28f2b1e548d6c5f91cd11e863d0885ca3571e8440a51a9902a0e7c8d3c7a110d146963c88861073d1eee47f87baa347219c4528812904b20943cc91a18f2e000a8cfc13301a54676269919b873e4666243919790c223fc440486f91ca21ba3cac7850f061e5438b5195803e464e1c5919190a61e343c5c78b0005457e0ba915ea2e718742fb51238982339a45dc7a110111e563ca8e610f0a45cc2f385df0f2a159429187890f0e17b41bd837111761ab43579151092a091c25f800703b219240ba8e13090a3604738887f03861e343ff8182917739dc73d852302ea464489185f711761e644428485093e37128c8c7890f0a191c1f284031ca2463e24d918d890a462e1c59189a28621fa89ec003227a060a3e4c8fb0f91461e00f811b020d461632e865719b945b60ba916ca307134c8b85181a2de12128bfc8a5110d45f62fb848522f722ec8bcc8c9110945de2fb880d11fe22da8bac4030c8d45ce3c2878306e20da41798718a2e3121c11d916f910e2294413516d83de065a3cac55b0f2945ae0ba8279227717dc89d823aa2d3029c6e751678f121e1c2f885ed0762186a8b2c11b0161458e8938822a2c312e4356515f84f208ea8aec8bb0bed456e410915991f61ffa8abd155227617da8aac24d04711ed647d87b4a2a718848a6514f849e17dc11c913b9176330e46488248f2723943c947959cee148c3c48785229e191c3ca86251cb11e561f285230f2922e635f8cc28f2b454c3ca88b92275454e4378df51cb2009c1eb51518f0e1e1412f86aea29345241ec514fa24605d46fa8e59004e17dc21388bd07b221ce4528872a29b0f5c437879522971e4c0015149a25e21ba8a3d13110d94516435914391f6214a89ad135101945062fb88bd0f371e743cd8002a27f17dc45e879d0f3605d4001513d8ffe23ec3c540418236010289dc1750bed44e61cf913790c244d63c8878f8f1e000a899c8b7226323fc430512f8f2a44b645c85f6a2571e1c3c28c81194e1a6c654512991ca22e2893c8ff101944960ba8e2ea2471874738512182ea065a11bc177046d447e23082190cf9) (ReplayFast.packedGroup 6 0x1f6c4778087199a1e44552850b057a037c05280a11a8e284c006800f186a347c0448179030a31ec0198eb504260e041c6804708be206a044c77906ee0dc413786970dc5021e42387f70fb61e143c187891aaa0c4c0b282150f0e354c3bc85f106fa0dec15b87dd154a332c2e284fd1a9a335406280c717e605f419b835f028a015c04e8a1301121e243c185ed06ee0d5c043814517e6031407340898f061e243c38d53199613f46a685c50fb61f7455282b7108e1fdc3c28d550626059410a87791ada03140638bf302fa0cdc1af80890289332e3c187890f0e354c15b87851aaa1a6c66547dd856e059428580a301bd1f1e0b38583014630622bfc7870f0a458222ec8f30fb908563c18789000e00143c88aa50f0a35543c38d530bda179c1bb8371042a11748a8837b06ee1f1c2bf81be8f8f001c3c885f10bda1f1a22ec7890f061e146aa87871aa60ddc1b8800504ca333434d845d1c3d2126424835e9a4b035c6e74c5b8f46316a10ac4c704de351c10a8ccc8f8f0ec43e34cf38be217b41bd8377037a0edc3e34cf18a7a3542449c7a91125335e47c8283106f1eac41b482f922e20ba66ac37d06ee17b40724c7d91ee1f7e45887de98e3083c33f4c198626049a603c69b1c452cf64b088a695171f7447988aa8f4f1e9c3e149ff919a258648b87f491e348ec44748e391fe238a42dc2df22751e763c487850f061e7442d8d5491a30284509485b8c7231f23cec7890f061e723e3c7890f062a9461a80131a3d1e7631a863b18f515fe1bd83770bfa06e210ac69b22d1076e3d587c6808f306491387870f06349c3c28d290f1234943bc85ed06fa0ddc1b889e701d22a2c28582bd03b627fc023804518e22cf431b8dcd1c36028c34b8c0683b71e1c3c18d2706fa0ddc2f689e701d22a2c15e850b000e00a42bf922712c21e1469487891a4a086c232800f042a076c63842158ef218dc10a867f1d2a23441c387a510b623c43ce86e3100e1a6c0c049e786f630643c192270f0a34a43c48d2506e2078c63886371ce115fe3c185f10bda0df41bd837713ce06842bf800722cd15fe60c8cd5244e15fa0edd22706e20dec60c81da99ab489c3c187851a521e246928c710c6e3ac21ccc399102f44cc2fb4215842a18dc18881c90cfe46ec40b4c19800a3062665c77918b723bc37149e78142279a60cc78318b630643c1837d0bda0ddc4f385f106fa0dec0504c5b8f06316c0c48cca98b7489c3c387831a4e1e1469482470d36316c3578ebc98b71e0c3c28d29244e1e24692837b06e2316a663c29f04f205f262dc63703be31c245ac8b50bed279e4ff800d13cd301e1378cca91a71e9c46949e781d22a2a3e0c37706e21e3634b826e8aff0dec1b881da88bb1e1c3c286ae82fb05f401487830f2229d422e8cd50be20df41bd800f0142279a0bec7830f1233bc22e8cd508c21e1c678878519e615fc62d86370ef2085433f88cf0f46205c3c6817d1d7a1a6c663831106ee0dc40e4817904dd15fe3c6857f02fa17b42f391af098d1e462f6837d06ee03a23c6c7830f1233bc3c38cf108ba335428384610f0a33cc3bc85ed06fa0ddc34b878d18b6085431b867f11a21e9447887910dc51e363c687870f0a1e2422e86af0c3605f41bd83710f4306140ed478d8f061e24677878519e605f43c38cf108ba3354758863519ae18dc62d86970a0e17b41be83770f1a00a4025805313ce2c4c3c887c08f1b1e0c3c48cef0f0a33cc0be8eb10c6e316c1bd837103bd15fe3c1878719e21e146798ce70d322eac73d445d90120e043c1878919de1e3466b845d0f0a33cc31a857f0f0e33c43bc837706e2363c01483f910ee21e43d187a7119e243c33f8359042a086439a8c5b180e1a5c34d87a09b1f1e0c3c68cd70be20df41bd80a11b1e279a404c5ed0be20ec23c6c5f10bda1e34404838d22ce0ee2404c7830f1233bc3c68c070f0a33cc2f6837d06ee383431b880918b538363c2878319e61e1c6788ce70d3205f475e8bab8f0e1e14356478d82fa1e343088eb08f1b05f43c1878919de1e1467985f10bda179c31b923d18b61e344f38e33084200a40298b131756339c7068e1d0f831e143c18cf30626160c3c48cef08ca086c0b4878719e21de41be87c097571e143c18cf30626160c3c48cef08ca086c0b4878719e21de41be86990a061f0637188ef11e21e8c3d287eb0f8222ac09280930bae03ac09e805724222eaa719c7830f1233bc3c28cf30c6e316c91e878719e21de42f685e706fa0ddc1b88381071a339c34c85030af61b8c47787a3111a12bc0748a75014a38ca6c7c7830f1233bc3c28cf30c6a05f46c7803524622c4a91ec7830f0e33c42f6837d06ee1e42917c39d0712448e8a1885e9d6b1b8c70ec697098d05f63c1878719e21e243c285ed0bce191c0be8e1d0a06141c6738cd5071a12fa749c21b08ca19fa711c30d0e6938760be87890f0a191c32487830bce0df41b88e1d1c4638ce58980530261388e31487830f0e33c43c28cf30ef217b41be83771c361e4615e87909c3b1e0c3c38cf10f0a33cc2f685e70d2e1a648914e1b8626160c371873511de202e485890882fb1e243c286470c9218a43c1878719e233bc67987790bce0df41b8817d180e0aec10c880b1c1a1b8c47788f10f461e9448488d10cfe1734232873513ce0c4c025922e9c1b)) (q (ReplayFast.packedGroup 6 0x27ec03389aa999705d48d94bd580ba017c5c84b8b8f121e0c5ec8bd50cae2e2a645cdf51cb21e0c2f385df1d0e15a429e87511a6d31f62fd8e6898f710c473b4c5b971227b260cc32314252eae3c082190cfd04c62f785e3063e04c245cc5b30eed1fd62dc84ea8f7f322c45c8cb6876b0a3c122834501950ece1d985eb07690d660a187f5122e1efc3f4809306b204925afc46f0b0e17d233ec7810cf92cf60b780c502bd2c9e355858f0e912a2e3c282cb0d4e1bca509c16d0261279e11381de92130dfc12b81d891a30c4c399488d8b820d442fd877690ef031c16180e4908f143c2db84690be9206e1c1845b07f120262eb8b3d02891ff60b2830501ee048a3f8c4ff016e037a3f5c169006a160409347dd82ca0c3c01981268f27000c3c981008f530af4285869d8bae2a2c06f40e58a2603921c8c7830f0a17c41c885ed076234841d38e5087231ea43c287830f0e355c1be85f10bda179c1bd837706e2001c0048131014209bc0748b65142a333c55380a31b9e1a740078d49072234823edc81503291f1646b87c391621f123e0c21b08ca024a3d4c5f10bda1ea41d887a907222eaa3d5c5fd05491ea63c2878706ee39a43c4837b0c3617f4357818903710d4e30184f2824305a402e85ab01261efc3e1891711aa1fd43f7814306a604823c6c58318321e3439a47a582ce0af428580df18fa1b8a3d1c58306261cd4091878d922215fe45887f0842b08545af8b2701fa2b1a10ac215177e03c468444d9871a10821c7cdf51d0e0b7c72442f78f561ff215bd1bd0cfd085607b80ef17dd022671c8eb704f23a2a043c7890f06179c1be8371042a021c0988b62810f08543c187890be20df41bd837706e20da404380b3014247845098aa50112011c01a80d71ad102263c187870f12354c1bd836906e20ddc04380b323c22a942f8837d042a028450980890f0a355415b86991a8e481c3c642b7856e1e0c3c4837b06d20dc41bb8087016647846928aa4856f17c410a80890bce106420e86290f061e1c3c48d5306f60da41b88377010e02cc8f08aa5057a142c1be80a114261e146aa83130b0605943bc85ed0bbe1a5c2bf873512121e8c45488ef0dbe1adc2778d4d09ae13646c5808f0bad02263c48783056e02246a342b78f061e1c3c48d5306f60da41b88377010e02cc8f08aa5057a142c3c28d550ef21a6462d82b681131e0c3c4837b06d20dc41bb80870166478455285f106fa08540508a1305ee02246a8855d071e1e360078d1e871f17b42f38391097d022604380b30f061e242f685df06f60ddc1b883690112166c6a684f30c0647842fd8cf28113148c17b8119022a148c17b80eb010e02cc10a87890f061e142f685e706fa0dec1bb8371071e1e94072878d154a02946a383e10112100c26391512465022610a85f10bce0f8404484208f4b0dc41b482f48f1b021c05982150f121e0c2f6837d06ee03946b4878d15491e461bb8369053a180c150438f8a461e143c1871685ef021c05982150f121e143c185df06fa0da40ad8bf3071e354407885a11ae21ea455280b502fa1e340518ccd05ee1c5c70442f78f0a1e0c3c48d5506e20da437c87031a1608f417b478d8f061e1c3c48d530a161e146aa83130b06059410a87790be20df41bd81230fd61e8c45485d7011e23421c7c08701661e0c3c485ed06fa0ddc3c887830f120e3c3c68d47014a36ea1c7c7830f120da42ef808701660df40ad8bf306e204e40778d0b0f4a351c3d48aa5014a0e3c37c82f88f53021c0598cd48f4b1e0c3c4808701660df42f683770f1a1e460728aa48f1b1e0c3c483690bbe021c059837d02b62fcc2f680b7016a35340be84890dae13ba1c7c7850f061e246aa83130b06059410a87871aa61de42f8837d06f61a6428187311212243448887a30f4a1ea4454888f0fe2175c2578c1907da279c1ed8d3908b223420f1c489097d02263c48783071e1e42043c7850f061e246aa83130b061e1c6a9877906ee0dc404387a3121202240f18629180e1cd43c68ccc83c708546c087c10f061e2410a837106f602240f18c7b0386384a3e0c7830f12022404387a312121e146aa83130b061e1c6a98779180e1cd43e08ccc8f3b139c14b86d881131e0c3c487851aaa021c3d180890d2e1e1c6a9869b199a1e243c182b71a8e17c41bd837d042a028450988770f0a35542c185ed0bce0ddc3ee80e9098e2a941c0838d008e00d422f879d07f102263c48783010e1e8c15b8d470be20dec1be82150142284c48487eb0f0a355418985830ef217b41bb87350c521f6c0748aa5014633343ee808907720e34023879d8f3a06140068c348fbb1e0c3c487908fb71e0c3c485f106f60df410a80a114261e146aa858302ca179c60c803513ce10841c687918f22347a15bc7830f1217c41bd837d042a02845098909111a1fac3c28d550626160c0b287871aa61de42f386990a061cd431482b7183212bc01a83810842279a15bc7890f0617b41be8377014a0ada3c8c7830f1217c41bd837d042a028450985ed06ee003c15bc0e9154902262fe87830f1217c41bd837d042a028450980870f4621dc3f587851aaa0c4c2c181650bce177c4048381071a011c01a845f024a35e41fa80eb0f2a0eec6ca856919e1021e3c287830f1235541898165042a1e1c6a987790be217b42f3837d06f6) (q (ReplayFast.packedGroup 6 0x22943f347d7914a1f5a3e7c8a50f9d1ee645287b88f6722943d9487991aa21e240fc8d5103d206646a8818913323cc44c488f91e6223a419c8f31065228648588a09077242c41d489f922e227a459c8c911b91f9646487e48f9b23243e648ad91ca230a3dbc8e50f6d1ebe47f87ae915723ec46d45f7917a17da2ebc8b30bad22a645685d6914f22ac2eb484d9152175a425c8a70bad0d7e426835e8f3f212c1af40038f3e000a0a0c1630281050e0b18142967b05dc8aa423982ee08e20cac1750329064e0ba8192828b058c0a247798c461de2593c5bb167901360268c1891731e0c45c47858f0a2c9a463c78723d103960b780e4910f0c5c6c247c182d21f023fec5770ff921de3c08e9290c305cc90e47898f0a4762050c1710141026e0b8809a813f05c404f409d82e202720afc16b02bd056e0b5815a8d271e2434946918f121a42347c7890d1d213e3c0911e81d305bc074474d8f0a1d3237bc7870ded1dde3c187768deb1e1c37a46f38f0e1bca378c7870de105660b5815882bb05ac0ae47758f061dd23b9c7830ee51dc63c187708edf1e0c3b7474b8f0a1d2a3a4c7850e911d1e3c287468e8b1e143a2484582de21da097c323025d2076390871c901b0d7c2eb91fd109d1ffe422835e8f7f0d7c428884e8f4b051c03d479d828e045a3bcc61d21910dee269837a889f17dc89488c68893113c2ee84488e1b0f9c8a945f18c46333a2efc917103911fe8988800871f05d43ed437d82ee45c21bdc53723350dde218919c86e3188c3a8870c86d344c4411419782e61ffa063c4db073d021e5d1805d13c5011e67980c7008e021c3c2878306e20da438c87170abe0bca023c047235a347c2ef85f100ae11341bd836903fe021c3c487850f060ddc1b882f506fa32d423f8cab1952329464781970dfe17ec764829f19050df61b8836905ea011c8d68d1f0bbe17c402b844d06f607fc1c78887191d031e043804700ae1e143c185f10bbe46b4226837d196a031c2af8716818f177c2f8804700ae11343c1837b06d207fc68f847f19561e146548789194a065c2fd80c71cfd065e3ce8e38818f177c2f8804700ae11343c38ca7010e1e143bc837706d21adc6418ca3032e0a944308ca1016608f406386af0f7e44ac6408a5f09121e940538c9e86fb011c8d68d1f0bbe17c402b844d06f60da40ff87850f060dc44068c7d06fa0be42fd824504e2221c6558ca9191e218437f8ec8910f31ec02348618f0a1e0c6558ca9191e065c37f89011c852036043880d234e38ba406c047235a11fc2ef85f100ae11341bd836903fe0df42fd8e77191639fa3cec04708fe021c8d387870f0618147598ebb1d3e194c37e802507b221b447f8861101a0e7c8b684c904e21b621bec5df0be2011c02b844d06fa484404387870f06181475988871c062e2c09a879d1bc532d62ae83e29907320c651c7870f0632ac35d8ca698fb021c3c287830ab61c5a481c86511cf2324473418382e6060a2f6c8c91205065e3c3878319561ae46534087832e180c63e837b032e18041b4804700ae080c2f685df0c0613ac2f8844d18f618042fe80871d6526be02f8067135d31f66858e7e832f31f40cb488788623aca3dfc5df0be2011c02b844d0f0a1e0c1f1847f195632a4651912b0dfa3b1223fc43119b5065e73f85ed0bbe13ac023805706f60da40ff9125235a347c68587bf04e2177c2f8804700ae11343c487870f0a1e0c6508cb5197632e465b86551c7a3ab40cb842910263a9445283e3110e148c23f84950d321ab47604d1f9c5e07bc73b4d0b89a6398266dc4291d4908ee0bb823a99ab23fc430839a8fff060c2fb92350ffd331e30e915c990f1e544314901a352448242dd1a322411e5647288c68e1b1c3489789008f2305dc89d45e7890e45ec8b9439182ea487a0bec17710b5021e3c48783190e3282023c0471b4e33cc3c187850e2e0dec1b4837706e247543ca85611cb21c6417885f10bbe021c2ff82011cee11142138ccd0f21021e3c187850e320dec1b4837706e247543ca82f10e2e1584892808719b5022614980d2810f17e43c187850e2e148c38c82d106e20da4179855f1d163adc04491831d55011e2f391ad1b4e31f46798e771d0e39fc3a8878306f60ddc1b88369040247546638d0b02fa09c402383911cc2134c043439189260f6c1c8417d82fa09f466a8dda9a1717b42ef84c909e6335413880c90d86020447484231a1133561b88369048a335417c4087810e32ec361865911d23426433839e99fb1c348dc848699ab051c66a4cfb828e034a1c8c37d0be20dec1ef807d00920282023c08707221e243c28647008e18d47384cf1a2ee06522f3c5e71b4e46b46788cf38bfa39a2678cc7d19b51e466ed878906f60ddc1b8836923ae1e4413b817d230a320a663ce7f06f60da41bb837123aa331c8eb4cdb9cfe0dec1b4820106ee0dc48ea8e771cb217c42f685df088a109c6668ddb09e60a9413e84db19b533561be85ed06ee03a40654ccf8ea219823dfc7870f061efa643cd330cae34ba3dfc7bf199e1aec35c8c86999f1e0c3c387bf02fa1af465d4ccd828e0202462c8ff118922fe45f85f68bcf179c2ef837106d20be42b48e871cb237d429e91ad1cee39643c287830be2177c2228427199a34dc37f8d34999b1e143c18cf919fa1bf467d49d793ae) (ReplayFast.packedGroup 6 0x13548cd529985ea043a94bc8011c054a56324864b0642164c3a45293a52211ac3498445089208bc2df8078a52311ac33682230d254a3e3268649251b11c4349528b8b760562944c0c1073e4a1e3ec8868a50b14342db82fca5070a5c36c871504894a0689887af224e0e7400d81950992035413880d0a4ff0d142da810d02b549f6313853d07b149ee36682a6a4f31b3c15352778a221bd2428c4e7091d0b361668850a4eb47dc0e352738b720d2c36a8772a4e3100c1ef526f8a3e0b3c0744add95ba00d401c89c695bb2b7401b8992a4db08bc050526b8a1e147406852698a3e039a304c6090d293e162ad83e09c93161c2c684909a6f1a043254047808e3e12094c04702512d7e0238e4891e7011c69b489b808e2d7a423c047108d17d602388f286ff011c44d42fd808e17d217dc04706fd09b617d836105f909ae136836b04d546468c88388a4cf1afc330526587ca108c1ef5263a47a2fb2930c0f11649325600e879a9927324c64a86fd1921497e351848522fe237a92eccf30909496e1c48c8d991a0602906c5ad067e483292cc33f0ebd2e8e24d8ba2a4af16b419f880ca49349241c55255957a02d45134a1d956202dc50e4b3b96762f340778cf6a4a7157c0884b7d95562e0c07b8b7ca4a30494927c7c1249b1e9c3f7524b81b22032924c17310a5491e15e850b0dc219f4922c8d311e933c60ba8cf0a4870c1c406524182ea136c13e87da983b2dc460e805d137548f668380ef16b948ee3dd806ca46b0a4c0655233a2b20602918c5390909489e01383d8a43f47ec453444f889e17c290ec49b071148668ae9217998608da908c13303ca020267ec75119f948262ae83e0a40f2ed45cd80b914692efe37e8bbe87331ae41cc4c8384f6320a460c8c10c7948161288180a3fb108c4805181a30208e28fcc271048e09028ecc17323b147be6b6839ea3d3134c24351e190ce0e6a8efc1ef0325476e011879aa3b3214c1c451d7901621328e7c10f008a01e201fc01d007d329e00e8ca68ca7194c2fb51cb82fe470e4008cd5a24e0652436c3d519aa21b28dec40b07bd46ee891839a9c730e6c71c885ea36719cc3bb51af858a1bd28d6c5850ad136b61a6815c9b5736ac6d685f4a34f157c24851a38102460e03d8221014145ee21383d4a2ef134c1cf5173857e0a826f1cde31bc20dfa8b8c0d322d3032c8b3c51301d1458640592029ca30f9c728515b892a45562918490a2a709e40ca515184fa06528a7c4c9227712542475133892a122a897c55f092544ae211839ea2530bcc38f512586da0dcc134511f84f608ea7c2c31d043a0dfa730c71f0e3216247304eed8d561c72764c49b0d453b1613c82369d8311c434a4ebd89363e1275dc3eb07ce3bb275bc25b05cd3ad628c80e69d6708a43484eb191ce2042756c0cb0a2613aa755c27103293a9639585751019383626b8e0c9d3f134c1ce4e95a3de1d7a749c86f07ad3a2e12f82409a4346446904e87894a31ea73fc4c9073d39ee2648df49cef125463d4e718e3a1c641a588b89cd31c7c38b831b0e993986190874c854f0b1437942a3854e0d8c1514e5983ca4482728c3d70a46124424a838a9c93151c2a985f49c87025403e48c1918222d271ec4b9091d38e68a183869c6746441c34e2f88523422711c3a10729387e433839c825304440b681290be93876379861a9c37127c2414d1f8a72347a709c27b1b15383613e80c09c130af44064e03834e05fa40bc8171beb109c1cf4ddb84fa44826e7c7d3018137363fd835e8e9f239c3a74dbba28e0f6241fc7fb107d369e28886f29b2b148c2434d8f9076480a6c5c24d046d36060d38cca9af332043af4c19983217da6bac42907aa451c1cf4d71873a35b68cb84829ad3035c05f87d52341355e3cd8d53904e08da6a8c14700f10b9e17382429a6f0ba469b4d4d846e029c2414d39849e08da69bc2ef06fd34d62cb8327142500fe042803e9a5f10a489c4d29848e08e2693c2470d6134961d3839c9a430f9c24e838a9a3f0f648e7890a9a17083c4244cf3a2fe201a652c24b1949336e24f824f199f120c8b78236996f12745d14ca7810a452c3db803e994b08dc651d15b0305323e149824499170a4c9154c83916e238c3604c81915e247a63ec25f18e1207e40f879e98f70f9c1c54c7185e2090a60cd17f0905301e898839c9747462c2414b8b87d60f5248bc3e7070d242e29c8486921310a41cf48ff8cf623ee46988a88e9f1b0c243874f0a461c7a1acc16506b10aae19c82aa91e70c7448448e582ca47e246ec16523b5236e0b2921691ab05dc8a7412188b204823d4c1670f511e360b2878c91a31df470d488d82ca470a3c1c78311191e8e0b287a29193482490248c382ca472a3f8c1670fe1206e2bc881a917b1df446848b18efe301a452c78118e11e1e3c3921891370b1c8ef48518f0e35d2371c77f0dc51b863bf86e08dbb1dfc36e412582ca0492091c1650245049e0b281268ebb1dec3ae475f8ef61d7a3adc77b0eb51b7e3bf86de8e5f1df4397417f82e605fa0c0c1730301024e0b480928cf31e0433c467f8f0219fa06fc16701bd1cc63be87308e6b1df439a472d8efa1cb2399c77d0e6519ee3c0867a9083214442047f390a21fca421c8b111351fee45887fa8007210c0014829908620a23ecc8430fb11f4642187d08fcf)))) (q (q (ReplayFast.packedGroup 6 0x129412886a294ef29dc2f785f31cba15746f9801f14ce35f253dc02914af17bc2f98a5694ef17bc2f985c70052299e0038a57876239341d380589497092c11c49f79caa009c6f949dd8dca1aba2e3cd7d06b3008472a435384be1aca0f1c723118106e60b8816b00f101662f7817102d605b42f4816f182235f40028059132625f44d48dc1014a028c4f789dd098e1aa4355869713ee27e415e850b0626160c0dc81e313e603c409287ed23f61b8a0dcc17102d626a40b7897d02da264c1ba836f06f20d9c06689f1016e37546ee8d6b034e378c2fe8dd680b301646e0417b86261cc202ccc111c9a35f40028e1102de05ac0dc8a3702da28846088d7d150603b402c800506ea0dbc53b8111021e05ec2be80a914ce099411e8a69066e0d4c1878213024a1fa43f789610f4e050c2e3809286a705bc0b581b9146e299c6be837506de0014132823d14d20cdc6088a4b02da288454180ed00b20d9c52b818300a2200453d87af08be006c1ac81a70b4e16b45408a8906a625942fd8e3682f70e2442a885d0f5e1f4400d80af042e0c2c0bd8a5700a229ec2c0845f024a49340494a7782de05ac0dc8a3702da28846088d7d150603b402c8a77156a0e2442a87af0036069c70085fd1bdd2ad60b8816b02de06e451b816d144230446be8a8301da01646cd807900f600141ba836f06ce12542be80a9093a299c6ff8265092208f45348337156a04941898a870e260be255ac16f02d628dc1b387e90fde25843d381430f8216b45428a890cda1c549564a7782de05ac51b816d144235f4002837506de29dc1988305156a12542be80a9093a04945338dff0fd209942478961107208cc122814305c216b437c927315112ad61c4885d0fa202bc123824b048637da541c16f02d628dc0b68a21000a2ad4541810f14ee03bc5804a83800a2ad40b7816b146e05b45108b0702222a0c0788b019bda24cc5cb8b00960f2ad40b7816d144224cc5258b07172f02a48c84b0786ea0dbc0b78a6704ca08f46ec816f14d205ac51b80bb15022c041a98e0b04fa38642fd8e20960324cc3c5915902e205b4719818307ca070402a43538bde17841a94ab5926638543c587ad0036069c71885fd1d21292e0b7816d14420dd40b5836f019a032c0f18a7f0152371c53341b99afa0014608816b02de30240dc80d7001a377406680cb04e2292c5809235156a092c7444b0189920e3c7184ab582de05ac0658271126648d46ab8e88949705bc0b581b9182235f406b8ddd019600340028c090bde17841ba817106de17cc2f48a4b246a3a24132824b172e2ffc02c819900f236aa0dccd7d000a0034604837502d605b41bc816f1ad62ad456581b9160206640658b0718ff02d46ec4b0182da05ac55a8c0906ea05c41b7807915de016c06b8d99246a36a4132824b160130261ba817102d605b41bc816f01ae00346ea80cb18122ad456581b9033201e46fc8aee981305bc0b580d71baa032c006837502e20de40518c0917fe2e5c0dc819900f231fc6fcc05b1b3930260b7816b01960dd40b6836f06f2099491a823d0372043c6048b6d01de37b26bbc32f06bd2096412823a9ae7450c8ac8389014e06026b5c0a50146496a0f1c5ef0bd2078a608c0071af9292e1ba816b02da0dbc1bc836702de304400480071ae606e46b28d77034e2b2c5b68a4b01da035c0518d6f1ad62ffc08780cb1b8f08f41324c118bde0dd40b5816d06de17a41bc836702de360c71880051c2a06e46e381a715962db452580ed01ae02946fc8ddd182204440f180cca5b70e9c92052d98a76121a96bc1f905e54b560a3879d1ecf043c789c58b1425377e78981351ecd078671a827d1bbd07760ee836d03c145ee312917a89eb086c232867c89e313d42ed84f0a5a7016c19d8144a5a30b0410f819903794b3e15e86de82af4b441228157068a057427292cea5a30d24415815d259f16d424952cd8a7612120e8c1d3039a0bea0e5c1cb03a20bea965c49b2593120c8c4d18907114b1e1a585b90daa1dda3c2c3210f094b163018776a58711041ef52c189aa120a95fc4a5071202bc95ec7d110b94aee2d8844c92db0d442e0815c92c716243a5495388da0282492c3a71c71248e0428923124e004c49249518e961aca4a7c953129e254432e8962929f195c32a894e92cb16cc38a877292a725944b6865912a54ae61a7896ea56f0fa41c352b58b7636b2959c7230d454ac68eb8730a55f14dc242496b8b2a284a4a3c00d001e251c1c4803310ba1f44058495f8b22284a4aec50d09e5253623a869292970e9c86c494982ee05d441ed04f0c7317f4841441f903220f220dc41f0bca106a31ac63512ba252431b895e8c6b252c31c86351299252e4a5863b12d54ab62de8774a3670e9c1c3496f8b7a46ca4abc95712ce1afc4b752ab8c3206fa68fc4d31a3d4aa62ad8492a54f10b41ec52a58b0e1062951c319021604b2415c349019216ec0af42539056094a950c4a507114a7e24287d1111124ce0bb8e4702e6384449980051af924ce0b6816b253e0444014837902ea0d9c1ba836f23aa05cc7088dc502e217cc2f4816f246a376406b89231252021401a8da31266002403d83db08314a7e1b7837506ce0de46e2817523aa05b40b78df3023648d449480d71bb136f66f7811b1b7948d60b5816f24694a768c48484a537) (ReplayFast.packedGroup 6 0x1ca62f4836f0e961c7c393c5e106ce17ec71d439982d605b455f8331147e0c1c1cc8b5b057a142c40e816d02d60a042f083671d7e1c9c3b9821502d605b455f85ad0efa05c44cd81610eb62d6410d84650f7e203447c87290dc51d6e0b5816d157e16b43be8171133605842f983790d2219443af891b123e24848fd87bf0dc608343948af9115e19b422c8b428e4f1df40b6817113360a040b581610be61adc37088ed11f224543df8213041a086c5738af916b23acc33586510eb608521ccc721147e0a041cc871b1d7205b40b8899b001e0034598861915a514d60068ad287331c842f0836707321c743b9439982d605b455f8a3f02de1b243638b0d019e31fa140c5e102d605b41b3816f0df20e643b982810d921b1c06785350e4e28fc44b80ef16a22c3405d8dd8912f05ac0b780cf174a2f8405c8dd88e4f05ac0b780cf0bd20dbc37c874b02e205840b685f306f22edc4f48d07163e29e46808cd10efa160c18980bb09fe169c15783371bca1c8c6f486e50d2a340c10d8465101914d637c85e106ce1dcc35b87750bd20dbc3a5816b02c205bc294853b0a6a23d450f8c930efa1c9c0788aeb240e2ed427f88a711321372393c77d02d605bc067817102c205b45598991160a2c7405a82af066e13fc26e8de5112e1c9c3ff8091109523d60b5816d25bd0a061cc85e906de1be43a5816b02da0a0447a92df81fa03dc3818ac491eb1be42f083670ee61adc3ba817102da2c8c47a8aeb01e226442328459164219a458c48f591ea287a930c17102d6269c10d8bb8964705ac0b68bbb01e22c8a649c16b02da4982575c17102d6269c2328459177219a45d84a1f82d605b40b78a1f01e228d247ac5350a521c960b0921e85af1f0408d80de85031be42f0836707321dcc35b87750bd20dbc3a5816b02da324c16f82d705ba1c9414086d596b603bc5f54281947e1adc0b8816102da1dfc15e850b0dc223b447a88f9105e234c3df92df243e4b8407785ab0b4e04e44cd8b4316a20a0410686730daa2baa970c65102e205ac4d884f5041a2fa43358b90a5bf19440b8816b25be03bc4d884f508b22fa43348bd2a5bf19440b8816d133613d422c8b590cd22d0a392c5e906de1be43a5816b02da4b745ae87251cd94b76077858317d928fe0b5816d02de28fc0778a28a43f1dfc15e850b243e1b82649c65102e205ac0b0816d02de2edc4f48d07163e29e4682877d0b060af428586e111ea23dc46984f51a0619a467c85ab08b222ba1ccc5e906de1be43a5817102d605b42f9837902de0854956928513d229e464983990436085c6818c0d0d2a185c37dc00f19e90e660b68b1f0bd20dbc37c874b1a0e160c189816b176e16b419f816f14f205c44f4877b02c217cc1bc92dd06be1efc49091c525be340c34a83991a0a184c67a84630a1220321ccc16d163e17a41b786f90e96341c2c186fb02d62edc2d6816f14f205c44f4877b1266058428588af08c611641cc52df82c21efc46c817109ea27a296ec16b176e16b419f816f14f205c44f4877b0bde0dd40b082b9055e0af415a8c0d19a234146648dcd1a06119496e86f51c2a1adc3678cff238a340427c8c80a5bb186433e8cf511ae14244574dcd8be60de430a8694992717a41b786f90e9605ac0b68215255a4a1458f8d0706262edc2d6833f02e227a43bd85f306f219443488d030cae086c649816f14f205c44f4816b176e05841bc83670402080c02b8dcd19a20664962c00d1819373605a82af1b9a0512956c16b02da1c1c37f9262a50b05ac0b686fd24c349845de524d857e0a928dcc4d31c3546966fc8869073546461a78671258a08126efcddf1ead3a5e3cb848485cb0b941214e918fc6040a744c2c90a3203a271dc5f90eed38c606485bb02b5386627d85a30bad014e029896a9c2b0b2c35486f69c17089c0504e018046000a25ec4bb097a0bf26ffc40307c137e60ba80029adf18940128d6e9bef05cc43082510bee18c631886a29bdf0c741324deb864a08740ec4de787c2119c1f14ddd8e6e1c726ebc7490636096c1214dd5964e144c062836301cd36ae3328da988d61a4a6b7c42d2291358e43a83d899fb12741c4885922f23022675c5c10ee533a62338e4909264a142484cdb870e0efc1cd4c09893a12125f1c61d11692c1e313853714ef12148dc870a907f49c42d883e08bcf0cc4171883f028503b629185e90bc229dc23d80ed0aca158c2e380070bcd278e26a84868bcf05ac0b68005021e0b441788e4d1c22391c2f38dc08f57469444040ed81da108c53b852313c605ac0b787ab01992c060e1817e93c7466c26a8dd88f5713248cd45e7849612748c044ef89de00740118d6e89df358c00f8d9a81db03b4732412185a208e2076c3df07ca29dc23d85ef0bc20d9c29185fb160200a400391bd1cfa302427787ab0bfa17e43bb85e709ae121c44091310fa6449c58380c70be60de434884d717c605c40b686551d2e38ec6ed827d1c1a32dc10789e3161603b40904be382d605bc6748be3016a2a6a583c16b02de33ac5f380b5153d179e0008de51bce2c1c2f34c1189ae0df23d5c37506ce1eaa604ca770bf611ec5ffc5ef0bc205ac0b784eb01992c060b8816b00f62c025cbc62319f92c065808d7c960f134c26a8dea960300746d14ab589aa09dc66d4a8982e205ac03d4a838e46)) (q (ReplayFast.packedGroup 6 0x1bdc70a86cf0d4a2e545cd8c93061a028c15a8339111921260b58171134e186440ec00d16d513660b58171134e05b455985f30bd200a401a84d9175d1cae2f983790e551d6e0b58171134e17cc1bc846508c62ee45d6872b8c261a520bdc0f302d605b40ed8ab30aee0584457884d122247048fa817a8e4b003c5d6417b81e605ac0b681db156603d42bb8a1f050217bc1ba817b0d2e1bdc2fd86f282f705ac0b889a702da2acc499836f0bd205ec5de874d0d4a1a9c5d98b950616003c40e41db86de17a4392875b02e205b407980f113221e845908465043605ac39282150ef6076c2d08a1f05020584649871b0aea3afc75c884916460af4285880d115e1cac47b86e2909305c40b68991001e003458a861915911f7e3af891d11a619f23d0c5f306f20b5a392c16d01e603c42f983790e4a2264590472581e61f7c392817102da03c44c88aed00b605c40b585f90cde01fc6d9472581e603c40b687df15da076c0b889910b42287c2f0836f0bd20d9c3bb87a10d6e2c8c28587250aea2c943a68697259e1b4436988ed163a2c144b080bb25a51f7e0ed80f30b4203c450f85e102da0dbc2f4837906ce19c43bb86b70f422c8c28587250aea2c943a68697259e1b448c886d311da2c7402b8b0512c202ec0a2472581e6287c0b8816d01e2264423285a10e491e862f083670eee05c40b680f11322119410d87810b42287c1ba816b02c20dbc2f4837902de1b244168b05019e2c7405a82af1bca13fc6f186e50e9a37a47528c9283b705b407980f102d60cfc19d8337042a2bb43558b0481e703cc2f9837903b6340c16bc6910bf21a5212ac5ad24b1076e0b780f314f20954682850b057a25bc0b68b1f02e227a40b58bb702c20dbc1bc81db027a0c2c1878cc918be00343d08c0c83b705bc53c817113d205ac5db816d067e0cec19b821519223344393800d25a2303209ec13d08ca086c406835f023a047c3e187df0f8204d406f413d843604f209dc21b0a160af4189813b027b04fc09e813906be1f0c3ef82d682770c4c2c184650436142c15e880d0bae04ec09b81db0f82046c3d4425592de03cc0b78a7902da2c7c0b889e902d62edc14085ef06ea05841b785e91092095415c82af056a30346688cc91b9a1b24681821508ca16b44f1874d0de60b3491e86b719ea160c284920c93c705bc53c816d163e05ac5db81610d2e1aa43538cff247a15f428292b092df03cc0b5816d0be60de43c0877b1a06085444cc6630d210956079816f14f205c44f492c501e623d4424825502e227a41408dcd1132119468148f582d62edc0b6833f066e08543648cd0909305b40798b1f02d62edc1b785e906160c4c6648849247922660b78a7902da2c7c0b889e902d62edc2f7816106be480c3ef880b001e33d4166889919fe15f428280a5101a04e406f48998d2e1a9491e85830e6109560b889e9042e086c6068dcd1a0503ce140817102d605840b68a3f04aa03bc18289b101e617142e985cb0a0a13fc284850b17ba2f845e38beb0a6a20b410a8637112e1efc10b821b16e61ca45f448978bde05ac15c82b516e62e6435482cc8c6f17bc1ba816b1242244c3ae86b70de61a5c3528636905b17bc2f0837506ce1b1c416453582d605b41968333174a1b2410a40f382d609540778171136228fc079800d16e503ce0b5825501de05c44d88a3f050205840b6836f0bd214d40798355055e0af415a8ba517d62e646e68be908ca1b2410a87570d6e1b3c5f085a50eba247c45792dd10931a9c3a6475782d605b407786c9042a05c44d88465060a17bc0b08a8b054e4b745f6871b0d2e3b1c398890f1222234c457875709e91b262f785e106ea0d9c364882d9c761bd2079c25501de05ac0b680f3065e0cb41998b91174a0854355c5e106ce19c41ccc6d30eed03ce12a80ef0a6a05c40b589b1050205840b6836f0be617a41bc80f3041a086c5c88be90d221ca4328866d0cd62f1c5e982150e3e118c2d4874b0ebe4b7464040f384aa03bc29a817102d626c41828a3f050217bc0b087bf1226003c5e38399173203cc5f582cd0d2e1a9c96e86378e622fb2079c25501de05ac1cc8b99147e05c44d881610a6a0c141af800f178e1ca45f4857f0f7e225448980f312660dbc2f486370e9a1a5c3558bdd0afa207605287eb1c6612ba31bc255060a03bc140816b02da0dbc1bc92dd17da22f4398869b0c6e2e643d08b7c8e5317cc1bc86170d2914d60b587810efe2fa46e68bea873305ac12a80ef02e226c451f85f306f2003c5e383990f0218245f4439984aa05ac0778933147e05c44d880f3000622240078bc701460c142f7816102da17cc3df884906be225422e857f01be1fac59d8399245a2f721ccc5f30bd215f4093802908420e044f184a884ab28fc1ba817102d605840b6836f0bd20de455f899b06620e645ae874d0d2e14d435386a516062d2c18082b5014e356c0068ad31b9a2d6410d8849105a0954007817925562cc229ac5e906de05b41cc8b5d0e9a05ac55f833102e2266c51f85f306f22d6c394869516b2207444b830306022b9c581853506de0de43d0489782da05c44cd821b0a160af43bf869702d62afc2f0816106ce1efc3ff88f90bbe4b3c35b8777112e016c02e8af912de2d0a44bc65102da07c43388af8903b05b41cc8b5d0bd20dbc3adc71f0e95) (q (ReplayFast.packedGroup 6 0x2edc07a86290bde17841ba816106ce085c08e80a5014633fc66484c104de09a45458179048a1b54249871f03921dfc28586d723ee1ddc90186510ce2198c09f833b0e4e32f210bc17113d2061462f8213061605bc53c80f502c2085c2e985cb0a161f7436a857f11ea0d7a10bc17113d205bc53c80f50bde05ac0b685f3001e33d410b85810afa2cec67f800d071a3a34606421782e227a40b78a79030a317c0078cf504261a5c185816b176e03d42f781610fba1fb42bf800d08ba303406f82cd026e1b543bf835e827704ec36a869919fe05bc53c821702e227a434b85ef0bd2131c1c686fa82771a5c0b889e9030a317c109813b1a0605bc53c85ef06ea0c3a10bc69702e227a40c28c5f042604ec681816f14f217bc1ba8cf7042e1b54187c7872589085e0b889e908be061462f803304261a5c2f7837506de17a434d8699199233fc13784c702f20e048f941858d2e05c44f485ef06ea0dbc0c289e3061e085c10d8c0d1a061e1c36a869b24723322187c18513c6160c0b889e902d62edc07986290bc217cc09d8d030c8633dc22f8035061e1e9c43c809307ee015c02d805d0776324467c866d08950c3e0b889e901e606144f1813b1a06190c67b803502de29e41ba836f0fde1f1c664826f03aa35f209dc5830efa0c2c0b889e902de29e40b58bb701ea03cc31485ef02c205b409d84650daa23d443b88d911a61efc00682af181a212416686c919ea085428485ad11510616185817113d205bc53c80f30c8219146818cf7006a160418787ef024e06140518cc8830b05c44f4816f14f20dd41b7826f030a4b12187c17113d2119410d80f30c5217842f987a710f2234c3e083f70cf6015c21683bb0ca2112c67c430b861e0c2c62f8cc902e227a40b78a7906ea0de4006800f181a33d40c28611037d0ade10d8465056d2c362f0836715cf1dd42ff877291f715d4396472f88ca23ec43b453d82d605b407a80f31bba1cbc55480f115ce08542cf877b02e2269c2bb8a1f0d2e05843528bb30a0a029429e4aa981ea1cbc50f80f31bba1a5c314817102d605840b6899115662b9c2d082150ef62aa435286a716362bfc2b88505014e14f66e9853d0a763724255865323ea3594047884c955305ac0b68ab3067e16840b88991143e17bc1ba8c93250a15d43968907121e2454469875d0d6e1bd443b8b210c2a0034564472f81e6377434b80f50c5217bc1ba817102d605b40b780f701fa262c50b8ae7042a1c1c2cf8333161a2b14183872f120e243c48a88d30eba1adc37a8877158218540068aa8961b05ac0b7816d142e1a943538abb155e029c6e94b0582d605b45ac80ef17d127ce07a85ef06ea1bd451f81710c2a184c582800d002627ca582c16b02da2b4c0778b7296072be42f783750dea05c44f4816f14f218549624af98be60de43728aeb8bfe1a4a573c5e106ce2afe36287728dab03d436a8d0495170dd42f7836f04d2124c93c824493c703d40b5816d24c525be199875c923b458c0ca48ffa2ca1f243c5489981de2c0a36ac16b02da1b52424c0f502d605b46688b9b01e22c123edc8ab0d451e860b5816f01991cc622083e28e570de41b381ff0c02080a394c21b0cf51c9e10d846511fd1c0e2858e088dbf1d44361465388160f82315c00f18b918261d88058854f134c8f741e38c3e078a140c2bd0a16484a0bdc17b0e061bfc5f7417b977e2eda07ac16b02da044c6f940f382d605b40898df302e205ac0b6828101e603d407e80f713161e84560821b08ca05ec15386510c12085419987de8c130a9c07980f501fa03dc0b6817102d6262c2fc86710cde2ab403f8ab900be36ca153c16b02da03cc07a80fd01ee05bc50b85e106ce0a9c3bb86d10bf61b4c0678abd156202e46f042a7854e1a5c0bd816d01e603d407e817102d603dc4c587a11582119410d878102de285c140893302c20dbc2f482150e3e0ccc3a58ac50aea0c1c3988eb91222244c2fe88af0f7e390427f850905720abc3ed42a782f605b407980f501fa05c40b580f713161e84560846504361e040b78a17050217bc1ba836f0bd21d343048ac50e3a08542ba830706660a9c75c850b0bf61bcc56142a782d605bc0b68a170bde0584425880d122a0abc15e875d15622b0c35b82a68c1317a41b7874d0bc20d9c0edc71d0ee905ee07980f501fa05b40b580f70bc20d9c2cd859f157a0854395816d01e603d407b80fd02d6167455c859f0cde085207ac17102d617cc1bc81db134e03d42328463177218245d640f581e6287c0b581db02e2269c07a800f175a00343948b6a81eb03cc50f817b1646142c0b0816b02da076c55985770e4e18ac10a859f115e235c07a8171134e24cc5dc879b0ca613d2315c0f3143e05ec591850b057a1c9c0b5816d03b62acc07a8577050224cc2f0816106de17cc2f4837906ce212445788f712222264348877717721adc36f86970e9a324c45e862b228122660b581db01e6287c0b889a70bde17cc2fc888d801e0edc5d6484981e605ac0ed859b0b3a2ed45d8875b8cde17841b3872b8da21dda26cc5fb0eed05ee393816b03b603cc0b6875b09b205ec2cd859f176a20b410a472782d6076c0b685f306f21e043bd8bb9042a1c9c34a44d982d6076c0b68ab301e6287c2f783750a0a13fc2848bb3176a2eb441682150e56498426c88490dea) (ReplayFast.packedGroup 6 0x2c842d0813d143e142c3bf80f30c52058439741c9823a03d407d813d143e0af4499837506f206f4968879b031e212441380b5047209fa0ccc17102da047407a81db01e226442d0813d143e0af4285877f01e618a42f0816b02c20d9c16682dd1592066445488af10f224441828adb04260ad458b863f0392324c57486f90dfa203410a833b0eea19ac5764305859a05b4314837506de190464988b124722bfa15ac17102da26442f785f3006e0fe40078381162a185c1dc41c9859a18a40b686430c7e2ba43998c928333047407a81db01e205b416e8ac902e2264409e8a1f057a1dfc079816b08be11642318b1716322c54321861715b606641098215067e072415a42dd81ea0474078816d02e226440068a1e859b05b42ba8573192618fc58b42b582e205b44c8862902c2173422f8b170c8618fc5748c930f7e244c39941db81ea047450f817102d604fe4d3813f103907261b785e90df21d24942413f81ea047450f813f02d605c44d385ef0be622320ccc5f306f219a4349413f82d605c44d38a1f001e18445d6413d823a03d42f7817102d605bc09e80f101ee269c51a8bbb039204fc1668724827f072408e80f5027a03c40b580f7177615dc079862902da17cc1bc86971bba2c3429e82151926167c94283130e6a241c48a813f06ae49843af86150ca21a4a09fc697027a03d408e80f701e205ac5dd853d19260c4c2bb80f30c521cd448788d3120e24540b68ddd161a0854942859f039205c44d385ef06ea06641aa875d0d6e1bd430a813f0cfe2ee20ccc697027a03d408e80f701e205ac5dd853d19260c4c2bb80f30c521cd4489816d1bba2c3410a877b039205843df8199067221220ccc77b02d605bc51a8171134e17bc1ba816106f20d9c00787bf175a0cf430c8b870dea06642ff82008393047407a813d01e205ac07b816f146a05c440e89a6827f11942318bb90c262eb209ec11d01ea04fc554813d06ea17bc0c2c5fb0ded05ee383896e827f05ac0b68b2301fa2b0a09ec11d0bde0dd455486f2823b05bc0b6811d145205c44cd800d15a6003c59885ef0be618441db413b871a3a6208fc5ff0ee9047607a811d01de05ac0b889b1147e04ec09e811f01e618a416e813f25ba278c45e800f178e243c469832f17220cb45d2800d16e64b4430b8877160904fe07a811d147e03bc09d813d023e14d436a850b02d605b41998215065e2e440b889b1060a03cc31485e102c217cc09f8b0508ca05ec5be8645179a00d42c0818511ae1f0c43d88af01260fdc215805707762f4c339844a830b05c40b589b108ca19fa0bdc4650066071c8fb88cf0cfd04fe0b58171136205b431f8641179a015401a8d7c827b05c40b580f5023a03bc4d880f302da1e043be8b0517da18fc3208bcd00aa00d46ac413b82e205ac07a811d01de26c407985e102da0d9c109820d04362df45c88b050c8204ec33581da827705c40b580f5023a03bc4d8821b160a03cc0b6821316fa19044f1871b02f63a0a08fc16b01ea04740778305147e05840b6836f0bd2047c2e285cb09fe1414285850917c22f7436a8bc7105a225c10a87bf0c6e1be495686a50e91047e0b580f5023a03bc51f80f30c5205b408f82af057a0ad45d286d517321b2410a813b13c64b7495688bd1222241c48a813d0b4a2f8436789f30eae2c1209ec17102d603d408e80ef1362058445784650eba2c1435b89f282770dbc2f486a70e3e1d2208fc17102d603d408e80ef13620c1451f80f30c5205840b6879f0f7e480c40c887911a6244c8e0800f0276003408f813d101a4b742c08b3b0c7e0adc582413d81ea0474077816b16e62f1c0b889b1060a03cc31485f306f2170c09e867b160a185c349813f13c61ccc0bd86690cd62f545e9413f82e205ac07a811d01de26c41828a3f01e618a40b686410c7e2df45e6803303921f746b583f8827b015c0b580f5023a03bc2f085f30ca210cc2268bd2823f058408e8305240604ec3df89130f3e234c3d3817102d603d407789b101e618a42f0816d06ce047c04985c3006600d45be8b3b0c8a190c4f18b050e661ca437c817b0ca21dd209dc17102d603d408e80ef13620c14079862902da117c2328b3b160a190c5be803324e9047e3cf880d0f4e047c049411d82de29e409f86d50a161dfc09d830b02e227a40b58bb701ea058408e8d03027a0cec19b8c91109200340078c0d19ea1844968411d82d62edc07a85e102da17cc1bc8367023a0cfc19d8215192219ac26c8692823b05bc53c813f0daa142c09d811d061605c44f480f302c2061210bc5830e6906163bf862911a21b8c68388f90c821efc1098c5e827f04ec08e830b02e227a40b78a7901ea03cc31485ef06ea058447a813f1ac20adc1878d02827f03d447a813b023a0c2c0b889e902de29e40b58bb701e618a40b0816d1bba2c3410a877b1606340c10d813d0f7e172c282891319fe1cd43528d0682770474185817113d205bc53c816b176e03d4079862902c205b41ae82af057a0ad442486d519921b2410a85ad02761a9c35489e319fe160c28280a50e6a1e344888033006a22bc62f8b3b08ca190c681413b82de29e415e86d5055e21242f7927a823b05bc53c85ef0d2e047415782bd109249ec36a411d81e60dbc2f486970276341c3a4817113d2061462f803304260c2c0b78a7902d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3e40604b2584961aaa591c24f015d2c8616f861f0cd920fe2e5883e963f33cc9024b1d874e4a8258dc3a7093a0e2240ec4d510392b0e1d3849b15852c661d3849d15852c5e1d3839a961b0e9c95f4b058bb217942224b0384a2129405792bd07152bfe30e90ae95db0e9c3ab4ae989aa0e7a3d1c4d50f451eae26a87ab25812b6e24d849d1f2d2b4e211875695930d340ad47978f2e4b0242bce9310ad2b0e1c49123156713541ce4ab1893a3c523c6d1310f192abe28684be882b105417e4aa987ca4922429c62110a5205e31288168e6b1cd479c4a8b8a1a131a53cc3df0b62159a456c1a10301200e96083a723111cbe17c82448d93058c364463d830618f445688028c770a5c91546318c761cbc3184a3fa2de120a51ac3a724b528a6434839c943f22e438c440986820bea1ffc3ff081127ce4c88128913327cc44c8aaf01ee2e6244cc0fd113127ce57f8cc901e22e524f4c3190259278e389831b0e9126c679c89a78c4a3d024cdc5d90bb6131a4c8c5e50bd6131a4b7c85d071125962da815892033c9c2138f2a91f30b0c07348f5891e124c2c284c691b3485c40248d18b121d1245ec4470b6216dc24941d783ae073c17d48b1a53a0e2244bc293048122360139140910b0b44121487b874e0e22424c4d318310f162fb88bf11fa45f41c583c5000520fe4038180905b16142c683e0903b203c444890a901f009c001480d849a3b123e3c43707fe0f7a3e2c7ad10be0e723e1c4e1091d1ea68de865308461e8e291919a8f3f219c3c6d17f0f0f0e7c3adc4231b2a0f8a3abd1bb07111ca61d3922e8c67156c7c284c599d20f8a261c4c50bc6130a317c63b0c5e18c61c5885d10b222ec4598631030518be319862f03061ca4351463b82e6457445f9249116622ec351863b03051cd63138f468e670f0c1e38e968e5f18cc31781831d921ca645988048e4f14dc313917c8e4b0e9c0d3925a8813102417e471b85be14ec8c047039e8e187c79f46fd87be0f8c37dc3e50a46463237bc52307ca0f8236ac1670e051b263bd92568d5705dc90c46a982ee320a155c77b05551a9e3c0872e856f05a415b469982d21c9a140c167050119ee0bb88848ce30094697466d82e6455a31bc16324190c2e2c6830a8c33059c90f460b88aa38622e9c1771c0117360138d1e8b9705cc3cd4575804a35d22b6c77f0f5115ae189878c8127086c049413b841e04ea29fc403107d14f63be87a281e7142c079453588ca1ca2294c02724f9112e2c188bc81eb0d1c07a4433869238c2029c32300a510ae28b8e1487f30d4467543f788f249b21aec2cf24d10d5e1a38964809b1644026435589360c3e74f84d31ad90c2e25f85eb08410c1e2c7874a860b10c40f789008127119404987c50e510b762b685d90ad50b3624f917c856b136c1ce42158f2a203a0edc2970481072628386e0833316243a4413f845a182c6d5413d841e19f209dc6590cf904761b9836d1b8d03d638a85b30ee903ce15e86e0812305ac0b680f5027e085408e809101fa03dc09d80f30b3a2ae42cd875b157904ee37c8b0c81e703d408e809101ee03f40b5816d01e604fc10a832d15620cbc3558aac81e705ac0b680f5027a047404880f702de03f450b82bd0a1605c44c5877f01e618a40b0819903922df4181813b0aea15cc5628ab70c7e0adc560413b922618a40b5816102da175c399813b158907260b6817102d6262c0b081c90bae117c2328ab70c862b020e4c16b02da076a0ccc13d01ea047404880f702d605bc0b680fd142e0af40b8898b0efe03cc0b081c916fa06640edc5750ae62b143228ab6833303d40b6816b023a024407e8161027a1dfc07b8171131605bc50b82bd03922df428580f30c52066456286410e5e2b020e4c30304261efa0ccc13d01ea047404880f702d605bc0b680fd142e0af4285817113161dfc079862902c20c1c39987bf1222086c10988af15822df422f8643156d04fe09e80f5023a024407b816b02de05b407e8a17057a142c0b8898b0efe03cc31481610e0e167c199813f158a15d418387331222244c45787bf08be11941098ab71582190c5be413f81220ccc08e813d01ea03dc0b5816f02da03f450b82bd02e2262c3bf80f30c52058409f8573156e18fc3228ac116fa0c0c15b413f81e603d408e809101ee03f409d83330b3e1c1c09e816b02de05b450b850b01fe1dfc49981611096245444f875f0eba1adc35c8abd027e11ec29f8625228104fe2f785e109d504ee0b6817102d6262c22f8465156e18fc5604091823a03d40b8816b143e0244078813e812303cc0cc8ddd01ea047450f893302e205ac0b68991156603ec0078b15012215cc2b88529162e38cc09d8b1a8123047407a816b02da2acc0b88991143e03cc0cc8ddd161a085419f85a10d2e04f415e850b0efe058404881c911ee23e445787bf08be119458b8b210c8618fc57441c9857a142c371409182da05c44c880f5023a287c0078b15001a2b240b58ab301e606646ee8b0d042a0cfc2d0813d0a161dfc31481610436084c106809116422b6c576884b115e185c320882f1222324c45881c8833305c40b6811d01ea076c0788991143e06642b9857116360034564816d162e05c44c8800f056a184458a42b582e205b44c885ef0be6003c8ee8b14833305c40b6811d01ea076c07889910332) (ReplayFast.packedGroup 6 0xb240654beb821e0d24122469b80f22fac03e430d86024c4a129c4790d2505de0b98177061a1a6c1299202906f20dc490531385661ffa6b9c293033d006e3d681a71ae6006a988c237104644c415a530f8d661ab428d82cb0de9131626283e0955f16142448aaea61b161428685af05f94c2e01083e907ad4c2623a8646a60f1bbc28f80d1019a0d2414f53059bce486c1f15303857e0b14357530184963dda97fc2df20c1214e4298916991b32341c351eba12e07bc8285135a26e3eea0d4c175003a44d205ed1eb09aa09dc5ad87d9235620a405e80c104760cc40d492fd874e35c20d4c49d093609dc11b823b060206540bc8dc303514bee0d0818ca3d747ac13b84d5071d4be6027896aa3d7135413b80ff16b61f6441480c1047604cc168900d022e148c5a8c3a716a10e3e1d381a7071d394611b824b1e2933d60b98cf48557169415546a782d21a9a34cc7810d310ade3c082b68c6f1dec31b456b8efa15aa09dc457027537de3108e508357237c6fb41a9835606a48f552f78a46045a978c61d21712e1e0118f3c81ff2e1c97880ff25eb180c85f52f384963e42978c0ff01fa415a977c31705e54bb639b8716a5d7046c3e680ac9927187479f437d80463cc207fc5fd0bf603f45c3905e81fb135413b80fd06fa03fc07d8c9281fb09dc26a8177234219ec07e88249aaf05dc6ab4cff9112217467f52e98e6e1932973cad3226d4b9685485fb21414b8e32386630e2d0a9e89b8423093a0a9a970c4d3208d4b7e30190a8a5bb415c967c5fb20bd4b1606a80cea58317e47c852bd9f2a18747c94d0587ca34128c4c72123114ace1b282f2a56317ec7cc52ad84e2067a955c88910ba126c67f5189838219321e4c4d507920f341e7929a879305dc89c83c90cf522b612388ac81fb1f5407e80c0970f135413d918906fa03fc07d8b87223d0df626a837d090d4a862fe90a0a53b091c8b2528590720b8a93ec65b0d8549ee0b28167015928fe2698a3f22bd49e62fc9020817b058c0b380bca4b314dc92c526d8bfa42fa934c5fb20ad498e2fc90a0a4c318047bb525b8bf63e4292cd29d18f5495e2698482a493148c329523d87060e5c1e95239804e14e433d40f98faa03e25cbc4d3172d48be2ff8f988dcb1b943564c1184f630424b7cdf912dd48b60ba92279f2217f47bb521f8bfa3f9290cc4d50a6e109c8cd437b884e0dea90bc7370c8d1c263a88708a42745645ae520d8a72489a903d16d1e4947ce0108ee49d633ac436f51e78b721dba8eec7371bba1c6494783651171470e0ba8fd4a37718947f451998c4a421a8cac6271fdd3ace39b8eb2a3231894858518b86a21dda759c6b30d5e20b4759518989ae09ec0bb91a10cf61f5466180c101fa447a74bc6231d2d46068f391869c131cdc7048ddca26f12741ef83e307ca148c89b516f8e6e1aca8b1c27922d944d689a916ca2af12747c65137a316302288dc0d7017d3bce1f48ef2a21b0b7c966916f22bd4426830862320b53ffe7ff8bbaa20f42dc31190b09e97009c0118f4aa017427c31390b69fff05dc3cd4ffda156188c8524fc59f8a189c312911a9f8b44243119106904b05dc4124f2b85be4322793c54d07c13b8e24d8fc49d8f126c8be48b18a7622c238dc24f0e353afe3118fee9d733ae431386231ff93ae67ff862520153ace28b84be9d4b18748864e998dca3864357858f097d236646c8b9a9a07008c09a8d0323411b6e36d86b09a4f1b6c6934e97a2ba3a4e47386de9d1b00847714e7f804a3cc2720c61f219d38c68e2814505ee248270cc6e50d61385612792b29c131c5c6f4c3470eed37962c984209bc71acc3568de1859649da5c8c1751721373e16f90489b9b1c841a94dc785a208ea6cac1752325355e13b8d56904b09dc4124d75849e1aaa20ac40f082935b631288be9ad7035c0574d65804e41fa6adcd5b214532463108c909ac730340c14d618ac2194a42bc8570715356e31290c29ab305cc8a04d2f8c4a17da68fc56107c1113e311844e9a0f18847c64d059b2a0f82681c7e50211340626b8c1899ff0e2c37b848499f3187482d4cf784f61b7a67ac1c3194d33ae24f848499a3009c2148e011ac5332626a8ba2879713542fb886722fe2ba424383cb228132f6425887d0869324e5c3823a992318748524c838efa1dfc34f4c8182ca059c0554c7f8176042262fd1371565317643a917a981b1ee44034bef893612947c74bed84963e325d8c13517612fae2df815a97d3007c80d4be1884639fa5eec7630e3d23fe00f817304a223fa5eac3f123292f4e00f8002979b070c430479782ee1e5a410d16504721f244104b6b893a2daa5e3c24d04963e5a5dfc01f0f352ef682c81c31dd501ae3dd806a9777209c11c4bb989b609ec9444bb7834e2ed68e18b9a976712545764bb189b603025d7c81322412eb630e91408c5f1294128862e974b15841f14b9b849606025ccc24b04ee2e560d391c3030105f630f817c9723380445f478d89a61e323cfc4d304f21e7c0ca4b31966242523cfc79f10251e8e21187a28f1b3b14411878d104d2e1e6e7882296e742e430e90ba96d7126c7de4b5d848e06025adc86911121e1a5acc279071d2d4626a919915652d0e06a80ae967718748434631893609343184b0d81ae2c32598c61d212d22c624d88b086fb22041be87d301f3)) (q (ReplayFast.packedGroup 6 0x78a399c0010e65230600088c0983300048a04671800219c25f1c0011add2e26000917c961b00045f14969800245224b3c001198d256e0008c18889f00042274955800245321b8c00106e1253e0008d6892930004690478f80021e3a3c5c0010f15251e000914a928b00048d048bf800222fa4a1c00122b922d600088b49283000489645f7800217da45bc001116d000e0008002927f000489c479380021e4a49ec431073d24ee0008d0292670e9c49a49278002329a1dcc5f908990e661c085e102d605b41b785f30bd20de41b3805103be076420c864507720f6c048811105f20bcc0c582410e2e19bc1cc43b986de0de402881df0c8a17a42f98381083207641f283b907c603b40c586b30c87125449743b982e205ac03d837906de01440ec818703be190c2f983810bde1cac49983b9074e249c6d149398026260a49bc3e51269249e0b8816b124d24d60008e32926717bc1ba85f30bf60ec470e493180f21104100492b812217bc2f0816b06de17cc1b3892a8f3700043cd492f8002464a496c37506de0de41b38dd916323712495c12905f1249e5c4892713aa019c4d4492782e205ac62d47e18bc205c40b585f300f201ec0fd84448e03148c168809083970bcc048417599ae1b820b9c00110ba216447e8829116617dc11c87010d4500060e5817524d205cc916800102ea072c828849d20be1b0626992fc82e705d40b981cb001240c20e5c9490fc21b0474581ca8d831b049168001124e24ac24e849f00124262495c5fd00120ecc84983a712b524a612b8240924f000423d9334924717941db47e192920a4c90f800109aa1f82422c5fd21791f864a48293050a48b4000847b01c61f823e9c8810fa6446a3f0c0d712691d6647487d722351b6e18d82428d8305cc9a241cb82e605d49a29030800305d40e5800120ad0aa612f86b082ef398412140019292072c000824302ee0aa235ed34301cd18d6943839c8553470c0ba894902e640c412f905d1eee091c0048b0d20a105de0e58175129205cc81880010486097c82e8f77001241440bb84c9055105de4a49341091e12540ba8173039640c4000824304ae096c122828f23aa06d412f905d1eee091c002800903163bac82888f50a2e145430d83a7045e4afc4a38926800305d40b981cb2062252400084c902ee090412f905d1eee002482882a99a4a448c58e4177839605d400084c90bf6417c0b99031129209c411e800920a20e9c6928f7710be21948a188e707122c7436084950db64172000c1cb02ee470c4a493410552090400080cd26860a1c074400182ea072c0b9903102ee470c9a0894905523ddc0049051000a3bac120848f092a17ec24983570b0a148c82f82d1000204cc0619319201e27a4084811b0fc224a44a2894122861ae41c489430026183c49f42a992924d042478493047a034c2da810d068a3a2499941778bf625249a082a90992123c249817502e6072c818905f06ae05dc12b825f047a1d6435e42a982ea05cc0e5903112924d0431a86b702ee095c12f823d0552124c247835712aa1d6628b86f2855305d40e5894902e640c40bb8f77047a097c12b86b701664d046d380e50552035c49889390d7624f2154c3470bf24d220bbc6b7016605d40b981cb206238a47168949268209041a082a506e60dac15482c505860b040c68f77000a077c06b85f9125e24e4495934920b6080449e8759125a082c32b8177126e190449d463582ea4b3c0e5c5fd2682072c75a42218b66124a0e5d34f035a2524110821d1ae6089c1b28933268e072c42286030316090c00483b30c6a25a493f8079124518d603e892284434d3c0d6836d06ca25244ac818d0c02180c9a48967044208bc6b990bb129e25a4236863492d3124c248850d0b6e13ca31ac9330b62111431983db03324a5431a90b892cf4d3c0d68601001200144a4893312ce07d403c807d033e08c42df9293262e15742624967908a0ecc491cf3d12463c024aac96712aa1aec4b453558e8e1d342a3858f09214d3e9a789490482090c499934706820bec18b818d269e25249a9c19b04814d3e49993471292096c17d828d048a0d0c9a753518c0211329a7c189033d4d3637a92770a2e123a330c4310cc14d2e3a38963263a1d2a9a4c777117216e42495347929205cc142824104ae4d162fe903e908b25244228285059209029a1c5130a32123a75ac173207d21164a4934305263ad4422848ea68725241208e8922ce123a9a0c175267f415498ac5fd215924d698a8934a67b143c1d7533b8456028299cc469076d4cde286858f05f905661a480d102b147c62d4877b043619548f853358012130a999c0d102b545ce11e9172a6631c443b9441b88ce106420d85930c914cbe1de8573265b213445085428fbf19543ef532b844219d214ec24305394ca62398418a64f089c0ec532588fa1502991c34105494c860108d7aa63f0c7c4af531d896e124298cc14701924c642494409857e102294fc49f253e459298dc7371bba1c642d985850ac91c6e24f871a96b3134c5ac5319821a055a98bc28d0526056a98ac60309e149362c383db0ad10a2612b8289048141e62c3856892b3097c0c64957850a4c5412046bd92ae1ae435e8958a0df091492682429d7b3af4834906f093e3dea75ed0791d7a3df283cc4a5093a41e298ac2872627) (q (ReplayFast.packedGroup 6 0x46926e2c36f06ce02446db82f894f7393474191491af906a67268a7b05a231fc0b5816d021e06a47158df305a2453412282950122090c12380ed06ea0dbc1bc83671b8a39d46be4e91826a3a444a34e7580b217bc2f084f3091e125461d41a9835218261d3860883530b44048816b02da043c2f085e90ad2091413882d1012203b44a387e3031e05c40b5837906ce457410080791afa368c0d48e74a2bb0b4404880ed0a4637641ba836f06f20d9c1ef84411be637146be8da3023604d4081514d812217840b5816d0bd2043c2b3514b89aa367a63fc36f06ce0bd40b5816d021e31fa8a4ce5507d2189c4aa4c7f86de0d9c17a8e47012203b42918dd902e205ac7418df305be24ec6d1807b0f36108c4a388270fc608ec63f893e80771edc01d4e23890a0e6c24a8e22a28306844ac513f917622fa89ec03d0f6e251a571c03715c544b62ae8db69d6b13242474dd980b23762747c0210f352e2e01086211715365e3108fc499a745649024bcba4420652304c0290bde17cc003860894cf12749644a47834e060240ac815224127ae5788192938310b445ec6252419016602c8d7d0bde17cc5334059917a02441b783671b6e0bcc91a816b02de016406582710052171c4e0837506de0de41b391d51c22069c66a49c1917a02440b5816d06de0d9c4e092351795270600485f30bde05ac0b68059117a04441d8836f01220d9c17989d90bc20dd40b885e906f205bc0668e8f09d61244263800512b210640de89eb0bf2334c100844500f227046d149b3a3520652498cbf91366003c52341cb97fa30840338b7680b322f404881cb02d605bc065823d019a3a3c1b385ef0bc205b41b7811105f20f8449884eb09220e4c2f783750be617a426385f90dea4cf489680590052108439b86ae926322f41f189310bc217cc2264bcb82220bca498c8bd012205c40b5816d06de0de41b3807900f61104100923502224b5a45ec17102d60de41b381cb246a22f44988da31796072c75a8d97117a156c2ae836706de0be4122827101da05c40b5816f0f3628a449f881322420654033805f002625ca75ac1cb246a38aa6cbc16b02de44f261dd1650f921e2a5e5c16f02d6072c6cb84c9019e0a5c72e84d31cf92bc63cd881293fb148c6cf49d79332272c01c89fc938305c40b5816d1382275c5e58c3b00662bc25e5c05b00be2f2a45ec1cb0bc205ac0b685e9117a159491285629c6b45e44a14d9781da148c6cf8e5c917b39544ec81cb246a03b4291816b0be60de41b3816f1c6a22f40ff8da31d6a365c89ec4c901993ad60b8816d07ca270402a8d7c9c6b0d9c1ba836f039648d41bc91d502d605bc06680cb099209c471a4baf8f362eba71ac17102d601e475a807a9c2f44c445b41cb8396391a6cfce97090d318e8c387e3128d2ca626483a114512b766cf8e34926324c403d47a1833a01e20e5ce170f4213240e580ed225a28a24f5c05902e205b456e8b2913d600cc6314d538f36354a712c9d900a9385e119836f06ce02441798db782d605b40884c07980e208a46cc24b11b136762fd83b697ff132451441cba27a072c5ff4d97885224248a383d297ff2ffc119837502d60d9c0b787a10196139c14f41cb97fe08cc0b5836f06ce05bc06580cd04e2132400480071b2e36744138db70395374e1c984909b6f03b43cd4d9d846e08ec16880910ab636741258dd305be36da6cec37506de0de41b38e2505be37b26cbc7e109de000c3cd8869104e08dc6cb8d9d0496242470b4d9d921237226cbcd970496367289ecbff046638ca89cc06d2392064a6e3c1a7107d28d624d8a348cf719ec3cd8523104e371c0484eaf8c4a21b6213886c99ab33543c74bff97fe05ac0b780cb0dae033274bc003111128a60018a289d1f05ac0b791389b073a9c6e48c951d1d27060b8816b1b063a5c7578039134a019c4e04eaf82e205ac0b6898f00ce262a74bc16b02da00dc02e80351555360e4e480351d2d27260b8816d139200e44ca4cd386ea0dbc1bc8367074e360a5e2cbc519a602dc5ce4bc5817202d45e24e9d89aa136c7574ca189b639f2501c5e10be6111c0b8816b06f20d9c1018ea317a2280c02d8ca09b3344f46cc4e6589b624fa4ecc9d90bfa39926d9d1311d3a17f46d94e9d921217f474e513d929e365a6cfc4291b3d44e614b80caa25b0e9c7264ea3885210c47514ec7816e24fa75ac1e523f93a5e0b5816d15e6016c55c4e618736000c4344e1d90de251a4ecc9d90bf239924ecce1d0bc20dd40b8836f0be60de41b3844504022a2473081d51caa39d48ea8da31afa109c0f7808513b139861bc8e1d06de00140ef4e2d8bc20dbc2f483671c5938ce0b5816d06de0d9c92992989c5b0be42b480909c3b0dbc1bc81d9000e0de41b78a7b03b13806214839a9b4f17842f4856912550a6e14d84ea9adf1e6c4034d6d9b92009c6db4c95894a24ba3ccc861094a1e62000c00119291c36000870c90a7000442948498002212240bc001102d0f1600083c497a700045e94d6980023a5a5dfc001177d34be000913e8e4f0004393488d80022232680c0011a0134860008d6c9a0700047634bad80022eb25eac00117a9335e0008d2e99a3000466843cb80020f2a663c0012279329e00091da98bf00047004c5b8002317a407c001101d2076000881c859b000416641e38002) (ReplayFast.packedGroup 6 0x9120b7c04b1c1505b60a791a282d70e2c09bd1431169041e29c895481db051c67d8091819a021e16180e8807b18944b44037807a001c01b4059981a00fa01bc0910f36209c043816b02da01641688037244a02446ec8e47223e209473e86031c550166043816b02da043a01bc03700b20244001887507ca03b429186431ca90166043912d1cba376426a809113fa03b201bc1071b4635f4083808700b217bc2f0836f06f205c489684ed006e0764004803c806f02446ec813702de0174763803682e301642f785e10be62764223813703c23a8c02e816f0bfe13ca0b7cdd9026e05bc05b817102da275a0b7c17102de07141ea8358820f041c0b8816b03f6108c03f81e51afa27640b8816f026e0fb46ec80910f36204c3f080b5224238aa0fdc9d902e205bc6be813703f60fb201bc1c5006e45220fdcdd901223b1a0f0c16d13f6272401b803515c1041e6ec80871512108c896810709aa3972083c091127d03b66db80868123021c0b5816d01da0442043c087012238b207dd255161502460838e7d1bb237cc01e8007010e0dbc1b384db01f61e6c49f842305f20244291927103c207ec0438e8283f7021c2f4836f0e961e6c0fd83ef1b9507ee2f08367020e021c3b985ef00b213cc0b6811b18c62d5c37f8b5483c3364c1f78d8c81f700f400380fa810f021c6f9410180062d6a043c1070bde01642f084f3010e04049548dd9007a05c400384ef02d63a740f0893e820300f400384ef020e040408385ef00b217842798dd903f604d401e8171000e13bc0b584db127e26bc3958b8e83f7376401e8087000e13bc08385ef00b217842798db509b6000c9548b5b1b61021e01e8007010d04e63108c18810f041c6ec817102d613bc0438e071bf6136c49f879b0f1e108c2148427102644c46cd8e050b8e07ec03f41019b2236d46e8811b0201021e01e808709de1e3c08383750972125409c86090fc219ea304cd910c123b0a33dcdd909b636ca09cc03d010e0dd425c8d7d1cf2041c02c84ef1bb21e3c89889470fc61e6c4098375092a182426d80c70b8e2b7409c827d12123662304c03d1ba223fc0048e208b8f37640b8816b06f20d9c063842300fe07941008ddb0bf238da043c08709df03ec6f94375820e17bc02c85e109e613bc24589f7010f041c3c79131010e39f46ec817102d6031c0f0c42300f5021e0838dd91d3a021c6cd8db1103a36ba043c9f70f1e44c408385ef00b21784279837502e205ac1b38a030c0224fc48482a5010e078475444ef820e17bc02c85e109e617a490544cfa5721c5a20bcc911ab50e66004826e83731c4c12241299c2e2ba2083c5ff06ce180c1bc8107040206e2083c03d000e13bc6d18d7d1be6041c080403d825205ac0b6811101da148c6ec914b025200f48968e5c825304a472683a7099d04a66f98e4d0c1203ee00f8d7c807b105c07681291ada105c07681291c9a17a42f9803d083200142f783990d2e131c1f28dd902d605bc25280d716062a5c51d80fb1bd9105e7268399007a0f94397439982d605b420b85c7244a0e6473c45c79caa105c09480ed0a4600f41f285c70c870f5c3138e828b8f105c09480ed1c390e662f4841702d605b408785ef06de0d9c71982f5097e0e6220bc5e90be600f420c8da70b8e125473c83998be617a401e84171c9a0e642f783750e6e1ab43248af90c0e1bd22e3ce4d13ee00f41f2892e899f393449b803c825300f42f785e102d617cc2f481290831128e30e85f68943132449f43ef8c3e17da1f6c1c506b200d41eac03912ed0d660b8816d02de071450c803712e104066ec89450fca040201ec03d1c99041e08d8dc0807b041c01e8d1f1be6295c00f803d07be108c109c00310d22c5a0b0c4d5127d00f62e3803d06b2041c37c8dd90bde05842f4821307d20fc41f683ef1abe37ec6e48ea113b204dc9748003098e3a9c44491a7094a3a6c2418c090b4e133c9964213807a041c6ec89d9038a04dc05b80b51be605ac0b69253244a397433d8e46826f04dc4d241c582da05bc511817102de2964019897e8273007c6ec8dc91b5e046c080c13502021c04748413782e205ac0b68137156e00cc4d5413782e205ac0b68039006e262a01ec5c7020e276432192e913b2376400f878b0f6a2f4c43a816b02c205b40b78d5d1caa370473683e902362f543108adf156e00f451184a109460f5410981c5027204dc22c924a8c8727642e3801f0c860fa473c872f992a3702321c5ef0bd2131c00f817102da37247538d83023612945718996820f31fc083864301d605c40b6836f06ce35f417c80551256001412181c101da38441238cc68c87393402c86431be644b44968e5c8c87041c2e3c17102da38946be41a98a6e2552083c029020e06a472a8e4d07d2171c3218523020e395472683e91d06189c01485c712a9190e3218490835339542e38e831cba14dc53d41079bb205ac0b68107225a3974088852301da452a083cc7f16722a242118dc501da041c6ec836f06ce0be4122893f052a3282083c1a91be6007c4a387e31b8a148c0838dbd177e204c59c872f1cb206e2397cc7f06de0d9c138872e967337cc0d48dd906de0d9c17c8da30122148c49d4aab89ae367a4d2c17102d605b45bf8aab006a26924fdc17102da27ec6378033167145260b6816f143200d452c4e75874e)))) (q (q (ReplayFast.packedGroup 6 0x27e193832506422b640b2831b18820bfc1b6853114aa0ec427b851b0a1e038c6288c4b0efe0af4050809f0052049c3f6857f0fe611743f88b7b00e201cc61c8c47065e18cc2d1835f189e175c105845317ee311430b863f1d810ec61b683b091f303bc07b8b7b0b6a313244cc599188216ec2d78b7b1132050e19881428a630dac296c51d01d1117e193832506422b6418d8c4106d60bfc1b685e30b261cfc2c78589189a03dc3fc91c108be0ec605080070761117e56c8c450dc6310462680f71892059402a89c3006a117c0748a551da23b646b38505109a14b42988ed724123b523fcc1230dc703a405140e38a2a147405140a9864a0c8406c80a9188e0c6c6208331064e2b64077877f02ca0bfc1b6856f0afa15dc6248c4d0b6212f417d8c4b0a32145452a8c43016e0af40a089610ffe003c00989c317ee027c03a8c39041e04fc62740d9864a0c6c1908c4106620c9c56c80ef06c2177406c85810aee3114626847308e2119c4e18c4f188e01740a187f911a613d4328865518aa1c3c3ba40d988a20c9418d832118820c9c56c80ef0efe05941b587210fee03644b0884b0a0e13f42858c431896295423780e513fe311206cc4510bca310419880ef0efe05940a180d92382213428384fd1886312c1b78477188e01744e140d998820cc40778143028211443fb84950efe0bfc0928123003a038c3cd8a5511be142c06c89f711ee1a8c37147f7988203bc3bf816505fe3124281884d0bae470417b812301c6028a054c32506360c846208331064e2b64077836d0fee02a43f48961156d150e383875f085a150a3fbc321064a1fdc625832715b215f447c850d189102a619083250fee312c18d8c4106620c9c56c80ef0efe0dac17f812301523124051850301ca038c0598a591462270a054c321064a1fdc625831b18820cc41938ad901de1dfc1b5858f097a143401b8c4d0b723154054850b14aa039405984e514f502a6192831b064231043838331064e2b64077816505fe0db405487010ebe31143288655189e18fc34847f7864a0c6c1908c4106620c9c56c80ef0efe059417f836d09fa2adc3fb896123822a5c092884b0052116456dc0a113852a5e1908325064e2b642be8c4911f2145454b48f9864a0c841938ad90aee31342b788f905f52ade0a1805700ba027c4e14a97872e310a054c1651232247c8e087fb115e04940a184590052015c05448f9864a0c6c1908c4106620c9c56c80ef0b5e16cc6258c5509fa1ae454b91c7123e1fec0a080b3017602dc61f88f914a92a5e192831b06420c9c56c877f02ca0db43288655189e1a4431f8c450b02114c425861912c2038c52a4a7b828225843bf8165097e29ec425850b151303a452a4a7b88aa114c621838d18891bce35286f293ff02cc192831b0642310419881410fee470417b89610bd611442f2832715b2059417f8581024a00d44e1847908ee11b46278c43188e1e04305884b1896141c2848c5114aa1a944ff84e70981296e07780f716f631342da815c94b30bfc3fb91c1024a00a41928321092a028c1b5836d01d217ac05040e398820cc4077836b028202cc0714a5788b621348e08125005200d4054c09d1385028e0518a55014a3122051c0a90146296a524c243053d28c60b1845900ba288e2d5880887ef17ac2f1804902de10841fb8648943317040ad4a0388e605ba4ffc51f059e1bca4fec6bf0eb927ee4fd89fd149a02ec52449fd816a02dc60149fb96e228c405c8b6893ef059c28588ae93a31e0468546c78d8e16e44e849eb868e4cc24ecc3390eb9275e2338bc093a338ec93b49cf862a0d0c16149cd9c2e3a7a4e5c27d09b602fa4e4c46d2675271e21881ef2271271628d846905f526be13d9200935727fc0a249a584ee09e47b2497f9fb6134c7ec4977874e006a49bc1a713d505660ac815c8a97152c1f0492da0fa427416f901a92572fbc84888f3893e3e2a46dcadb2131226e7d8824b21c52206440824b04a243a2440cfbd049a3e72423c31705e6208e1b281d88e5f1cbc80647e18ca21d7a397cee50386408a380c59d08a64cba334c6690e2d1bfe85183e9212919ee04f86438c8601cc03a8b788c872e040388c3c8c67083c6bb462b89ee176c2f58167099218ac05180a5189a31046248c4f0b3603dc28b87810bae1fcc09280290c6518ae27b85eb0c5631e433d8781013e028401488e50b4e168c5c1807318e518ae27b85eb02ce166c32188db0bae00a43f980a10ffa18ac4e246438f02318407b81151b7118ce0b380a10c66190c33d85770b361bfc3bf884d23821c040518c430e57003c4e147018ada02cc05b812301d6056c5be46ff98d6003c4e8467b98ce003c4e646438c8631a423289c68c87003c23089ce8c67319400789ca8c130b240714087819a034c28c80868beb051c06645f38b6a16ec24945efa24246c406045e9904622046a645e1a352064a2e3c315058500de01b933689df00dc98244c5806e131225ec0372619102601b8408882b00dc20a4447806e18ca1ffc03707fd075e01b81d687db00dc25e41d1806e07421eac03719d1011e01b804686ff00dc5af4379806e23ca1bac03711350dbe01b884686cf00dc2fa4359806e486a17ec03706fd0bee01b82fc858700dc17d41fb804a000a0f0c6470c9a08a44a641c59c1a48446ed4171852e) (q (ReplayFast.packedGroup 6 0x81662083331886313c2308c510bf617f45248c3f0d760ac437082b711ee47ec4e188af13a216a42d68c390c86081217bc4f702ca144428f8c4b0146169445785d711ca1a9c46b87f30052270c33c88a50246027432a80ef0c8507ce2fc8325064202346218031189e11840718127064e2b640b2831b18820bfc1b082f718a20ec462a833302860bec27b86eb0a22147c28b87451896028c37c85a5115e175c48f87f30ebe048c32a865701de07cc0474143824e0c94190808d18860c9c56c831b18820bfc1b685930b1e16246228c49189a14040a143b186c21dd43bb873f0dd20bea17bc5f9064a0c84071836100ea136462a4075864a0c840468c430a0e038c093832715b20c6c62082ff06da01d417d85930b1231140a18c4c80eb0c94190835f06363104199808d1886141c0188c4f08c2049c1938ad902ca0bfc1b683610bc60e34625851314aa028c1d885a90b5a311c5bd82f7187e1aec14080f30436083c47789c31872470403a808f02450ec636a88e5043600a456d438d8b4a1ae4457891f11ee1d7436e86f90d2e1d121afc325064202346218031189e1184071858f006e0bec62585190b4a1ae430c8a54827b19441928321011a310c0188c4f08c2038c093832715b20c6c620836b05fe0db417d85930b1e31146248501028631543398c39027a235c2bf86e30ff90cc627b8c4115b231346218c4f08c2059405187fd0fde4704469884d09ea04f42d0867b13850b5e1928321011a310c0188c4f08c2038c1938ad906360bfc1b68361006e312c28c862b14a9056e624850108c2059407b859d115e175c46b87f3109e13d40928bf7138600a499d403181c60c94190803118aa198c0ad40e5818a03920adc36d06c21dd439e869080630db41928321006231140a0c63f05ad00c6071838d05f6056c1928321028231440468c43064e2b641f280310b5a16a42d28b7b188e312c01b851318922954051838305ee30fc35d83951f4d0bde41580730e5500c61928321011a310c22d80e3071a0bec18d8c41066605046288507024e0c9c56c816505fe175c42587f3122a00c432891c50d721aec6258c3f006e144c3fb80a316f6048c075843280630bdc193832506422b640b280e3024e0234621814118a2141c22d884b122a0f941c682fb06363104199836d0d2218a401891c50d720cc2018c32506360c8462087050df20c9c56c8165024e0234621850708b622a443c836d05fe050c1f287510c320d7c52a8c4b0a3231241c1881b07e600c41cb896885ef0c9c192832115b205940718127011a310c0a08c510a0e116c425891507ca0e3417d831b18820ccc1b6875d0ebe1ae43288c4b0d2200dc289873d1892028c1ca83831f51050e22d816501ee1c1c380859f14ae311c2eb80570fe60bdc0a1812516f600d403989c2871b0c9418d832118820ccc0468c43028231442838127064e2b640b2836d0b261d0c2c48c450d22313422d86510e0e167c6bc415b8bf6056a1afc325064202346218c4508b6038c1938ad9006e144c624839514aa028c1c186190eaa3ea2198cc4b006e144c624839501460e0c7d2415b86da2baa0a0c36b06da181c34986950e8217fc378412786420c943c0877b0efe313c62a8c510c0e0db4331869281c70c94190808d18860c9c56c831b18820bfc1b685d90bb623e40718c450282049c3bd8c550b820d642d98c47189a044c1de83dd1bf905062ed832506420dac280850709f614246248c511896295437984e901cd049e22d88f90b32059452b85d700ae0bdc0a18b7b0b6a17042df8c4d18aa311c383932e81c70c84192831b18820c9c56c88f90bb616642ec808d1886059417f836d01c6270c0938b7b06620504490815b06be175c22a8461188e313c1ac85b10c7e315462686910e0e1f821afc321064a0db43c0877f189e314431f86070d29056e2ed8599064a0c6c1908c4106d6140428384fb1892314462586f30b5e16e435b8c4d18aa1c1c3ae414185fe0db43f982f7024a050c01480570139049e47c8165024d038e1908325011a310c1b580e2824f16d42e085bf0b76313462a8c4718961c1c3bd83330c16210417140e38bb6027e0078a88811b0c9c192832115b20c6c620836b05fe117c04f89c3011a0bec47c80e3024604940148035188a03a4051838d13361d0421040e398822b6417d88f90b321fa448a8961113e038c0938b7b066201740a08c4706de0d642d88c4b18aa3134383875d09ae1502093c5990b6a17042df8c4d18aa311c199854281c71fa444f8961122a1fcc6208ad911f216640b288991896050c5bd85b50b8216fc6268c55188e1dec19987070eba11642a084cd0bad02361908325013e270c1938ad90636310417f83610bb613dc28d850f0a3a038c6288c4b14aa0af4046808f02461fb422e80df0fe202cc0af8b7a811f03ac52d408d86420c9428e8a550a36314415e877f0a1e312c1938ad901c613dc2ed8165063631041b582ff06da0d8402b8127006a02340478c4506be048c3fe80eb01de31345bd815b016615b42d185a5188e3154387924c86bf1fb42bf91c108ba0d7c42687f1065e168c0f9cb7b187201dc62341278a3a29540068bf70a36314415e850f1896038c27b81270fd21fb43f785df08ba1e9c06f87c10172313c61f861725a206f44a68c39031e1944197820d03e5) (ReplayFast.packedGroup 6 0x21e43f6888f06d6027c046846b08e2311c62285a90b3a00d41c18c55189a206c257870f0c521a5c46840d986c20bfc1b5832706420c9418d8c41006201d4051809f0b92177422885e515b2059402b80a9188e16a42d1859d18aa312c626870f0d8e49cc3ba8c51187e1944158832d01b2313c238866b188a4b0c61c80350ad2083407588dc81b3086c8df40a988ce11ac6228c4f006a493c3f5409f95b20234624857d0bd603a452a809f0f02313c00784751885027e2f5845111ca00d4622846f013e310a051c36b15b217ac371408d989215f42f585010a06141427c8c4318a22954625846908ee11d43638c471386313c62a8655011a1fe407780e516f502363f788d309e901d61928321006201d46278479138611d462185eb06d6027a03ac031064a0c84046846f08ce310c6238075072e312a03ac325064201d46268031011a119c623859d08de310c23989c3063631041938ad901ee15dc3c085eb0bba11442f2816506c202a46288507115e212c46b889f09ea194432a8c550eea1be439c80a281530c9418d832118820c9c56c8075189a02a43fe8031011a119c623859d08e6270c2bb87810bd611442f2816506d60bfc1b086a50de61b1c26086b718aa139c19986550d7a47c490780dd14a902a6192832100ea3134018808d08ce311c2ce846f18860c9c56c85770f0217ac2288165063631041b583610fd2470448a884d0a0e314437986c70d6e05ec62a408d864a0c6c1908c41064e2b6403a8c4d01ee15dc01882ff06c23114046859b0b3a16846258c4716f611b423489c3188600d49288057164e003c52a408d864a0c84622831b18820c9c56c8075189a03dc2bb8781006211440b282ff0152314406c8b7b011a270c01a80e3024a47fc625408d86c20c84192831b18820c9c56c80310bba1e0403a8c4d011a315407b816508ee11b46218c470a0e1c0437c8ae681c71e040b28035024a49448e08057109a37542858a5481530c94190808d18aa01d4018836b06c21a9436385eb0bca124c260408d864a0c6c1908c41064e2b6403a8c4d01ee15dc01885eb0bca0dac19987070b3e023462886a50de61adc3ae89191142028e2a0847b098102362cf832506360c84620870706660c9c56c85770f0200c4228816506d603645bd808d123e22bc4fb84fd14aa0394625408d8eba1d7c35c86bb0caa195c6258c3f188e30e403b882a80eb00c42f585e5064e0c941908ad90636310403a8c51011a1be439e87390e1e315419980a9188a16040518c4b09121302054c45108e6119c4e18c47043616a43ef408d864a0c8403a8c510062023423989c30436119c62385dd08a20c9c56c8165063631041b582ff06c22b9c62a83330b52195406c91bf16f60ac415d82bd187e2fdc52a80c303360a72046c325064201d401885dd064e2b641b08c450b0202340548ae718aa122401885eb0bba13ac19283210bfe0c6c620833300ea31440188451064e2b640b282ff06da0d8430186d7040230fc61c82b10cae083c8df40a98e820c941908c51006217741b08c4b01462b9c62a40a389fa1e0401884510bca0c9c192832115b2059418d8c4106660e32046c3250cee00c42f2864b0e8901d601885eb06d60232018c321064a0c9c56c836b006215f4624807518a2145c046c6a5030a1bca03ac32506360c8403a8c55064e2b640188577189a15f462484bd0b0231142e785c30ade0bfc1b6836101522dec2da82fb0a2a146452a808d0282313a046c2bd1886312c35c8c410666072414088ed0436083c48a89c318724714038923e80eb00c41b0832506420c9c56c8577189a16cc3878ae680630c9c192832115b20c6c62082ff06c2023462180e3024e00c4627807518aa028c17d873f0b1e16243ba8c4d0ca204f40ad8c4681470c94190807518aa02346218031189e1184071832715b20c6c17f836d06c2028c288851f18962954315870f157d028e19283210286312427b807518aa07cc0468c430062313c23080e3024e0c9c56c816506c2314408f88af0bae212c47b88d70fe6227c0518c4b01e61dd43b986510d6e19f41ad86e081e70c9c192832115b20c6c62086f90e1e313407b932481470c9c192832115b20c6c62082ff06c2144c52a80a30ffa03cc3878c4c823f0c94190807518aa038c1b0811f0ca21dd43bb870f189a166c3688c4a823f0c94190808d006231440a1807518aa07cc0718127064e2b6418d8c4105fe0db41b0811f1896144c52a80a301e61c3c626859d066103ce3b992731f821adc079823f11de3e748e082df0245047e192832106c2166c2d38c4d16f61c3c08f83f882870c94190807518aa02346218031189e11840718361006e145c16b8519189631443878a550eea1dcc32886b7248e186410785a3187219cc6234075864a0c84071814305f601d428b835f18a101d6071814305f613dc0f98325064202346218031189e1184093832715b20c6c17f836d040a314403a86290e7a0adc2d28c4b0a2629540518fc10ea61d5407992450cf10ade314816506da0d8445787f70d4e235c4e18679114a194432a8c390c86080a102c4f70a22147c6258a55014616944728029001e2b6a0f9c325064202346218031189e11840718127064e2b640b2831b18820dac17f836d06c217e40f986290e7a1d0c3ba82fb18aa13dc102851705ed))) (q (ReplayFast.packedGroup 6 0x350c6128a9518ea082c18885ad057219f212ac88b11262454488872d17ca09546a747b1a5661a4a1abc7370c920d5c33191dc8f4f10c4311877f9c2e0e7a3bac24d0386328c59e47699c3e17da07ac29709ce03d2215c4271b7637d207ac2410926123c07a85fb08551d8612c825d05851d562af91a718e20bc477647538b6a4cca3a1c55b07b91cfe29d9181259915be2b7918924ba2182083c027020d1ce61d384271cc11cae42e88bb10aa449c383c19523f20602382c00504c9133626685f08de71cdc32446e980f62b2403e46e3834e3dfa370ca7501762912363c6c71ec91b7636e8f631ff2127480146dd8dba3d7c2528ff48dbb127c24d8f5c8c331afc19c82af0172186441b82828c331afc30c46d9816e02e45d046d795322a5435f8a6c8dab2c245a486bf169d1b1e2698f5e8d7b3edc7cf8f6501fe3dba35cc16302ce28ea352c16902ca265a34fc2e90e311a763b287690dea0dcc3494695849609447f94691867604f233ec77b1d290b3e28f82cf0de915e62bc8501115221e440d467b99f64cca33cc677127227ba33bc011001a29fa339ca0d135a260c4f0833d016a04f2335c1ef1e39190e892818c8c67093445a88ab0d3d18b6312842d12d118ae49588db2165037e05280de8c330ce43b046178e26258a309c33f0eb9182e18f92f889db17742f584ec8bbf459435187d111c1175e0108c188b9f0fec17d45c98a2e10ac8d7824081eb091436c85ff01e916863a086ac8b3f12e424845938a7e0fb421c92708b03219c66b457f9d1646bc1544577896a0bea2b7c49f04a2497a08ec11d081115b614a922a824302c408c81210229150e234847700f514ae25184311a11142621c83de853b12e46e9839480870f0c72d850902ce05a40218e4b074e005c3d788550539142626480430a12392a285c50f091d141e911879d0632284a021c3c31cb6059c0b28043092a36fc05687cd128a001c6bd801d003e00846d08df11ca615743988dff1ce6259c73540438786396c75a83c31cb605940b4850b1ca6001c6bd8507074200241ca8e0f07ca100c2238e6b1d02070c30f88b50f6a010a283c16702d2141a285c50b072a001c1d093211451142e1f2850b02ca05a4010913c8a17001c6bd43c38786392c2958e290a8639140b3816502d200246df8e0f034e092c00a850b0155150e2958e290786392c0b38169001236fc70781a7002a1ec43d987cd10263204298d1f9032914ae2fe8e628a171ebc3e5450982ce05a41d385078f8a005a1e1cdbf093a141c3e6885907160f9428387c910fe1f4424e88bf090a0f0c29183e11ca5141e24e927a8a0716bc2b444fd84f64c4227ac4730c9513a66668be119f5136615281ad058506f61b2828d03791336643839e89830a144944475804a1e6a16ec5b508ea159c16e80770b0e0f7a254c0250c4a4a9a23ac5b51b5901ae00e808500d61e3a230c01f18c5117e09984c901a5114e31185f681bf0abc05c80de88130c5420443f98b62119c17d43f59d2e120a1f9c539090a009c74b43b1803e30ea1c6d0c70bfe430a1b4cb9b1f250d7e2fe90b886b707d40cf41ab893e121443f917f22b206aa199c0c706d2447a198c11702220c644b543278aba131217fc3f123650bde216862507d248a216bc23d1ce1083e1078192857b100c96141858c9619343a08184857701e44e48080856f349489191b2853b44ec1c442818c4e434a133c36d06e6099a11fc3a7034e323210dc3e51a3d085e43388fd073649941c3420f80be0062106c55b0921081600f894483e70fac0f141c986a228620cdc5a513f9061611682c1058505ee116861515d5056e15681910505050e0b3857d014a1a720a0c50f267104f62d680670cba38c209dc13b00ce0cec4d5412785da1c7c1a58244824b0cdc2d58144824726944d78f58823f12d424840f78c8e37ac32540f3804e007c77e40e5804e007c76a40e3834e09e45da40dd8bfe1acc35682610de903661db83948153143c17d40a3804224ba04fc34715cd023e1898216811b16a422a88ae80eb05942c191d7089501c630988c6806b08bc9954031864a0c84193836b15b200c42f580750dc60c941908031006a270c23b8c4300ea31242398c45070611e4627878108da0d8417f836b063631041938ad9011a15f42ee84510bca059403885d7114e1fcc44781230ffa12a40758c4d08f60f7c2b24071864a0c840188035138611b46238477188611e4627832715b201d4624857d0bba11440b2831b18820dac17f83610b52168c2ce85ab18aa312c6268b7b0e1e1b1c93987750ee6314461f86510d6e0ac419681c9237e23bc10791c11872048c038808e806b01d40188321064a0c9c56c831b18820dac17f83610146027c2e480a9188611bc2348475188a311c62780350fd616a42d1859d04361fbc62a8c4b189a1e9c38786c70f8249cc6288057187e0ac4047832d11b902a61b082ff06d60c9c19083250636310401880750146027c56c808d189215f422880d9011e048c3f687ef23f6223c43c80dd189e038c62384670152311401a8383103612a41fa862d0a5600944b440e380621774190832506d60d842d485a30b3a16ac62a8c4b189a2dec38786c710561dcc6288c3f0d6e0ac40e440dd85fe0c9c192832115b201d4624857d063600c405183611882036404781230fde) (q (ReplayFast.packedGroup 6 0x147c33986e3014a1c143d847b380fe02e43d9876d0dc3240408d8eca8db301fc36c86e10dc63c743dac0b90f671ecc5468c9714711ece3f080a51a551b8e28f8673014a016e55c899500b62bca370c07f0dc61b8478e851f0ce602943d8caad00ba263a370c07f01721b843b6c51f014a19ca370c6e112011b8e03f87050dc63c72382c51f0ce6019c02f80a513151b8e03f80b901ae147c79486e182363b3236ccf5b062227ea34ec7370d5a1a7436287188d7313e41d7469d80e2073439b86ad0c8e45bc18e82cb0d961a7417882648d4b15ec39643af8efa15ec1d7469d80e2073c39b86ad091e126436292ec8c27178c2f584188b8f1c7438c85b30aca178c2f285870dea191c3b1846f84521a4a06ec0dd08de4c2224cc5870aca177420c4497863a07540eb82ed04c90ebe426880b0e59037e27c80de869f17642c38e0884ab0ab40c8833504fd08261a7804682f71df42bd872d0b4611548eb40fb8e6e1c6497685870b6a04342b240e78b0e16bc17d40dd8a360eba045d2ed1bba1db42e340718e6e1924356860725d20824976858722de1cdc38c80e70c9211c435682cb0c521a5c37c82550dea0fe417d86b70c062bac0bd86cd0d9616642ac85b50aaa081c111822f00fe03741a992a30d92034c03880fb1e3a147c3398167092e1264052813d0efa1cb44838911122a22bc045898b0c262682339c5a70ce62f3c02d8c9e8ce7017402f8b8c8b4f280433989da8a3f23244c0897300ce25e207dc69d092e126405c80a50a3e2a7c54e8a8d130a1dec07d451f8dc21dec28f80bb0c6e25ec22c8a6a8a3f25cc5218a3901f7116403a40b981f6287405d80b9142d01c603f86f91eb61a7403884d501f501c616586f50d6e11c437c851f09f21404282807114ba2614019856a8a3f0bec2cc85a70702147a34ec6a50db228ec05d8a6c8b4f27ec1d784190b4e00a42b586e31bbe2f9206ec20925da095439b86ad22de0b2c38c831501ba0992257c57b095e23c4396413d968e2d945628afd16220ce409e451f8a3e1ecc2be857b158a02ec588451f895e222c44a8893122a1fcc488872d0a3e1a7435c87dd16ca276458846b9942a27644f2469d98b202ec5c2451f98ee283c3ee8b5484ab1cdc35685110a36147c27b85db25d2082497685870a461c6416880e708f619248b786290d2e1be412a823d05e20bb499992a30f9615943b080cf0816100c103822d044608bc34e8f61226e3f2c2308edc8d3b169c07d86a50ccf1ecc3e28f9086231b8c7b942558e6e1ab437385110a36147c27b92e904124bb42c3852322de1c6418a82d101ce192423882cb048e18a434b86f90e0a182c35e84190d3a15841ed80b30f6249fc32886850cce102416185a7065603ec12a826503120c4435c46bd8012099234ec6e70a224ba42c382d10e6e192423884190ac21ec430093071fba08e46618fc9128a0d5e00f8eda86231ecc3e2425588f61af46088f9c84134ba439b864908e21ab48b782090b0e16cc17d86eb0dce0d5a104d2e90e6e192423882cb1bba0c541a382c30d161a1410486c51c1108262ed869c81cf1cdc32486ad0c0e039c38e87190d8a0d5a073d16f062a1cdc35686490c0e039c26492e908e20b2c31486f90f6a161c38a92a30412123c11e82f105da0b0c1168223045e1b243a980cf0f960c447f184c913f61f7c05d80b90dea28cc3018254862313243a9848f0e6e1ab431486f9062228743ef82fb0b323e3c3f086e114da25ec5358a730ef6116427c80748fc3029436c47df89ee146c2d347cb8b0e16c48f646c98a3e0d7406985b505f50c462478753019e3f8a104d2e922de1cdc35686490f6a148c18a82d10c0e039c26482cb04ca037428f86e7001208243428665058610241bc8345019e0c422d3c5a7017602e451c8a37142e0cf452145a7943a1b242d380b70dc229a45358a730ef61f0622a80748d932e7c5ce8ba9067b168c22a877d00e90c462ed84c9000a0fdc374848f0622136c7af8edf08c23f32188cf4f200a24ec81642098b0e11c400284190ac21ec206ed2e90b0e45bc18a87370d5a1924303847105f603742ac87b081cf4ba439b864908e21ab48b782cb0c521ed42c3820907f20dfc17d85b30b6a16bc38c92a30c0e1bd435b860315d605ec3668207044608bc37c80d301ce1a947c78311014a2d5c57b8b4116162af419e925502790c465318a6f149a09560c8905484134ba439b864908e21ab48b786eb04120db418a86930cc61c62104d16f0e6e1ab432487b50e6e1ab437385110a36147c37584f725d2161c324847122de0b2c31486970df20d5c38c92a30f820b0c6d58409139e1a4c1a2865104aa35046a18c75195a344c54a8b491a56338c5ed83130412160c36442558f6609543e28b5516ae2cbc5138ae515ee2d045858abd06220824364c455055e1b223e2c165014a2a0454f8a9d151a1dec396808d12211f06103822d044608bc35287b30f82346c54e8013185d1f063be872d121a244c44784ab0f82289c5728ad115ee059c18882b90f7e0cf45ab47c1814a2a044c2801114991a966a086a51a8631d46128cad152a2d243be831105720cf48b0844a8f6b0b2c9768ddd068e0c54161868b0d0a1b1437a85db1c1101c61658d1b1b3a01c233ec2ad0cf91ece2be857b16a9095612a84aa8d7332b435c8d4117b6) (ReplayFast.packedGroup 6 0x5ec05b8601231507260b3812f02f602dc1a881c912da0a7c33d40b7857234544f78d131a1a345c64c8bc30f02160c05b42b98afa0ae44fa8d191a3a343c64d8bc90efa02de19d80b714610ae63c0800d13aa27b44d484570676019c4f881670b4602dc404417b93262ccc5958b2f166a0874596416f81be45bc39b86ad059601c405a80dd0dea13dc2ed930f1bc20b3c323831d0c521a5c37c835300a605ec1a3849705fa1ddc99386510c0205bc0ad421d88ca168c35c417b8e6e191c038916f00a60d4c35680dd1bc2037c16580b504121bd427b85db0bd6178c98782cf063a18a434b86f90e3a05ec20581d91c4e4c9c1b2820711721944300815b06220874112c0130022051210ec21d1442264c5998b2b165e2cd45968aef162a059c15c878108ca168c2bd832f24850876170877d011e0874112897c85c32a1c0528d16843b243c4698535001a2a120adc1bb043a26d460b8c13182a303c2c1815a843b0b8410e84630efa023c03a890f11a614d461685a3183d0b864dd89b7067a26fa0ddcacd159626345678ad115aa168c22a8169075d05ee029848f0466082418e86290df21594075922b06960b5c17e81d70ca2180420c9327070205bc0dd816905c22b345658acf15a205ec56a42e1843a14f4189808f120e243c41c88d305c214d40528a4e85c3302c5fd832f05c108766148c2f184230cc2be815a837726344ba89b9137e0294257416f862206ec0b3800d043a1e0411289951326267c4cb89990b4605ba112c0a5140e280450589ef0b461f0210ec99d014a28220e5c44b014a35120ddc1450cee00445438a81150a29f42bd815b8b461a620a2c98512e226044be833d1311037e05a873701ba45bc3568de105961bd4323807101be1c741ed813d091e171c3378e71245504f68b78071063a1cdc35682cb0d7a184c0ea826481bf02d439b86ad22de0b2c06e86f50bb60d1c3378776816b1cdc356916f0596037437a85eb0bc6378432380710e324bb40a28497016a0f6c3e58e3d083102d68b787370d5a0b2c038864701ba378437a871925da4c3c0a284970216148c16882cf0c521a5c37c80df027a0d9410e822725de08f43a980cf00fe02d40ad8f6082df115435c415b9f9e3b845c38c62816b13dc3ef80b90cce02d436b40dfa2de1cdc35682cb00e2191c06e8de10dea1c64976814502160b3c18e80df02b60b0c2048345019e3fb20adc36525de08f43a980cf2011051697687370e3245bc038831d0d5a0b2c2b082f106f21af40e786128217042c09740df8e6e1c6497680b324fe1ab48b782cb01ba1bd42f585e31bc20b3c3238071063a04f41b281cf043a089c8b980b901be158417886bd0831037e03f80df1f7d04f639b871922de01c418e86ad0596125c0c581d881bf1db4767811b1e59037639b864722de01c418e86ad05961adc373869d044a0b0c3b3871925da0b441778409139e0d1417685230b0e0fe409785ff01ba15941ba841505f6214435e84730d960d7433986c91eb6147c49d8bc5074e3db206ed16f0e6e1ab416580710c06191c373869d044a48dc18e82c30ece1c64177812f25da161c1fc8345139e102419586b70c521a5c37c85990b5e03740b781cb08ba037c0dd84f9027a05942be815b028a2fd46628d5500ce1e0422b8a22828b1dec3ae891f0ff622bc2128457028a2fc20adccdf1a7a32a43ae883702b5037e27c86a5120e24544b0882f0eba169c06f8163017605141d7815b084a32aa06fc77d158e2fcc06f8bd88b4f1df46708b1301be33ba22ec31d05960b0c195869706ba02cc22e86a5120e24544b0875d1a662f9c65d80670289117665c8be51a9e1a4469841cb863a0b2c161832b0376072c156845d0eba2d3c6598d491a8e0c4c0ad883302ca274222ec9191236202c419815b15ea112c65841cb99ce2e84642869119b106ee059835c82df05bc6128c0116de02ec2d3416f82de1d7448c891f10161fec3528c2f180a2ddc0e58c21017604920b7cc31186e308c61a8ad709f21df406fc45700e903768b787370d5a01c418e82cb0c8e1b9c34e822505861d9c976871905de16bc2cc85dd0c0648dc097858707f20d144e7840906561adc31486970df203740b785a701be1d746188a53186e308c61a84ff02ce06ea06fc9191236202c22e86a5185e04f452880df1809169e6158b6f17f61a4460d416f8d6e1be40b78167002600346ce8a0313e227b44fc89f50db2169a0b7c16f142e286c5128691145d05be32b816f14c22a643488a3a82df05942be816f0dc618dc27c8a9f0d22298a32bc16515222a4c52f8a6b151e0c4c32b820b0cf91b8e22b8aa50d22299231bc3af0c6e2a9a0b7c6e3147903768b787370d5a01c418e82cb0c8e1b9c34e822505861d9c97685af0bba17fc30186b702de0372371ca43148228e436cc4570d7106ee22b83ae816b2f6c05a8ce281bb01c48b7831d0e6e1ab416582c30e320d1420492ed0b0e0fe44e786d90a3e062c0ec81bb082627ec06e801317891b668b787370d5a0b2c38c89cf00e20c74161834505de04bc20486c980fe033c24b86731e291a761fe840705f615543b292ec844b01c410e85ff044e08940e681cf06ca1cdc35686e70c061adc323916f0d3a104420682fb0eca1c64976855907f2039c2da812f25de08f406986c90db119ce03f87b31e3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59446b88cf1016023c0b4805f05c204bc052857d011a2a9a045c07f0126022c052813b02d21b84937851e827705943be83130896241c4878913122a234c5d5813b0f7e0ab46778cdd191216a48c2875e827704ec677833f174d04ee19a833706722e4a085c31d01cb0bb405cc18b04c9022e02f844b120e243c4b088d31756022a049c09301722cd4008899e80b716e46f4400d816a17e439b86e500b6003402ed2ed0b723822006c05b0e6e1ab48b782cb00e20c7432380b50dd61b9406f80b7008e012c2fe85f901ba1834307800f0c521a5c37c80e70b5e1c54085845109d613cc23d91a70166039409d816900be15f402e80c5025e12ac44888d3175628440068aa2825f14142808a8680bb01fc02e405f9a2e0044505405d82ca1a5c2be805d043204bc46b88930956140464e805f13f101765f88d1d142232fc6aa833b00ba14043bd8a22827702cc31485830896241c486890f12c220bc44788d302762eac04584ab0b8a14044fa8c9b25a62f22045cd2d17be33940458a08827702cc31480c5068a0b0c103867f25de08cc09d8caf04aa339209dc4ab0a0a140454240e581661a5c07280c5068a0b0c10380fb024b2ccc008899c81f719fc46688cf122a202c33c86a502d22d9458883390b5219543af40e58d2e01fc04980b902d2267c5b0805f15f902e639686a50b862d3459f8af502762aea049c907121e25844698bab168a2c3c560899d01170174092405b8e6e1ab48b782cb00e20c7432380b50dd61b9406f80b7008e012c2fe85f901ba18a434b86f90126022c22885dd07fa103c70487150216016c05c86d50d4a243c469920b06f2081c33f8b63161e1afc5a940b98e6e191c35680b50dd61b9406f80b722de0b2c038831d008e012c2fc808b07fa177470480930c521a5c05c405b8e6e191c35680b50dd61b9406f80b722de0b2c038831d009617e407d807f1c1217f4307800f07ca18a434b80e51f0e016c05cc53d01d6482a02dc07f0172442c7aa842900b502e605c8f4d0c4a109c010886d00222652072c56b1e1e3bdc76780b983de10c4579408b80e21cdc323808b021602d437280df0d5a1bac17d85550ab20dfc29180b722de0b2c18e80470096027403f80930bfa17e406e860f001e0f940e086290d2e125c9378499019e00240a180b91f1e15ac29e80e51556249c78c408b8e6e191c35680b50dd61b9406f80b722de0b2c038831d008e012c17d809d012617f42fc80dd0c1a183c00786290d2e1be404581cf039a055420c83810c1649bc06980bb0286243405c888f0b0614f40728679095e12b42808c5a82ab4bb439b86470d5a02d437586e501be13ba0a1cf59034e3d5a05dc8fb0d4a023c5a5407582ca1df403a86b909f6345204ec5f90f0616d4976404b88e6089c025809d05f60b0c0aa8080812745bc39b86ad059601c402380b50dca183432386eb01be02dc307800f02d202ec17d8599012502ee39b86470d5a02d437586e501be02dc8b780710c1e003c30682cb0bfa17e406e804702d217741fe8e0901f61c5403f81431a9632fc6768bf11aaa02ec35f86908287050c0ad41699a2200445024093816a1cdc356860d012634741cb8d4a81271cdc35680b50dca17e430686470dd6037c05b860f001e18a40ad809322ea03ec03d81438286017e32c805f1e2d056e4fc8397141d024e10c812f119a21f4049814399720e5c64e409388ae196402f843501260eec0ad413d8e3a16cc38c412f88ae19fa06fc5f9069d02de23383f906b24bb2007c7370d5a02d437586e50c8e45bc038831d059618a434b86f9016e17e42fe860d01ba0d3c097871925da011c08580e70b5e114423984f30166037c06283450586081c007813d185230dc60b8c0515aa29443bd8501055e30842d48142827b1a940478ace801f243c469867f182a293c00789bc825f18a437c8783041216e43fa82fb09e6469c2288473016604bc06fc0df0b8604f4467880b0e5a30842d58b76827b04f42d589b710ee307a09ecb75114a2d9a06fc0df159a303c4db8c1f183630842c185010d4d037e09e80df18662ff409d8b76827b2dbc5fd813b184d037e09e86a5075e241c280896116da2fe496989b4816f02d439b86ad0c1a037c05b413d82c605a44d140b7816a17e407d873722de1ab416580b50dca17f42fc80dd0c8e01c4501926f13f602da07dc0b50e6e191c3c1848f01f5037616b8e7106820a7a05bc0b50bfa1cdc372864700e21ab48b782cb0c521be4067813d0e324bb4085848f008e02dc03f8f1c816f015c06e80b6808f0d0c02340dd8d2e03720adc029083104f606780df016a17f439b86ad0c8e01c48b782cb0c521a5c37c820900fe04f48d3848b025e148c78e851f183a13fc0ad893117c619ac7eb413da2de1cdc35682cb00e2082403f80cf016a17f437286470c521a5c37c80b700a6037478e40df816a1cdc35686eb0c8e0ff420382fb0aaa0f8a06ec51f183a13fc36381bb02b602940f78bfa816f3c6c4bf8c1c816b1cdc323916f00e20c7435682cb0c521a5c37c80dd0dea0b3c6f0930f0bd6176c27b80b50412037c0b7813d08162e9409781c9016e389c0dd815b0ca2462c3bb834b019e27ec7ad8edb02363f2205bc12f044a04bc05b814514fe2a1c5408a8514fa05a410e41c9844e02741618351010102de0b3812f0392) (ReplayFast.packedGroup 6 0x1a72353c4c103a22562352ce9310c91a763ac86de889747942254699917e476445d84950302091c70c4693838234da348c4d31a491a3e3b082428cff135413b8cce8cfb135c13e911b2362454233dc43103de178233cd13f017119de1f8816a86ab0e9c1aa445d834e1172339c25f1d16090c0cd834102161c4c3a082f88cdf04dc58e466b89b60ad4943911a855f069c15746679a4a11fc523465f95e245b20a2c25f1d16066c0a282930db605722a3c547263919762648e3c8cb30f846f38de483670b0c0d982a4818b16bc06240a98b5e02a232bc24b1f2919561b282f48c6f0c5417a41179ece045a30cc2771365185e1cb838882b30564066460fa10a3cac81145bda5da16f4704460b86860802170c43705c10c1e18d83068bdf11ac93845d5897238f41b783948ba30b7c11c45c7a2ea37fc2e3864a8b9f0eac1ca433b88720cea2e3c3250331171679c81ef20a514566d492710d1d054e2728153010d142e28a850a823f151408f45c387be0f8421b81ba8123024406945c186da4a3a2d9c5a70dea0dac16589508b4f1ac42d386ac845708ac2398049014116ae12284f723a116a625881ba8b4f0c843a545a38b2a27a22bbc50d0aed166604683de8b17378c2c4859e8b0716e4734403180621d32046c4010b9d0136026808c88d30e5423483de8afb15c4996457ba30633322b5c4b9001912d625a8547092115963ed88b486ff0bec1bf84e5092515568bd91471be90d6643a83588a7b128c21891e08a6b15341f1451f9ed63e2411c82df1f3514163e9848689ff0b44122892c89f3163425f44f7848a0c5412044f583863bfa277d0b70e4642ca276d0af0c3e42da0ddc5510375136620383fd05f512be09b8386895b12940b544ab9fd6422405e905c81273b2c0498f2e893306b40d782c2892f007404289c68917097c1548e8b04863864376932288f314640684477a5861cc42208587199a02040a9856688cb134c4844125824a3f1430f8ea488c7008c60c445d916a22fc8ac91ab0e0d1166233841888a34484211845088af00942148e6088a30794666444b8ec20d3a221c6271df90b9e9aa832105cd10d61788c711a3e158430581148857134c2fb917f25b110962488243263e045220ecd350229103e269849f07e90fe62698b5a87d70e9c90e42b18d4205d61968165856205d20b1c16302ca040a109c42904250ebe23e83d286eb35bc701435d891e090435a82c50d9e4d321acc85d1bed019e16480e880cb11dc050406388164b0a030c0610bde030494487d500ca2512030c06110d20e7c0338063175d01868d58df900c244821a8c73d0c910d3e1738241050a0b0a1a2c427018d0cfe1438240867b379c1f0840705f50cee21f82fa8673411c2fd903e866f12cc26f848a86670b44199433599ee23a447187d7065717a405f431380621d1a188c40525850b8621e82fa859f48146798e1a83f707ec690421d84f2087215cc62124190abe89f8b9a853f2c7c675427f918a197a083c62107d6041a12ac49f12b5094e3cd8cd6844b14e4675421d923a362a10cc2791729082631088be840f070c66341cb928a1f346b541c98a6e02720ded1eb1e6d06ee2a282fa83531254006862a83371abc3598517235d05ee64a8f8e82df3b9477c82df1e1505b62c592a282d34c6c00641678c4a10aa0aec2c109b1056e2ee816c82ab188c384414586c606f20a1c2eb17d504ee2c389d6825f0ce40cd41258776365a085c31b0c2d03ee2c383f881e316244f140e78b82462a072c3c31cb5037e27684bc818b144417d40bb8bfa424a05cc1c31c0502de30f83eb016b00840d440a588e6012420e409d9c6a121a049c1c31e7d023e0e190c2811b34d4326408b88f213d203ac50f08ee0bea007c07b0886003a038c22f04a5017e2208ba480a709dc46c404b89a6407a023d2850ffd00461bf8492801f10ec17d400da2de01c400682290e6e1ab4165831d0586039439b87190ece1dac30386930bd61bd2006c73722de1ab416580b50dca17f42fc80dd001a0914038831d059602e2006c73722de1ab416580b50dca17f42fc80dd0c1a191c37580df016e01c4307800f063a18a434b86f9008e012c0068053011601d43c183470e2a38ec2cc80d306ba023c046805f11a600445d5898680bf243c45180bb1542017c5168a43153a15c423e80f10a8100464698bab00222a12046c1670119023e2ea85d1011e02340a2408f88c6119422c8d0e80eb022c8b787370d5a0b2c038800d0c8e014c18e80b50dd61b9406f80b7008e012c2fe85f901ba1834307800f0c521a5c37c92ed011e01d422885d105f6027403f80cf0126147c0a28f1d08b21ed2049c5d5011b19e400980a502f501d637c86290596011c029807504320232047c35d00fa034c2da8345021a057203ac08f00ea03ec57d4075832201d45a98b4516c628ac32e861880eb19e40528a9b15462a3c2d18074811f29c467280a5161d022e8b787370d5a0b2c038800d092e191c029831d016a1bac37280df016e011c02585fd0bf20374306860f001e18a434b86f900b64bb407385af08a20ff427584f3234e02cc08581d1058637bc1038233011603140468125011e241c41780fb012629c40528ce481270ab4049819104fd03ee65780a514c9024e19a83391981023e0e5808f154502363c080fb1756)) (q (ReplayFast.packedGroup 6 0x234e001885d08f617ec84d88d183520e2a396c79f1e4a0074396901b0006222443480fd20462eb4466472d9e4a007400188890e5a3564811861d11991b5e36b88d1003a10d479a48d1974a108c49f84d3086a233e84588c98bf6420a36bc8c90dad233693c902491931e7c792801d0002201c46480b920452326001888910d203f236bc79f20364064792801d0002000c403881311121cb43978183048e40842fc824104e21b5a396c72d24ae231e81485fb204123168cb8c088f3f11ec3cf48af8dfa0e9c56948a5a4ca39823cfc041207a1e7c02088a5000e40e2454c5f70f0f45fc43384d30f0d229645488a48f3f22bc3cf48b9874e085a457c8a50082229c1d384d31ae222b624e8f72915301047748bd307f2229e2fd9046914b010481f479f808240f2383c7610d0a1bca020c4470f3e010438380072122069c1d38217100e2e6c7c748a1800e424244fc27d09b626ca43cc5f910f11e7e02087070f3e001c442479f8f6e111c84045e1884607942f047078082001c383879f2126069c450479f8f3e160c0d383a7113d1e7e0d3879e9147092c3c648a1874e085c4038b9b1f21227e10b880717364ac2383c041000e1c1c44f9093093a2c640d387b71fba252c43d8855a5022152383c89f1142160c1fc88bb235641f40d3870691430a9c2fd87b72115227e7c587b71f1115de2ff90fa81fb100c6ff92710a46108c71140cf8266033a020c04101fa227c2bb8efe913f03f444f8ef91e0217ec78483f904f220a411b824b1da5227e07e80411e0217ec2fc8f091e0a0dd478187e38c3a11721bacdff24e2148c211919c81fb0dd402080fd0fc52266125889384f2354a3f1c4471f1e2efc40381a70172481485787fb216503f602083751126007c3cd880701fa069c58088991f21040e7c890832172092c10340fd803e37e41fc89470fc61e6c40988070bf6422c07e8b5b1fda13240d380b9032a431c1388dff1f32148c08d919f0205224e1ba8893008122562ff8fba9127007c3cd88071126069c58088951133481485c87fb217922567c88893803e37e41fc879b1026201c2fd81a70172065486382711bfe3e64291824505a21182020c0411126111c77f48938082224677d8ed3054e20ce78085fb1e1101064198041110b111c8484041803e221402048818bf642d2419c8331102424c00f8df910f9220600f8df907f2220400f89450f9a3e4424e91650496420a445c1a91f25220600f89450f9a4ac424e9165049621b62fd908a8f6f069c1d38217100e204c3834041803e25143e689470f6e3e3c02090af035221b447f90b28083007c1f884f5008121b675981a9253920ce00f888e8aef156c7c285770921125e24f88fe86eb125c1ba883310da424a43bd0e70ad62202436cf01215a156c2cf8f91217a21dc47f4833892e20ca427cbcd1f2120ce415884f105617fc419484f9bf20fe485f484187f216362ff909a892f224424b882b1e6a17ec3cd8f45104e09e4728449791220dd4427858d092d20de2fc8f04892f20ac2fc84970ab6167c41b458d8bf620ac6fc858c906f210441b458d8bf21fbc436457787f616342018576909f20ac83e884f0ba621f61fc85838bf6426a24bc1a7092d15de2ad859f2552160c2bb484fa122156c24984c9127e10c4425c5f9212d1fce2fc90cc86eb1fcc445882b0f3637e43c7881310d221743d78375041e21ec42580928fe7224442787f310560e9c4998e6110fa3cea3f9c5fb0fe5213e415884f1bf221a43cd88130f1e1ebc10744979dfe125c858420f834e2c5c1d3820e912320ac447c1a70a61222e41590ad110b156c24884950926132449f887d125d1fce415879b102617e443c92a9041a132424a893f0fe621f621183e50e8521e684090b522c642c243bc4950921213e4158df9111217ec2fc8f41109e2eb479f486d87f24332427c84b24ae3d12425c495093600347a148418fde371c1269086906f3d0c3f790ca90673cf4417c7ef217520ae00f80231d95206e24e800319fd202e30e88be901309346e347fd84f232923fdc59300191fe674b84848fef22ec67f45318f3620fc40985308feb008c32f47f3804624ba3f8cde707c617ec2fc85bd0cb2108438e87170bb20d1c71d47ef834e2bc48ef47ed8c0640a23f5c6250ea51d3e8bc874e8fd3225c4568d728fc30c0c02347df864209ba3e0c6250f811f7613d8b248f971f2c81047db83de17c23e9c3a7162e006c42f476789a61d9a3e5d01d0bf640a42fe900f0bf240343e5874120323dac13c8b248f9740342fc874108b91f1670b8b168f83109c3bb4167891e059c24847b589a619c20b3c4c90a46059a3d9ce2f0bed1ec626d894e8f070934355477d89a6205a3bbc93f0edb38fc4b447679c2e37d23b2c0251ab11d7e23a85f68ebb094466343378bc6176c2b483368d7309c435c47598bca15a23a9c42702511d1e6fc8c5c86b3000c1ac47418c4a4092396c49509360034813471587d23652384c24713b90a7625c829d1c7a0e542d790788e0b134c6cf4503897238f42cf858b0a051bae5ae82408dc7189c0e446e1893a1b520e4c4d303911b6e1d388528db3091c44246d7a40e409236ac3c50e6624bc1e7918c8d93188481146c788f600340b4849505a228fa35fc3e9125d1af60d38cf08d73091c5ca46b581964ad406844d789ae) (q (ReplayFast.packedGroup 6 0xf6213803c8e1f109c45e442d885a18949144309874e0ae60018a2910ba132489d887a8557009c447416380563ce2037c06f1e7a01bc0158163004e1e6c2fc89b10bed058e015806f1e7103be043848e80df058c03780230572000c43482ab08522034484877709921894247849501dd0aae011878f224e000c434816300de0ae42148e010eee18840d38dc7032a091c138824110ee252a0f3d08b22a23f720b1c02b214201be01182b90056058c3c7912703ce10a4338877709921894247849500de17e40d391530bf63f1a0f3c5f9004617ec3dd4163857200ac3f78023128a19c43f284c90926148c0b185f91bf221d421486710992124c29183d307ca1ddc31086250f36201c3c791270892069c49b8e031b8e06540f381c1048e0c2413882ab242a0904876864b0c9a181c3878d3a8fdf17e4011802b0fde42923ddc7ef0fe903be85f889500df008c3cd88070f1e1eec4a28cc30f9a092c5cd80b11aa608e4077819100dd2036011827925e6354a3fec5f91f2a226486647f5a21622647d747f1a68605623a6cf8d113242a2396c5f9210515de2fc91ba8a5f17ec866452584e2034a233c76317ba1c642c4874c85730ae479d8467057205ea233c2b9215a00ac15c909f1e9637e44658671085242d42fc9191216207bc93387f485730ae40158f3908ce14940138d2f0c4a17fc7a84525804e14e43828f5288cf17ec79c80270a721c147a243f589a61c1449f8a2907ea2eb4297852508aa140465e42b98046317c434887505721e7c214846508ae14e44e0846707420f4c1f28733092a0e0c39683950aed1e7e01590a0857300ac0118c5f10ea21a415c842908ca115c29c846707a61ccc1c1849507ca0e842fd872d872a426a15cc2b90f3e329c41380eb0b1b41fc2c685fb0e59163636381690e6e42a41688d2913b9119e29c8cd08573008c62f88690572119c85090bb08ca0e362ff90be857316341c6802918be21d401180e50f3e19c421484570a72134415c920d07a639bc399845b0af11e7e65390a309461f8a2c6c38d0c5200a462f8875004603943cf86710852115c29c84d1241a0f4c003873308b60e0c7278578871b163462f887510d21fc4214846513820ae41c647f18046428c77e81c3198e091c12082710fea1f8e2fc90a48b1b317c43a886900461e7c214846508ae14e44e0920d07420f4c1f28733092a0e0c1ca858d212d1e7e62f88890f3217ec85380232152103c7c64799801a125492b87438bf642a2396d07f215220348534467800621d44e090a084a3094494f4103801a42ba02cc1a9215d00be1f4849d014500ae223802b005e40f2015c4670ac22e9468f83d507ca108c017802b080a01064929090805701042338ba50ac2347c1ea802f00b23bfc01590911bfe1004857850703863f8c13b84aa805701042338ba50ac2347c1ea802f00b20e0485687f1216609341c08eff07ca08cc1988f8f04d618ac2618073192a1e6401589de80b300bc08184668083111c017804100b2407c68f8405212200bc02086e78772407a0bdc5fb21590166017817b08ce15845d28d1f07aa0f9479d8eff2122100c85781c300b202e2081c561174a347c1ea810282f700bc2338ba51a3e15841ea83e507023cec77f90ad003a1fc40bd90b288cf01040178447203d040e21a908080bf4aa43a184e109ca1362017c05f005e040c68f840520720ee4081405f805e040c68f8405174a108c2b08d6108ce017c14f83b90a973f7c84a854b212d119e68f84051ac20ee40d384670daf17e48494467831e06f45988cca8773347c1f28ba50846249214fc04f2445040e0178007077100be14f802f02062e9468f805f0ac2108c82184670806100482085070c3a04a47e94467805e0a7c0818435206e347c2b09039017a119c7e94695899217d2151c4d306710a7e0178103174a108c7978ee9003a40fc49f85fb25c1040e3cf900d005f040c017829f0ac2347c200850708062e94211805f05463c0c7828edb0a97187409442a3805e0a7c68f840303ba10045d28423020610d42b0805f0a0e0a8c2fd90b90386420c7f28277194a3e42151c47b031e0a8c278854b03861a5436b84d504ee315a36bcf5b0ffa3fb234acfdd167604a22a5d085218e228c7c944ab834e472a14fc79f053e3dac80c81a7176a09e4463429f820600bc3cf8f6b034e0a7c7e4867d118d0a7e0d3829f0956233214fc3e107be152c29184230676467414f9029204e138c37392828957100c3f19022805f040c1dc8435174a108c2b08d1f005e41f41988133028e3f7c13b84d5251100be1dc8d1f0ac2040c21a8331028e0f9423d818f0dae1fc431584ab0716332442e8f5b0d2a22ec0c1802f1db51b5e84180bd1fc900be23d862b095624bc9558cc9005e1f447ad869501611ae663886b92455119e0a3833087731e7c81085fb0f3e406c7b582a72051040e08183b908ce347c2018ecb1e063c042fd8f0909a614ac41b4467820622421dcc79f1dca040e36b872d1a3e0ee42018103003a3cfc79e85fb1e8a1e1c25185f91e81040e5d28423046624fc269879b100e347c20184670bf6040a233c0b9218d0ee63968d1f174a119c2b086d711a2007479b80bd1e3a3cf4198814b077123461f2823308f6234c081800310ba234484948d3884624fc26983e508ce234c21085d90771) (ReplayFast.packedGroup 6 0x371c31286568557008476d41e782c6001c00d82cf0036016415580210f36000c4098869034e223c49b819503ca09c427485fb03cd0b3e35c8ef8855700ac35c907e847f0f341e38924834b051c2bd416382c60694848802b213e3e3c12587d3047e0f046e341a582c6006c35c908082c7006c02c8163034a069c7c58bb504e209dc13c8fdf2136051c67d80cb0992138c07482cf05923a6484c41a582c6006c35c907c82c7006c0b186e10db60c120b1c02b01d61be40728e571f1a058c24e8c7107a6091c4038a46829f15640a7811082c70394847907f213e395c0d28f8c80df0bc4638814725aa0c7c912401b803600ac3e5806f055600ac240907f1f1a092c0b18dc6855700ac3e5801b0556058c447401b803601bc01587cb0056423c01387c11095120601387c10bf217ec3fe9086803700ac3e5801b004e0c24037401b80de00ac3e5801b0612359422ac743085f2fb410c401b80de00ac1d381a70e563e3443d801b092a217c24784c91a4901be01587cb00de427c2fc80270f3646442fb43cf8e2e016c38e4209800621d41f4930b22b624ba037c06f00561f2c1e782090a72009c6fc870510ea1c3c29785ff075d08262fc802b0f960f3c0138df907e621d410484950e1e0fd600690c2879f0f3c037802b0f9617e41fa8163803e058a1e7c06f00561f2c1e780270a7237e41f992390e0a08242178455092a12044799098890300342ff910288ab009c6fc885d10ea21a429c8d2f247a336a217c0271bf221d438783f3092a10bc0069097004e37e443a870f07e61b84771442f804e37e443a870f041244043708fc2883f1cdc38443cf8bf201bc015908f079e429c12681a714690f3e20f8417034e0e9c1e786992151107e363874287eb08cc3cd8d59104e11ec2c684168787134c26a8ffa861b423c0b1c0071df901be037802b0f9614e401387051bf221d4387842e80df01bc0158f8d00563f8401581a70cfa1d0a037c02b0f9601bc0b1830d0a72009c382886c861b00ac3e5830d00561f2c29c80270e0a0f0c2fd909b000e3c221e1c539004e37e44448ceb0e0a11ec083846105a205c4863816921a10c3629c8027093a46346fc873312d2222442e86170901058e01587cb00de016401587cb00ae058c84780070bf63bf4854801f1cae0f0c2078df9214e22243cc83f52145058e24e81a710f60e9c42a406f9f1a17e4013800310ea1c3c7ca4061803a3bf202cc0591e7a0164030802b00de058c20f82790df245ac45f8cf10d5646ac0d1824922420cbc17180431b4a0c3220fc41f1e710f3e269827922d6250c168874e83d70f3c1e6919c82c717ec7a2405980b20184015806f02c607ac01290bf0bfe20ba0f5c02b00b242820b1c4d121410166015806f0f96018402c81eb02c6115433884c9225e220222ac02b0e85058e11986b702c611d43388813099244bc43c416382c6458c3f141eb83d61d0c012893703de10be2fd87f283d71be4269867103d6219c8bf80011d3e45dc92b848708aa10bc00385010ae236246c3932c83d709e437c8813104e23a48a991211d8a457c36181a303d609243bd82e300860c32268c02508ea204c41386f904f2224c8a9915f224209240d181eb05c6010c733830d90720c321d7c80921a1058e4088cc317da3b1202cc16300b23cdc030802b00de1f2c1d78f3b234e125478a824b0e49107e2fc89a6875f1b8478a416382c6016602c90930056018402c908f1f16009412584d080b30164030802b00de1f2c1d7802500521be423a88270a82092c20f4541804a000c4348383121213248978f8e883f000c663883f1aa608e410481a304ea0c0c0e3841f05c50ebe015806f0f9601842a0824b0df2394c72b81a5213e44bc2648666834b092c24e83d3100e209c5cd8183034a068c1d7454180563e321e9c8fd22fe0e2c1c4848307a612121d7c237047209d43f043a39cae363a02cc0610fea0ebc0128475100e092c015806f0f961504849805907451506015806f074600ac03787cb0fea018412583af004a11d4403805909a3224c2c1447d82664bda02cc3e9030624bc0e18495093a469c02c43af80c200ac03783a3075e42821e9c59b0ae613ec22d932c875f00742fd874c870710a401286d50006115c338887507060eba1d1cefb1dfa3c0401283a31dfe17e43e08f04874700946bd8d7f0df211ec338845702721b5426883a30af20394280800310ea10a433883a307a6166c23e85710a82397c8da47f59da600ac7c6802b00de1f2c00e800310ea10a43388b8b099244bc182cf8b1f263e3c0d486d480c30c1484183050fea3cf4015806f0f960b9c856802b00de1f2c915827105e201847f281710f6a42fa43bc6e11f2120de16b880d8e6e1cf413747f5860a1e7a3efd14507150c1618287df0bf23cd401287efa33230623efc5f9060a1f7c015806f0f960b9c79d87df005601bc3e582f113623d042138129116e3c7489881711bea134c7a247df80561f7c2fc87ee8fbf17e4037802b0f9617ec638922b05e21fd415f87df1ce11fd639b85fb1ce11fbe20b875e860b00ac03787cb060a41fc173c55f0eaa31c491582f10e3a0afc137873d05cd0c160158f39005641fc015909f005601bc3e5922b05e217e4182406189aa0182182c271214a0c1426a84d31fc205c485447bb882e22fa3bbc539004e)))) (q (q (ReplayFast.packedGroup 6 0xc6402282f5068601e2472d14f0ed10a7e2ae829f241123865d280770b0123660f292ac918b1d8412048ad886224fa2c0cd1f0ac20cc210dd043207a086c7e98255207222b4401421b84aa40e410d82a3884e160458b421b84aa40e481e903b0436403415188c51dd10a8e1d3801f054628a2462d039074e3dcc24e860b0ca646f429184231189182e81c90410c3a082a10dd03b04aa40e410d90310056223c3e28255084610c4797860b0015086e81d825520720e9c46c8b1710be44c48a188b7111e086c1c348d9a076108c2188f2f199a1e940fa88d9014211cc28448dd828e3ab467d48db874e0ed2305c14701021e9402280950c16043a462c8c5162d23663d2804907bd235e23980fb0f49234e29c870484ab0954821479f89b61e7a468c4e70925037e06f84f30b760442465c293028e33ec4ab916880db4734036445f84e2117a45ec08524761e3a12ac2552076189400385d71dd122460108ee89103141c2f28b0503491c6e2018f848d4721e420192711bfe11a42f781bb0b520e541d68141091d1a7619d83e284ab4d1412a45e985be220228ac27b0d390a6e0a380e901220a6c21f84ea8537051c076815b0536032a266c4d30dbd11466ff84690a9a17bc28a846f06da1d242404255a06240fc266862904aa17ec43c889084ab411412a9037005640fc20190491ee6093c2f4903d156a1c6c24f8fd3201a49c46ff853f08d2108c2a685ef23de113422882fa8bd3100c904900d0ba2209c5df88bc899b410412a90372062410c015888f207e41247b986a3208a234426685fb1195133612a90372062410c015888f207e3dcc82490410d464114468903d099a229a02cc2771566135402c44cd84f2134c26686df1e5e23a447588e310ce1f5c8d585e9073e44844e5842303ca33347e948d1805612e40038ee90e6640346e7915508c11cce2ae859e8d471c8c12789670d5622cc13b82790d461ccc7e99047092a214481e4733893e385212ad345207e17ec12a8733119740c48069047207a00ac269904925b245e410288bd800e3ba212ad03f0bf6410c3998435208e223c12a4451828e0eb426480870729095621a90311ee6412481e875109a6095482284cd1e5e11443cf8fd288a322f413886c311d223ac43391ab08a20e7a45ec147048233ec065825922cd133621881ef09991cce3998447111d1cce19380070e6640323edc4310fb50fbe824900d177e0fba451c43122ed21e6201811f10f100462588010913312cc12c86ef0d61225624e92e6912340f48208375208d223e82486232085220629d84608eb717dc8bf84d50eb604a243cc5d524e11dfe21880231cc10ed624e820a82db132414b8cfa825b108c3bf40cd874e082a039c33b09b20f7a02ac4c50a8a46f4205833b09c24d0c1da80d1019a0a1c03981d700aa04b40b6831f04851cce3998ee890ef007c15c4853842e17da26bc27b09ad212e0108ed2905f14dc985481f893a1c9a408c49d05be1cfa3fec62520b51fd675d8ef28fe742a43f1c0211e111f860108eea8fa7008477d479f84fa1a72095c12b02291e6613e8d688887110c785477b838640c2354c27b0d56349c354476f9fc23f7c4298fe68af715ec85045c78b8e40ea140c281214d1d36897855f234e2a2c39d83ce8e8719443128ffc8e67007c60c4725803a3b9238ac01d1dd51c26897855f00b91b1e6838fac8d73180c7a24221a3ce08843b746998c463d1a333c24b0ba1195e66189428c8b188c6ac46198496008c16f8ffe891b188c231432fa516259424942b38e1a22d46b485232286132473b848c841704dc1c441f184160cbc18082b303e1185e313909c8bc3189431390ce8b8f189c824459b8042355a227c1ef089d1646142828d069e0b0c19082d68b1b00840128eca8b17157c89782f124564b1c38f451d9cfe30620acc51d02b115ee31390c08583189c84641b18c4e41820a2c1b1028906ce16081b28af312e42c544698806171a1e5c5d907950fee1fd8468869f47941a7456f804e47ca240c4030c99037e24480de803705e400d447f893e15ba06ec2bf01b9028e1f480a283e7070c0f943cb8b1200dc248438d8a924c72195c6450e31016643291310faa0caa00dc01b0056428423f801b00b212041c6855f225e469c2648f91034e2ed41e582771fc90e36240847f003600ac3e580270f824bcc449838c8aef139c42880d1092a2d0a081c103216515ce2af82cf234d15c609c90b88903120400d90ac8a5f00348534481890214bc23f801b000e15c21c6c38d217515c67c8824b1b8e15060108f008a5f006c8498481003621da23fc01b210600ac240888f004e11fa268d2810f1d0276269809c8903006c3cf447f8d721f2a0f8c81f03e11156312909687a7109c1e6c539004e25a21e3cbc70d55058e00382ce8037006c0b1912f09920b9c8d3855f00b200ac1e3859f0bf20f341e981a70796115413b8619176a109c7ca44559eb615dc15743d39f12422484381a7240a11fc6fa43cd88aa41fa1e3c01b02c644bc8d384c905ce157c02c83c7034e0f2c1e68277071e2ed47c543cd9fbe3d6c12586668797051c91182cf008a01e42f0807a8413008410443c7892a1ca483e430580421c52167d2230b22141a0f3c3c90795058e0f381630056115400385f9059e00847698f050c4a0aba167c5f91832) (q (ReplayFast.packedGroup 6 0xb1c85488490bee0c8c0039157211d0c8e079879a813b03ac0728039082e4d1404686f9013a17dc4a188671986140429a842706461d4c19c85fd07520b4497982388753051c3ce91cf0ab2067446e43398a960e9c3b74323884e17dc8bf887303ce0c8c29183a90f3a0b443c88271067114d68668691212d140620b85f722fe21cc00381e70bfa42ec20b84270646148c44083a99fce2e2c76d43238646121a04ec4171cae42a4269809d109217dc4e688670a020ea41cf859d0af90ce646e833919f500e601c93148a0b1204237917484ab2bfc85840398bfa420c2fe8603268a095404685050a6a00e48de842303522bb201cc1a91e0233fc3e88f91217e092c2ab84d3016200e465b4557849612743fb81828a6b18045b983428a0b180c12a85050016194c8de85230846146e8ce909a8a0b180459884bb8bee1e1c84d43d3803e0f4a23ec3a7114a24ca12ac6030c02095404685fd0c0211f43fd8dff0a46100c1ba90d108fe3e6223ecb730bee1e1c85f4451892a21ea227c601212d10e63018f088857091c44b43d387e224ca160c2c120fd0dee311908c866b17847fe43338b62056a191c4d3084e1f8c1ec431980423c120b0c411072902363018161011a0c6480587cb111a427a18cc161011a1f2c3008319215242ac7fe842a86331784163c2c707a64332163c539004e1c1214dc4d3213505863008603011a0a6c465931506324a840b085372432452c7ca80211e0a1b84003909682c3433c7cd84270dc2058484e8021000e3c2a14dc08d058e0a6c85a90b11f1e42dc840847d1fc50a6e18c84d506460ccc29b92191f2a4334843827b05350cce86790d5211a109c1994323a14a42a48558f8d066a41fa18ccfe11fda3fbc1bd8fe8858f051c04682fd089e141c00388ec85371354282408d8c064c5430085fd217617f485f829b011a408421590c084ff000c00f8f0a84cb09fc45b408d8bfa42b430085fd2176023446585fd1fca0a6c3ad41ab8eb63f920a6c6352235028672090c2811b180430181ab00aa17f4050808d210e09940a68523058e3ed488391130fba40020a6c653029a0f8a163d0971fd24a6c211913484cb06ac0a385fd04ca46f420582fd087e0cec46e85d905320b1a132c00b011b17f4003840324e21144046859306d2146c13241ab8c06028485890cd2186390445440a18c06028400381ab0bfa0a6c2fb88b90c1506ae05089070ca2051c18c855711ba0a2c14c85fd0356102c163c1d7033a192c038807883570c642ab88dd0532051c00382710a4606748e782d102160bd418a819b0ef206ac48a891906e23edc33791148357250c8bc848709a60f1c8778f9f035643c2132c6b10b4209941b182bf058e12ec48742a1818e44420a6c43912220f840a68323022a0bd418d83170b8104c629a842107bd02860508651001602342f185db0bfa0a84201927108a2164c1ca89c50d6216841328363057e0b1c09884bb80ee067a150c2a121590da625d839485431de4005808d0bc6241c3d084230c06165445f81290a4622ec76d891107c23f740a6807707260a840cf81a116020da2150c27105420f1c16285a68f431de41f185230c061e822cccebf0bed02362cc843f06760234793459982b616623d0c5f722fe47a485f429b8c464302050c1471222155c30188dd05160a6414d890f08720db405087a08537180c0d285eb0535246e311902a923343947dc8d75222d24567d190d71aea43da2cad29b233a3fb2191c96b1a6a1654191836d251e1082305d0fd212243fc86c860b1fed244e0e8864a92230cc41f0490f85ea045a31bc5630acd176614580e10195158e2ee843f2345113e22785630bb603b2098c1310c6e043a17ec5d90bc613ac04841bf858e06fc17e826f045a1bca486ceb12241241e3288054920312746804285a4560bc46388285101a39c247dc72113b922f61b188bc91e70e9c47948f985be2efc5dd48f7804e1f02479c61d0105114e1d383e900423aba10bc3a7042e114a478c4e710a223be0a380868edb00943b6867091cb21e43cc45158a22169a23ec4db0a290cce199847c917b0dcc14388c4914f126c33b48638bb616dc2df80908d4b1a946fa47db80060fe23d1cdff0f4649c2305c4d50c150cd613d83348f3349c429f84690bde11323a6c01d117911f694d847d1771182e67b878711d111b601188ac889f16bc2b185e309d50ce62db815a80ab0154821421b8e121d3202ac25504360154223903b0c4a113a02ac05520920ce47e984db207e17f43cc9030889f40e410ac3a7010722dc898839d229e082a02ad0490436085407a904700aa3cbc218903f0bfa113c8184055a092086c10a80f5208e223c12a8055084e0eec12a903904360e9c58b885f10c61eb443787950a5217c43e581e5028e333403c808308da005c22280d509ca17d202ad03b053e40e41d3800b00aa23943054215842a40ec213888f04aa1f1481c4215a09240dc4778f2f207e4d1481888a722c608543ed48efa09240dc44782552072086c14f900d05be23bc4288495019923be10d9049111e095447790468f8712cc3e148efa0720e9c1b88e3f0ed10a7e2ae829f059d0176249849100ba0f3c2c78a8a91db0c6400548eb8922257424948538aba1244249850d09e616dc65a4343874e214a167c2cf09210c660a3879d2446) (ReplayFast.packedGroup 6 0x143628680bb0046001c43c85150c02023e7ca8f050496023c663451580461974456450d8176329c4138023108a09342e886010bfa430460c90bb0e364bc2267c6012195012e267804b203d11fe2188b168097133c23f901b074e1fb40258a671ed5133e23f93150ba621a430184c70c0214d2263c43111462c5c84d44c5a18633d4782447f88fe407c7b5824b098a40942ff902906ea001c3978725198d131626280070e491316456804b0fd911fe262847f0c0242c223fc02309420dd460c860108fd13162e988690942228c98a44a18c0649b2243c3bf1cc1117e1d390fe88ab21a458b90fd07f243d21f6c4290a510f3e3f28cc3079d0f8e2029208879f45e4084c2df0a764b6411d845f02110f1630187088727100c68f4339803a3bfa17bc00d02d212541688820847b0fa43ef82f68357180c0224163894238f20adcdf5073a0e9c84b412d842a3e82022c601008a04962fe90ba808b04941dd80390356011447b87ca808b0eec01c912f234e157c0b184c9082e056c2b99223008a04b43d2415b8a1a13cc06f85bb0b6e01ec022815a835717f484186010bfa06ac3148125268a178486090bb117e22ec4a18cc30bee219c021842706720e4c014823d0496292c5cd81830d560b5416d81a1055a08440e3827123ee067c90181e50f0209921c9c5410f350ce600382cb8a82306211ec427162e3e2a0d5c1250bc217f44a08795116a450c45f88bb268a06ac5e381810342430416590c7218643147c9823d11b235d2165cbc70306070c1658f9121262c7485e42cb800e3c020d5c5fd007204942f082cb0356085484a41ab8bc222d48a181ab092a31ec84942cb859600e211ec4270be1058e89791a70abe1c241e7850d02c61cec06f84c7000e34d2092c125254200e4223823c861b3afc7f4423d807208f4300837b0d4617dc45c907c847b00e411e934507260c9c30085fd061a435419c824d117e20a42e89028861b43041e28cc3061a250a1e2c24d1c2617447e44393a68a08f401c86010bfa13142a2855100e64d0c27080d104e243041868782847b08f431c437b86f6421a11ed345007208f4936435ba1aa0ce631190cc847b0c9c300823d06720cee869862321950ce645f882921a6409c3338f96847b18042fe84c50a4615142a880730966123c2648de309c21c8411e8323a1820c3631190ba847b250435491b71fde05547f441258c02049411e80550f7622ec8518f8d179a18bc1864163a25e469c2af81470ae61394270816313e508f601c84470646421401c8601064602844a091b7211a422c8438723047a0552191c6010072015430080a10646180405083270c1e19b2191c24d117e22ec414818303860c9c1918f9b0ba23daa191c8d50c5e05bc003892c824b0494853860100aa42243008039088e028401c84471f2e22fc414824b04720c9c86981eb85be409a092c1252542111c01c41258c0200e402a81eb0646049410a41ab8922123c0d585891bc50c8e2fe8039014213142a281ab092a12cc19d8aa907bd02863bc80a083d700e40f585fd211e0b2e25c848f097215e428a85b283d700e419385fd03d624b484e909721360dc411ec523098907ae25c811f0357169c2d986ef269904ae2a7837902550236483904a80734c5430086030bfa42fc046803907da0d6c301934503d613c40d5823c850b1154847423d8bfa0a143e5823d214220748dd423d89a617f42fb917f099d06ae3c3860309a617f40d5880711d20c8c1238183038208f40fa8591048a0ce44e7928f05961c4431584c31a8634fc35d8ce2847b091c0c081a10306070421a84d30bfa180c8f2819f0d3609c42c8823d00e21b0c3a7864b10ca100c1e285350cb62ba2191c4d3086a17f48f28243069e07d434d822700e20ce432583e5217a2e8c84941eb811a00e41f6835b0bfa4d141c9832303d64282191c5f722fe0c8a1c9c5fd0726225c1238c8f0fd2060c0fa89cf0382255c94780770e260f8a1f6c0390c0602341f68417090e433485485f70ea621cc7f6870f19161f2a243c08d00720fb420b84868647134c64587cb1216212419190a6890f17f42fb917f1286134c24387cb099f242c8504487a4560bc4138874e87db00e43019345011a17f485f83ed08ff17f45b943ed89a617f4301875b0bee22d48bf9159078a112c1a78591048e13dc0c081a1033e121c29183e107c61e2426743c583ea1fa47f242858c060a121adc5fd0c064794225800d0e6e0db42e486af05ae06fc1ad43938f0e201a19ccdff0e261202163c52308fd04f63898658813b212c7c6404d801a1cdc09e83ec807300e498a403d884e2e2a01cc601007a00e48cc804d013a0b1c83e908909360f12163c03d0072001c3f781e780423be204ed199011a003424a88490c06422a01cc03d007241fa026c601007a00e483f9087210a109c251886710e62e2c77c8007162e41f201ec0390672013430186010f96009c29c803d0e0a4332026c6030c020ce404e9345007202342fe804d0352079c0f5c6252175079e42490be809b0234003804d178e079c1638625219a432c7ca81eb081d0b1e3558fe504e20b1c440404d8e6e00340038393009a4ba490b814f04520764704836105d2287a280c73d0d3d0ea624a849b0a5d0ce601c92a08647127c7c642c78ab2237204ec6010c0600e420b809d0f96))) (q (ReplayFast.packedGroup 6 0x41fa0b2cc931e8104064158f24811f20ac392404b89aa0402016c02d0c71011e30083c4805b04240168047011e012a0b1c4290ed9023e096808f004a10a433884570992124c29189690c4e17f422f408f804a000c09683bb05a61f0436b808e825b10a40128162809700b4023804b042204b42188327085904b63008165025a0c9c852412d8c461e9c4a188b50bee13243e6915910ce124c247839b0aba1254096824b1736004c057421184220a0c21882d88507059410890ab0aba12445d9909c8423111c95041658e6638f425c84c9234e42ac3d3842c825315845d286010c0616f2023c047262a0094129878f2262119430086032199011e02381290c0242947fe816500c23062094c601025105ee0bd90b4825304a4108801d050642c477f84310bee219c58b88a0850704a4301801d0bee219c14182ad219a001c26342ad9146001c29a42839e0a228c7844267a17e228c85d4211983204a60948181003a084413385fb0506001c15691bd0ca6102c34084230a46192c8ce8f990382155c84d42ad855a435430f90c6855b134c156861f212a0e9c5338f92855b134c84e83a714ce3e6a141cf0b1e12187c2698f0306ea3bec1d3869110be21948a191791a0a0e1a133c5ff003a3c0485f84d30f52085e860861f217108460508603038e46f432984230a4646741ad41c79e16188c782412982520606300910682531e3c898894522f2000c1fc847d25ea17ec86a909b0c3e03f48634047805a012c0238129254105962fb886708fe001c84741298bfa17dc85687870941011e02392a0813717fc8544047808e007468f83e5174a15842fe86030c0216f485c861d219a3c1485884d3056e101484b404780062e9421185611bce17f4301860108aa113400385bf0b0100b6084802d0096026c094824d004a03ac3af8475198e20fc6a98627104e010c10882ad0ce22cf42648303065a44bc0234129805a026c01287c1099d00b6016842d009600b40b286510302007477e8007211e11fc8988867116e04a47fe41818f363064094874282cb00b4853409b81363cec025809b005a3d0c79c8213049a03ac0c786250fd622d42fb86ab0cda4564433832d030606041088303055a094c3b38df500420a0c26588351062059440c883b0c66071c39182e282531be412680eb100e209c0c18181167a362c108832d06060ab417180430745026e04d802d009604a412680eb2542009423a8cc7107e354c4138211055a2cf4196830300861d7c31380479d0a011a094c6f9049a03ac950802508ea331c41f8d53104e237c10882ad167a0c0c196804305c620e464187fe813700b430190b3214e1ed4868402d80960c9c0164031874e32d4904842307ca38e2016c02d0062063c79d8f4302523cda018c02d0062026c05d818f025242dc10b8207a16207762fc90ac82530e9c12683eb09362b0c1aa92cb10ba2164265882911662cf41588d8a813742cc01680310136077486291bd0ca6108c291919d02510776869861f115204a630190d0813742647838041803a11f2018c02d009600c4020809b1ac242bc84a860306aa431a04dcd1f07ca02ec499801d1dfe0d5421c40419a3e0f945d284230c060104318909b09a618ac8f74031809600b468f83e5174a108c4929098805b012c1938129009600c41fa8f3f009600c41fa81291e8609343818f470e46001c0ee8ecb0126331c189863d18a600b4133809b13a504a6025803107ea04a4857804b00620fd409490b3049a13bc00381dd1dfe13d4042831313a6314c133809a8253012c01883f506be10040258007049a081c018818f1e1604a43008f0482531c8c30f824d086214f429581290cda1aac31984fb09a60b6c0b24401809600c41fa90c50802001c7834401803a070c5e38cc68063158468f8dff0802101422d8f431e7e3b2c049824d0eea00c4168871c88b715846ff8d1f080a0f9422d90af1dfe42cc27a803f049a358a22dc5611bfe0d7c2b08dff1a3e0f942028cf508b61804262445b89461e1c41943f58c021e62103c01d040d089600e8ee68097012c31c42138c023d02025c04b021317f479e404b80961f2c10981090ba60894169852887db386485042d390ba21a422d847f074e21ec3008917092a0fd2112c5d310ea089416983ed213a145416c42258046089424b8601011f425c2b58007011d125e01187c0844b423c28a842c8213084c02587cb004625143f28ca7104e174c43a8889044a125c08483ed070642da084d09f215603fc0848fe0892f1f2c11286970ba62174434845b07060e9c43d8917092a040a22dc47f085b180485242d98c02433a169d0ab0c323e32112c5d310d2089416986012162119486685fb21750b4e0218697004625143e685d310ea1dfc4568777095210b427d845b1cbe42442998527109a3e3c8fa80070496129c8b28efe844b180424b90a48427012c3e5821300464a843e086010249084e02587cb044a329c41385d310ba008c0218213049a2cf46c58cc7107e0b641698211055a0fac84f8e5f074e480c95b891724e9084e10990a6844b012c3e586010ba622241128f95092f008c60c86252541089624b90b1219608948524497804630641428625000e3bf48538497213d012e025850d8bfa4082025c0230096143449983e51f0a14a630085d310d211fc86786191f29) (q (ReplayFast.packedGroup 6 0xc86130849d074e0c3c4638811063f43542fd90c084c33b4c16d8f6a816b02d424e8261115e0e9c4018aed1ae225bc196842309920184076c0ed0bd60692156c697074e200c6b8830f0992099c001885d070a0fa4972426780c200847f088ef0559098646d80b59da63e6c05a861f0c4e188c7c98f8d1f2a02f41348f5b08824b0c1fe81a4816b0d0c05a8f8c805f091c017826104ce05ce0b980cd1f1105ce066817284cf03cc001879b1112209c28f8263893a3024133901d0a6e40aa130ceff216e420447c901e82e73b4c7b588f91f3500be123802f0642402c16083a7067205cc1318261063e0cb458c83c91f1905ce1c0862b07521b541c4817321550ce61d3844300c21cd46a98d5714520e0c00a8fe08643091c13483212102441c27688b92586110441383fd046e069413b8fe2864309a41c088af093a18ac7c4826304c202f418f8f5a84d301040668f3b067211f2066c49d115d010676980411e2900be1fc802f04d2420c1d380cd04c6098418f90ad1f2201647f240cd870218ac105402f848e03341318261063e0c840178eff213e166c7f1402f8cae08dc13b8f5b1db600bc7f042ff9db63a3c7f0426984d23e24840849d074e0c3c436426987f2091c134826304c217ec18f82ff1fc605ec1d384fc85ff02f43c68fec84d30fe417f8247070218ac164867f031609a47f5866f1eb50bfe066826304c20c7c2028eff215e04de09b82fe880b02f4200431fa5aa195418f44019fce3d6c7f78edb093a005a066c3810c5603321fcc34307890c867c4908116323f7218fc2c30292045c204917085933e3c33790b284d30c7c13482c9057e034426492fc863f0c8418f83150c9a1bec08a43f591fa0fd477f8b1b1da50fd647e82ff00023cfa1f6c55d0e610fae30b908e8797040460c43c580c230621dbccfb00c10ea614090d32166429c78380b587d202d2104d0a704123c1a1d1d08f084e425a1cbd023204e229c772406d886201b2083cefb212a041c80d401d9df6007479b4377828e032a197d0a10c4242e216dc01f1a5d0a6e181894d06da1d22133d231259a42aa109cf0503de3b2a079c0f30ade4072030c58d00c23ce2095c36b025505de1c087f4820305dc08041fba3a61b1a0d5c5eb11ad06463f0905282ef008c39241658bca0f2a067c1ab004901160228024807300e4012406985e205da00ccdf9111233aa00bc61f0ced005626482710f161eb44a387bd010a00541cb8019002e064406a80cf00d10056138801d0f161eb4042874d00d6064409992c5002901b600e8b17010a01b20abc8790972167c1fd811f0b4e031471e41358d0211a2049c24f0ba1023e02a802d8bf240fa012c60100aa0424300802d004a024c1738327011e0cd409a84c90f66059209ac293048a124c0868088811f023c7f4808f004a00b404982e7064e3ae40fd84c90926148c5f18fe0812700b4012808f02ae024c09a87ca83f7385c49e4135824a008c09a808909920b6a09ac7c11fc1024e016802502ae023c04984c901123fa4047802d004a055c04984c90112111c7e4848d1fdd024e0168025011e0494223893d10be219c8ac8599052616ac3f4408f8c0649b401284db011e0eec214890910ca1f5404984db0bc21eca049c44909b602cc01682e723ca0cbc3e59349026a2ec45ec8bd104e21aec1208bd70bfa3782047c4db004a023c0b284db005a0b9c3e5802305b5023e0128447064e136c04787a70249023e26d902b08da433a012c0251e7618040478025213e46443b24025812607ec01286b90dc63d1a012c02503f6024c04786b90c0200b44d8888d0f96322c3be8f22804b180c0498f45042607ec04980250c4a240478a41fb8126023c79c40938c06024c047860103f5059685587a72149024e26986710c02134c35b808f004a42940b28431066a105c1d491ee811f4c54300808f004a024c30182b11e8a2ac442440938c06009404990cd09a60e9c5338f948127023c049801d04ce134c9364267886214ac3d3919b219249247854093811e22b42698092811f180c084802d024a10d42fe90bf09a60ddc456852b0a46008c04786532045024e32290d4804b024c84880931e6e180c13380930c02009414d8671115a43ca133c0932122024c79b86030c02024c13383132136425c70b88a28627425c311909c84cf17f413342d38eb63f7a133c02d086a024c14d831305a6023c13342d3966246f432984230a460b4a049c09326290d7e48d902481271804049432da32a3f82049c6030125099e45690ba8127024c1338f4503f743340fd90a884cf04242fe826685b719c445690a484cf134c33890a082cb1ecc2fb886705b5024e049926c81ef431c30e90cc8127099c2fe802d0126100c18187a31e3a0a4c1d1802d0526001c2018c8f048203dc389832d1ae5024e0b288bf1176024c3ad8f20812700b400380930856060a133c5fd06be099a1d1c8970f0a0e541fd926b076d099e13383750141099e2fb886704cd0d7e0168435000e023c3ed432d87ba04fc713864a82bf16d40af40f7800e100c07b929107bd0c4e231901a860745d42f7850485c7136c603911e805b00b49a242dba14a42a4451909e85b33bf43128f0485a7146c84842b7a12a187c84e42b18d323d02012c025211d0ab685383ed21510a0e011901e844b008c1124211a332) (ReplayFast.packedGroup 6 0x43403c409f8586074434289591226087c20c841b0bba027c33a4321a6961b343574035887600d217bc013064e0bdc00290930af63e4478090a107d212b217bc013064e00142fc8335042a0bda13ec27d0f610bde84b908f02621f0215cc1b3054a06341b981de8313096c17240b1831206d417282c280270024009407f8e46187c2b24013800a004c03f8ee520360e9c22380f3203a08ec46640ab803e08140558a2880ff001403f9093074e21dc78040ab8f9a132402c407f802600142fc807f074e0ae422380f280ff0aac84b87c105ed016608d848f0926125429180b10db21182009c01320360e9c02c80828027001403f865100260aac17a821480270c240028efb00262efc1238813048609041a082f904e20c5c97d819480ff001403f801f1e0a17e4780407f86121b5c84b40139df60aac7c58205177e046c3e68813015602c424a8491091e148c2648461145213fc0098eaa806b07dc01a807e85230a44190432f8922266c475432185d6091217ac35f003e071a155cbe91df5098e2ff85f9217d035620b85f9065d02de13092e8805f002419080b705ea00bc00482ab01aa00743cd88271f16426469c909304f2160a06acf8b21323bec12780d52036007c08d82051aae224c3e68fdf213602c4131862a81ab3e2c84c824f088e18ac848867f01aa3f7a155c2ab003a1e6c413908f1f16426477d8f37049e34e43388d57002a3f7a155d08f1f16426477d81311d1e093c3c588271aae354c44987c91fbe09c484d85770c5642441f982ab20350ce627380ee86173c2c00f902a81ab42647c5824f053e18ac84882ab104e1f3c8bf8b230906035434a42ab828e08dc11c8ec504e20b4484d8cfb01964b54271836b01d1069622092c30e6206ac0d24269801204c20e2c2ab1fc104c63e9908e816f002405b41138e3e039c08940b7816e09a40179095038a04c417bc447211d071677d81c505ee007400f901b174a347c2b0843f0616196438b871d0d5a0d1c3628e3b21250bde001909310fa42420e2d095211e04c63e98138816f00bc83e802f04d202dc77d81310fa60bda098c02f067102de01782691df6424484e9095016e423c7c585e920360ce400e8131212e424c2fd909b04f2134c26b84cd121a3f7c47481e510ce44ac66641318bfe210439892c30882426c3ec91ab026207140d58fde86730adc60c4269801209a4190c02f20f909a601782f500123bec00684950642008400f801d211e406c134882d1d66158484882470a0e19fc7ef432180062224849800d092a0c842fc85fb07ca425c84d874724ae2214847418b8e6e003413092e9242e062c3578517097e17942c2846f0cc64bb2190c73725d2485c0c586070d5d0bd601782f500123bea17ac02f05ea0024849409b81360cd217bc01f04d10bd601782f50bf2002418985f71d1e2efc13442f58012424417a8021211e17ec84d88a90bf20c4a17ac00318320c4c42083ea84d3423c193901a84cf1afc85042638ab62342130c61309f102d613b894e80833e6c4178f8c805f02d40178041088e3bf410a823f12660efc73a423b87d23aba020c0b5005e01047c4823b088e1cb4108423b874e04dc33790852112003425b84b3210617e42fd90870e12406400f877f04763cd483f855b0d3901061d38261088e01041d380031cea24cc42e83bf07e20e247c690a3092a12942974261874e0d0c0208c1884770fa40018a2910ea2174264930b070a148c8994041804201840798f8d0ae644bc0208fe0840f0bd496a40b5816a00bc076821482073e6c3138f8c81db0cd4072c5f90af502f60798c18816b00bc05a8ef9017a00c40e3816f0bfe3c248af88b9104d02f610a802e816b00bc1d38343057200c400f8059a4f20d7a020c27709920532017c02f00823bfc7c79081074e016405a823f003e1b9c84f40b592de24d424a84a507e2040a02cc3a707020b2409b90af0352016484f802107d2098202cc381035208ec0bd901f04f2007c6a982471d65010601780b5074e0394020849d112a01646b886d50eae25bc2648fe10846018407680f280833b4c1038f6b0082341c1314041817a01047ad42078702007c5e9893510ba0fc44458388808316040a3804081cb0e9c07283b51da503961d380e5070204dc1038263093a0164337830f04ce03cc6fc8e75111221746048385077a1bfc85390a12152407420f82f684cf0e9c24e8d710996132418786f901d6099c6fc8e75111221746048385077a395c380426780c2008413390a31fc2429c2fa8e890019098e1c08f8d1f2600841f481a904c3000c42e8384840f0e9c103849d061e08ec4638205003e2f4c8bc8e7510ba302421183850a460f941ee423b874e2e9468f842307ca2c5c8918384840f0e9c1c08f930352082a0b9c1a508e61e92017c02f1dfe3e3c85b9081074e05cc80f811b003e2efc16f87931452209c412823b026613242928fe282e70e9c8408f8f02e6402c88384ed04d24b0c22083fd034a3f8c13b814d09b605ea0b9ceff0686427c0108739040d00be01780b59f1212741d3830f119d00be01780b502e609840798003126639d444483bf04c63e32130c0bd019a3b4c7b58f9b1eb6081400f83ce82e705cc07980031112098c7b5888d1f1905ce0b98261093a093c1908f0b1dca05bc783910d0a7629dc78488fb1e01))))) (q (q (q (ReplayFast.packedGroup 6 0x148c5c482d9050a028c85040bd802a04dc0328009002618ac31d80bd0262200c0e240bd8c56306416c82670509019600285f9002a17fc00480130c56063c8568f911e0202f404f80f300d21afc03240bd80c201a435f80de8163095c19f409f85e23adc96a80b080830054020809f017a00240838435022e001409c815d01ee0a9c95e415d983222a409ed029003e3c2209cd09b05561f6a08bc015008200240098435215e407c848800507a63bfa083c25f000a3a2c12186cd027a1aba04fc009002618ac08b8107017a027c95e88491f31027e00480130c56010408b8107017a027c0668b30813f027c25d4117817a004c12a90af001218ac8488677000a3bfa083c5fb1f22010400a8435017a17ec00480130c5642b408381db048e00145b983cb02da0e5c1d88f00820f2dcc0b340bd801217e40208013215a3e4406690928083004c02080bd002a31f42fc8009020e17ec20b81171f1a236c8474117882e045c002856f0e7204e48614117a136406c1d185cc820f427c858901f2122009c39c40bd808217e405e81070012004c31584170bee45fc47e811721523e348dc90a6822f21ec84d877d212d041e02085f900263e3c84f90b3215e42c458691431d0e002484840bd8bf60102058ceb7245631c4178811704ae0d241524041817a105c00a804118fa02c205ed0a1002a01042ff8c7d026e097c00480051d16090c75b80f3020e09c40cd8711017a450466a40bd910e077c1148675084602f40fd83cd1ed502f64a490b880cb0fcc80d4041802a01046388013215a3e4485080650163001405e409185da0a3c12240699f1a429c20790a880cb1b2431083f3093e4312020c0050082428407985708083428402084170595010600a82f12456095c12d818f08ce01a43b582a500de01842b8403384be090c745819b060e1d2c2f1857e802f459c0694015802a0244020801700663a2c13880b10bf217ec0328f9b1f2a3e6434889030999019600b85fb01223a2c12f824306820b44002849d074e200c1878f0921aa3fb439f88bd00ca231a058c3a7112a3e42019c0150122005c12f800500263e3c85b8eff074e04dc2fc85fb02f642c43a8879f1fc63a2c12188bd051e09c40e8877112b206840c280b10c222f2c2d18c6d00662cda09bc013215902460098041002e0024848909d212617e42fd909721361e1c47484cd04e23a2a00ac0050122028409b8015074e17dc10588fd093a0e1c76983f11f25005600b825f001204dc0488f8b213a425c84985fb2136134c3cf8fdf1d16090c13882d1099a24345cb88e903ca14ec433901b073e108c6668014826f002404880a1002604dc8574091800a004c02085f90012057404882b721820e9c30f88951f2502462fb809107ea424a048c15d01221d6c200909282bb42bc27681379dfe04dc8484017800a057400b80130082002431581b31f363e2c7ca8623013d06ce0d980cd062506ce04f8167002a05b64248c1912b6426c0b682aa802b3bec84b8f37003a00520b3c09f05a5005632f8015115905760098017220e0024164909081bf007484c840f2135005e00b80df02ba3e5c1aa922e82bb005c06f80cd0081037e00486d6813f05ac37b8b888123069439892c308ee161c16e863680f3052408b4041802601e4020909f21563e3424e809104be090c00282d11dfa1cfc80e8efd1f1a12741564091800a004c020909f2156429c03c8f8d093a0e9c4018b1d06aa4b2c4588fe110ba42a4264901d00060a5c1db404180f2027c00280911da602740818e1d008102460488079013e0014004849d01be028c78540df893a3a2c12f824306820b4400280130c4e14dc58392af24b21c8444183530d5e4c0c437826126163c0c0e8864f1e0218544ac409f800a004c805809104be01e477f83e9013e12541a982a90e423a2c12182c506820c6c16190ad036a25640e081cd118242ba04fc30500f1024603c80910026002431586d48123004c03c900b059101e6004909d07d60014048908f0262097c00990910a6e090c1688df91112241403c92ae8123004c848862b0e4e423a03cc4951b9a1c2a00bc1dd00270014009801700db0bc42af842480cb07440588958802f0024009832705ee004c002818f00f20574745825f04e2090c04f80910c0a0cd40098189000a0e3450981431d1609c403288bd016225640e88d8513ce4d2c1a98495002e01b46a88060802f42ac77e8017214501b603680df074e08ea06fcf031e120acc785406da186037c782406580260624002838d1426050c745827104be063c15281b300ca0ae498186ed12b20184320861b0742059c1048f391dfa17140364209884e08ec109885a82cf43347ca827d1fd1024684d90970746423c84e813102ce1a9473284b309923f7c249810d0121027e0098189000a0bdc03c815d071a284c0a1825f04863a2c2fc819b2696027c45e90a11e0200847c890bf04fa3f920aed0d321a242648538f0700420fa485e85f9219608840b384270aaa1d444c8899b0992111447a86131a45037e010867722b61c3203cc00505ee004c0c48289052201e4745825f04e217fc19085fb03a225640d081951026219c84983a70736428421390ba80f30a04104909880cb097c12182eb1d1606240ae82a509160ae44ac837326061bb444c86410402037c30d849300ca) (ReplayFast.packedGroup 6 0xc4c0038001042504ae04d8019005e04dc884812b02370064047409b8032023c04d801b034e00c40e08e031002449c0c981e50f5e44c4403879b0236052439a8007041e0faa0a4c09b0257069c01881c11c062004893819303ca44c48e5827109d1046e0308217044e354204dc019005e039400c818f005f00bc06740798b8e40ec12b86252062180482140318032023c01880790466006404d82570236033c072411b8136095c0d5409b806201e419a8601010a092408180e3013500c603c80190142046c02a8031072649c42018dff0a7e482432582a90a9a00e4883846b04960ae488482fb172a0cec138926b06d100c600c8079023608cc067811122120c4c0d38031074e441c5ac82ac82370c9c0ed4111814200ac1c9811080f3052400c807902560dec1939107111e02840d9831324e2100c6ff853f0552192c2a682b908d60cec17d88bd06d2143c08d81668367006403c812b029206961939107074e2254154414980f20c9c0e441378142018c0d2412b8056111c21a8039209d01e600c80a100f20cd41088c71245618ec143883681cb1ff482940798032023c072801b035500be4658024803300bc05081b7003206cc03c8c8b026e00bc050812b029206b400286030012190c10d85fd031505261618299029245c2095c13701420db4095873d0c9219342388009000a10620dbc137066a06ce3008078826f04dc03c80050ac22e942c08de7028e052c9a8413780f2002409b81b18c020c4a09bc0790062060408cc8af093a18041544079802601e40028009023206948288f310e2a11f208cc0790026002488481118772414203cc005002606440888085005e0284004801902320de409b8079058504de050812b0e7a192432686890831046605085f90d160a1432583e51265006600281cd03a600640e841118026415a035c55f0bf20172017c013005e06bc0db9056805f0dac1b9836300260014017800900d60a2c260819f0c02080c470820680d70dcc1b18f771dd64144088910904022e942c08217084604cc0358f308223069479880310e2a206c82a402f802606cc01780858362414a017c013000a06cc1b981ff042e00bc0998f3120a63bac214806a805f0dcc0508005036607fc10b801306d6044408c8a130b2e25ac4af86470c9a00348d3800903823af4017868120aa41ac36a9072805f06444d882d9010a00ba088c0a1000a0dcc0d981ff042e004c0c892530222148c00481db13620b6414282cb031a070482a87f9124e0fa409b42cb857e4c4a10bcccd12a635420ffc00506e60d8c0ff82010ae6076a0d9c00506e60d8c1458603033e180419a82030ae6051c67d85d905fa13ac199850681ab43ac0719118814306cc2fc81b30bfa0354050802b19f241620d9c21701aa00ac0d98b7285930e9c2438932858f100c2588394857337fc20182c68057004c01542b7856e264424842b78922124c4cd80368567076c88342ad86b617ec19142a99f2a188c7cd42a78c020a962fe8322851306b40e884990e7a4a3a140c091191e225c18a849884fb0a640e84137892a126c09b40118022123a133c44720a9098e24a849b001a417212dc039206107c645b91270f221aac0f891208493092412bc01b0159095623d81da8493178431385f9218108ee009904883bb0b54124823883b717fc2fc81ab258207240ed80e3217d076e0d58013005907262fc81ab002640fc0ee81ab0bfe17e400d81db0af6428485f81c92181076e2fc85ff217e17e40ed81dd0356006c1ba9083042e1172110c0131ee50826300905283bf1f6c82f41db8dae17e4856826303b606ac2fc81df03f7004c00d903e83bf15ec1538f9083b706ac00985f9011e006c45490c10dc642820dac013207106ce3009056835718040c7c5f920ad0616300905082f7241c81a416da0b64164479905081ff403c07f8fd482cf0f8495d83de82bb29e41f0415389b644c4471927d018d04de0069074824f219c73d8e3c824307dc721411b8a5a17d208bc1a7074e4a02083c1a7074e1cac1c48495091e13241c78d2504e2217c909824081ef10342e740df89ee09140698cfb02a20be205ec7312586018c3e385510a8a0ffc259848f018a169a04bc0730a8a0cf2007c38d028e03bc27284e105f6025c00740ad8026023a051c2cf028e0ccc2a480ef0912138417d81ab0a860e52043c0130015010642884e711a2054c0438147235900ee7a4889f1e3d00be01d894680330de403c4015849e12941c5918f10ba148c3e888290241004e002802f00260054020801900cb097c03280091d65019612f87370d5e00340028c7d02d20bb4004826125d20744376818a8033001403280a30012004c31588af0031028e00c801500ca10d40098eff203e3e3c859801f1bf2217458e40198012010400a8065086a004c051862b2132406c7c582ab1df60064102811b0762148c3e680ad048e035c7ef8127048202c413881d125f63352051c00900264242034c2c30d0a244a032c00500ca002400980a30bf618ac05e80df01e601a41f987411831037e00a80a30bf6004c0048065017a18ac0c7922b18e20bc404f82d700c234d408985230ff102f684f90b12122114c77f40a380120194009862b014603cc001885d183221ec14240a3826e002403280130c5600549158c7105e202f416b8d350226)) (q (ReplayFast.packedGroup 6 0x284938815708d217bc3328030807f006c02f403b834e006c0008bb5173609dc4028cc31fde0cb433383271f91005e00d837b003617fc00b803b0c4e17e406a403b8bf2438200bc0a1002e17fc0d3800108064824961800724e2170c21182c700760e8411291a4802f006c1bd81a7000217fc2fc894b002e3fc492090dc802f069c00b92db2115005e0008fdc802312540068ebc80030044000801700ee0822000c001047e0b22000c0010022005c1f585f903f60612008c0170022039495086250022005c09280e4802309240098017011a006c19a400180120214050803f082210340338011002e00043e5803901360824043409b8072039401380390bfe417c469905480230dfc2708010810f021400b80e4810b095c033c0170206019c00980a1007e104c00b800101e6171c0d38dc7049614c4160406780ce021a03cc6010669019e3008017066900fe050809b010a00fc00680090c02005c00087cb00f2019c81840798142006c82990570d2601e2042c03f0012026c30080170002001c1ca83a1010a03cc2e381a709a1026e004801701360cd400b80e50036015204dc0a1007e0e5400480170072180c02285fd0526124419a81b903c100fe00b803f066a00fc03b80170c020212043c017010900fe01f81db007e01dc00b8087001200e48294087807e125400b8001000e1d048c880f30a721fe201fc0870c4a00fc050856b092a005c00080090f9601548658f9511fe001c7824087802e4a8400b807720a500fe25880a1096a0dfc03b8495002e18042fc86830c8e192c0e0803f20e6005c00081790f960284300856b00f3009c7bb875d20b900fe3008001201e1c843009031014215ac0ea803f1dd63ddc82e904f049e177a03bc01300ee006c0474077802e03b2033c013002e01e202fc6d70625005e050801700be019c961860100c6100c043905080cf019c0508001002e026c03b805f2125026e2fc801680ef100c29f85c309c20564163406783b6005a02fc01700be019c1f080010a464b0c23e809b00460a0c03b8f6a81373cec78a8077874e33f2033c01700be4b0c2e184e107be10f400087f080bf0e0400b800101420f942058601074e0e1c42e800b0026403c5e98eea802f017c00b80010142019c189840324e2059c23585e507f611a425c815c80cf005c02f80011172204c03383df07c2059c21185b10bca2c5c576856710d212544288077004a223c88481a70f6e06541bd827906b501de002807680cf0e9c00b80010136028202fc0170002028402f8313074e019c04dc3e508160e1c42e807786be2f4c0e34067802e019c02f831307be0f84284842303762bb4270913a80cf005c02f831300ce0f9403b91090026223c0d383a710aa0e1a03bc05f002e441c08c831280cf005c02f8313000202841f0850902ba162445c88070c9a191c0e0846f00ce17f488440678026380c447405f802e000405084031bfe0024284888f0062057401c882d0b12058488484810742069c0e09281252d00c60508dff0806055c08f85a9037611a41ca8019875a0a6a00bc0a10062006400b871b006f002401c40198062006400080a10bfa180c97486f30c024774946836506da08b41118d7305e5005e0188601002e00c402f847b0c06000401b862b0df900de23d8039000a0aac84d8f8b081e426200bc03701420ff41ed803100be11ec01c8603000a0064261806710c61364431844d00ee05442fe83b3002e0a2c06480c30de2148200bc5fd0142005c0d7828880ef02842ec80b10a2617f406580770532026a058c5d90142034c14c85fd00ee026e3218da906a20b0a03bd2d10575005e2fe80a10002190c0cf928f002e4ae439e81f92251019e0008293191e130414088971ae6273c0fa844d0d6a176c033405f8002028403b809b203e156c1ea805e8137028403b840b088e3bfc00f809188fa424203bc3df006f00c400c80a1088e00e42fe864b252236a409f8d730c8500c622380310032000405080370902026a01bc0a1006e37fc04d40378056028439b905d20aa403c291809b000e0024775817b04a23dda018c01903b602842ad805f092612441ea843d086e00dc334864e803300ac00080a1088e00640e681cf045200e48188eeb20aa403c00f803100e711f482840318056028420192171eee0ae482e4019888e006401584470142001401c8007012100660508019007e074c00480010136180c0188601030e067c00b92d703f20744039807701ce0cac1ef4073814217642b182fd00e5005e10186b506c60d3400b409b80560284048d05520a2098c457403f812202c40e84031851609f200cc1d9062e0c941b0871d088e00e401581db20ae17ec50f40018136000468f80a1080e15846f38d61174a111c28383310296076c22640018236006401780010062069c0c740318062070408d817f100e026c000812b003200bc050803f1e6212ac45c8271026e3cda01fc0310382046c0bf880701360064017803f1172414400387150f3500fe000809b014200fc2058148807f028404d80010062070408d84ab04e204dc0bf8801224e201c3dc87af2262064c1f2803f041e3bea0c9c09b0002052690481da826f49c42018dff086e1534170926b072a12f423c40018256046c00c802f006207041589109034e380c400880722621ebc8938193041e) (q (ReplayFast.packedGroup 6 0xc37c81568007008c00185fd2181000e00190610047000c0118027016200c2011c0270062029425c91a7203a008c00b40a589720832013c007088e12e48d380090b3e123c2a38553014a0dbc03a86e900fa214405c9053004e2ca2052c009088e12e41ca85470ad602942cf813b00fa469c2a986e910a202e41f2852320a603cc09f40b9808a07d4225400384ae12e424780070992000c434839d07420e541f28157000e000c43a84b90922148c78590ab004204aa001c0130006078482491ab1176069c8a98f11017237e488e802110f2443a0f0c23b235622ec0d3819504e21bac84640038bf6000c13f8f0d205e0084399910483a7000c43a91550255073e8288fd51006415201fc1c1007d07267bb905b20aa202c45d86290496060c5de8007038f061482841b9977a02449808182836f03fc407844720a5044638d81108367111c003800902223ddc775903120b2021407f8bbf1176403c5e6873320b9009e0138e8c800300042eb41b1800207c20d4c001095906960008660832f00041a141638002058a0c9c00104c9020e0008082830f00043ad4185800208520c0c001041505fe00082ae82f7000435e4175800219e20b5c00108b9059e0008d8082c300040b5415f8002340a0aec001172105660008d7482a7000442b415180020b320a6c0010d55052e0008b88829300044b441458002256a09fc00112a904f60008574827300044a141378002250209ac00111a904ae00083d6824b00041e8411f80020f6208dc0010e15046600087c48223044400cc8e510f2100c08f85090a7e11a417d8019058d04460008403241221e432881352026001c2fb8bbf1de204d477a410980020ed2081d2170d12013206dc0010f0502be252824d163a217442c87d1105222cc6b580af047208dc35080db02e903fe00088be81f30004337407f894a01fa076c01f002d03ae00081911831039e08a815f021d03960008d2e81af00043b440d580020f1a069c00119e1030e0008cca818300041c840b180021d7a00ec01d002d02ae00084ae8143000445b409b80022122048d159011b000445a408780021472042c0010bed01fe127807e80ef00041e2407380020b6a02fc10900be3cc2033c8790539019625c8e3d0b3e0eac35681650151017e000801308ba023a02bc4db04f60532019ce8b04be0b942fe8295051a00cc0a286a680970a4c745403f8002065a01dc001111900c601885fd00763d4400088bf007e205c264912f101e3ca201fc4471e7100ee30080318002306412b84471cfe3cca00bcc190003005c300801700021894092401780020eec00b818f01c9000600082550002180400b9055007600c410692a9092a1324394803b0062028438d80010c0201da018c03b0002180400b805f007e4154184803120a100fe01f803b0002180402f804a807f000430080908003005c00082a522110006000803b007e111c01c403f80ae00ec21a8017201e0194003803f1dd60814001917910d20212032c0170076099c00b90510122005c0508263100500060008065002e498415440018076111c0508065001200047c581a910063e3a000c0011eb5019605080570002019c0398065010e002404686dd0122180c7f686c11fbd024600b80011fa9023604380570076019c21a8073014200140468603035222bc09c408d81ae005c0508011201e3bac9758204810f015c01d8067086a01cc0028eff203e007c004809080e7019c223803a80cf005c0008067061a18047ea406780ce01cc0048b19062501ce300806708f6005c0ed910880cf0a9c02b803b002e4154193808d221217fc0028067000621a403983a700f300248284073802e0ad40558ef680cf00ec02f8073064e060201dd2a10075015e043805700ce033c0048603000201e480c8fc92052406c13d83a70cd63daa03cc0090c0600140008079027a0aac00f835709b60e9c77c8d2505c609ec07c886480f3000423e8fdf20fa426c3c7827b02a6113a039c60105e9015e033805700e6033c0048601034a0c4a039c0a10726111c5d28423077200040508fdf212206a43d540578162019c96f809b00ae0e9c004908e80af01e437c807301d60ad443288e70faa136c04d907f09fa09ec17180c10d860c0400285ad00c2015c2f340b180023f8204dc0cf00cd01ce0398087a542019a03cc07900cd01ce03380a100e6100c0049209007101ce033807308fa06c2039c001088e2e94211860308fa01cc7fa8e6521f101ce00083c3127d019e033803b010e005c0048072810f005c00080a1010e02347ea847d0096414482a855d1bfd023600b900e810f005c827801700023f5400b808725fe40c400b91090b96209c88f80170bfe417a043c78f000644c4444801700e6021600b80a10e3603f482a4077802e4142033c01720a6005c00080a100be413c01f8d6108163e1407f9054807f017c00b803e80bf005c884800101423f54033900f00ee1c5479884410e6249c465a852320a2017c82a4077802e02848de840b0ca6108c904852325364152033c0170142007c1be80631dd5017e00b800116a23f5201fceeb003e0444807403ba0a6005e01d801b002e0aa400b92c08077088400bc0ad002e000401d801b03b60c3201dc01700360acc0d3867d00360ab40ed8017803603b401d8017003600c43db803e8063) (ReplayFast.packedGroup 6 0x53201bc90703b6410a011c7850332124200ad00f0023007c775400d84ae00dc035800d0046011c2fd807b20ba005403a907109a611ec0088144802b347c1f2849b002a026c7c3407b808e095c01b806b001a17ec5d2856100f500de02385fd006e095c827406b8bfa011a011c257008e00dc01180470bfa095c035407b8bf216f2035c2670019011e12b804720ad016e7988715002d014e0099036808f00dc0238447007204a402986031ac21584035805b083a1c72035c4471a3e0f945d2842300ea01ac09c917900f63fd436e92571ff501ee0509131030e031c87c406b8142058489886dd16d60a82023c075006e033c002806b008e021c03d406b810200dc067800500ea005c098862b074e060202dc00506f20bbc174828b035e1804040819f040633ec1bb814701c20bf42758a13029d014e0e681ad0c85003682980eb011601ac00684950daa014c035805b20a901ae03a809920ae01ac82a4099a0ba126c04d92dc80a7148c2af805320ba057c82a405380ea157c008854f0a46003439b8aaf097e145c28c86af048e027c04c8f7d03963f642fa80531e61027e28c8e7f0bea073a04cc0750abe0044291848510fe4564441886f0e6e00342a784bf0a2e1abc1238519155e04ac08f83e508524ba479881c103aa17d40c187971fa1022e03a905080b7003489784b300b501ae2fd806a810f00dc06785fd008e075403a818a810301d43008603043501ee05b800c80b71cdc6ee92ed0b721b4402d841525c501d612b8074809b0134206810280eb00dc00480cf072601b2037c27b01b501b600b800703210186043905280a710a40a4403780a60184300858b006d014e0368c7124560afc21a82f100a601d44068719069601bc03b831d06ce08a4137921704c2003203bc64d0c9211c4952406fa4560bc463882bf00a6203438c834b00da00e403781db01b901be638922b057e075c029806f0ec61c1c280826e80df0bc40b8806d00a600e402a801b0022073a029c0051d6e31f4009806d18e248ac15f8247086a0bc4029829102e215b4161905300ea417400881910a461564789806f0d0a01da037c1d10026244c32483e50e4201ba03bc223045e1a34222807d01cd01be0958153010241a2029c06d18fa130c75b8c7124560afc178806f00a618042fe91e50b2239c437881d1093213c439d8d350c120ecc08985210ab20bec0ce868d011608c2029cc7d002601b46388247086a0bc4915807520a64174008809f0a46076c79880530e4201ec04084a900ed02064358871115645e46758ec91ef501ee8348eef047a41da037c06d18fa004c21a8c8b00de01d4829905d03223cc429181db0c5a01de7c1815120ed01d6638922b057e0bc46ee871d0e761cf41378075000a284a03ac2f1022901b617887550abe0adc38e406180c2019e173800500d90186638922b057e0bc40ed80530e6e1cf41cc405381ba1b4c38c4031800a03aa013c4d50289008e2fe904e8007000c011802720fe000c01883e50046009c003859f00ca148c09f40038012001c01883e5004638f426484b900a6000c0308191013a071413b8067176e40ea033cb99112101868aa813f20a63f8405a8f8c800700c40118e3d00061be427284e10b3e392407d856902e601da029c027019d00c60138009019e38f425c83950742167c0038023099200c41d580a9071a03cc51440319c7a167c2d784b9072a143c01884f30046000c37c85790282140c03a87a50972001c0118061072a0e845ff8e3c806338f425c83950742167c003800900461324013885100620e3405483ab00a601945144053a0ae023c514809d034e014c0e2406583ce41fa018ce3d09720e54287859f0b5e008c00186f90ad200c42c486e48063000c37c84b90b3e1d6406c40278972123c01380670c0615e400186f9006209746f1874b10f2019424885af0c02002401784f30bd6111401280071e26050c3b081f50102043412282710992428403d9007024e23a436f900880f7000c00384b9091e13242488031004e019c3018de30af21be412e874b10f218040048065005e16bc279850b004a3c4c0a1876103ea17ac2228395010204cc086824504e242841f2928903a6109c18c4067804e019c43c90a100ce028c096805f006212e4248800704ba3c4c43c806502861d841c6848f0b5e029426f82fb081a02641ca85d5074201ea052c0270c09028e013812d00be00c425c8491000e0974789887900ca050c3b0838d0a46123c2d780030df21a142ff81f71bc61dcc05186750e4241bc21185d505a20f9409288710bda046a03dc491091e1324052807d00f60794086824504e220540c88a28814b123c26480611451019e01384b90062097424780030df24d2c35686cb1bc5019601384b90922123c2d780030df2140c14e8569066e248a013c03109721244003825d1e26000c37c80270a16178c24785110d5a1d2c03381430ec20e5431f861b043e16bc0ab85eb0bf21114115807d00be06842fe84c9025a414c33d90a4804f17ec01882590972124424785af0992000c37c84f301d2055c01382450196043414e83a101ad009e01884b9091e17ec24885af09e6000c37c8157000e09747898009023a03240878027053900c625c8491091e1acc35882430482059428880c502160b1436780f70de9009e30680648047)))) (q (q (ReplayFast.packedGroup 6 0x624260860303a212640c68009004601dc197400b830a002c067803f0052001400e4029807e002c0c280cf000a00a409880168053061402e80570016033c002829f015d002e02e80430062023c009800500b6015c014873100de1f0c005405d8086014c41e4043808600fc83e83a7008600fc041907c808700fc02181850dad010e02e803f00ce01d402b80b308f642ec0219093016e3cf202ec179019e413c0c780b520ad00fe038806300ba00fc0018381004a018403c8bc7016201ec00384032412040404c8fff101207ac18f407b82fe3e32030c11100c101c602e803f000601c2031c05d007e000c0318071a09e01ae7c49089034e01ea031c03f00ae018c035804100ba063a031c003001637fa02ec08b007f035c01880ad022100c60568031018d009601f808f088e003401f87cb004a006c0404025804a111c00686010bfa001c025c0f321421f0485d404580ce413a012c025007f00342238005009500960478025003600340db84470f950096301804523ca00942fe8601007e0db4031805d037e4d4a031c44700e2089c04a864b1c924ca202ec00d008a4794012803f03ea35cc34d403f8c0201142fe844b069e1644123824500aa0174078803f251d002e03784e100164b0c15e85f907ca123c24a81612125002e031852300de002c2708447053e022405c80df04e20a4c02a817b088e00640e340b9888e4234223908b210e0dc409b91b702aa1c840cb892d01a60c0a044c00b01ea2322031c00b0026002403180f50c0602e2031c5230aa201bc005800909c20224031819720f902e682e906301f23de2031c54500de004c004806309c2111c6eb80b901be17f414781d10c9a19241ed83f70d16080403e4089853e004c0048063088e18140618089262e037a061c19721b624b486e837121bd018e30085f9032e41aa005c0c30c020af400580130151002e15e80630015034e1d682c681870a7c0358055000a065c057c0af002d00a603380290c0901ae1198179019e01d40619053046605e4067807520b601ac0d99050818708cc0bc80cf00ea416c035825320a2028e00387e080eb019c009805500ea00a4051808d1f7e25dc87e40a381c63e4203ac01301460152014c06701b2036c009805501ba015c81088d10a4601cc0148339034e04cc00d8085026e030c06980750fce46dc0f681e904e6092c11a81051186046c7cd4073803601cc185801681bb23c402b40db80ce180c82b40d980ce42ea039c0ff105201cc3338ed280cf02d4009805500ce015c06ac117014102de0f78431010a03fc09b80c10186064c43388290f2a09e413a827303461e0449e839b034a0e942d284dd113a210c3df891f03ba04ba05ac0670bfa416c035c1970546414a033c5fd00d6019c02b9051000e3bac07f801717a6064414f900e80cf019c02a80a3034e17ec05a909a8083015c003801b0082000c04c87f3075d02660d380e3043a026203ccf37034e000c7a1807b1e2901ae033805500d617f403c80a380062f1c04bc08d22b2291a03cc1bd02cd01ae03380550bfa01ac828811108f6025a035c5fd00c1019e00985fd00f1015e119806b019e001400b80a300d6007c02b860310a614340354057816e028c010806b074e180c7c6806700ae1fca05bc23300d6033c057832704d102be00482aa81473c042fe806b80d6019c13b80130146000c06a808e814701ac03380a304ee004c0478047808e3e2a051c197014501ae051806b1dd603fc5e98327201d025e0e4905880df154404b406b800a40c405180a90146111c83080670006044482e83e324d201bc83d806b202d02a60cb90508147019c05180a9005a000c0578277015a069c5da81951026219c47e815b0992123c2288f8a815f000c82883a71eee015c96e40a980ce028c0548013030a01e2054c0c70152417400b806f0fc23ddc057800720a102a613b80b68147019c051905304ee02a406c904d02b23dd206cc23301b6226c5ca40b782f602b2054c06704ee000c9318055034e2ed484792db016d019e03380a91fc1035e00480ce815308cc05480cf0012065c7ef40a99faa004c06b8fd280d3414c223906080cf019c1d38119002e0f04055406780ce00247ef40678466033c7ea80d7018d012e0798016806b00b400180f5117a0364009804b1d16001412f9053051e090c05480dd01ce17e40cd857f0b1e0c6c4f582fb05861a1c01a8067060e0744034895908b24b4433a403584be090c745819b0636004c00282f90ce61cdc2498177099210cc01a813d00bd039e2f984e501dd037600980030096414206cc0030c0206148288003019706140b59038801f000c007800a805b0324016860101960364083818e81b3000c36b40cba4c6180406480c70e5a19440c780cb04ee035e0bf8f5a8197010c0238dc301a6058c0d840c9802606aa063c0ad206103160729058817f25dc04640b9a6860a1c27080d0816f3eac2fd8fb2816b09e4069403b80761f2a049c09110c101fe82e8139198622cc03f8f81202a024c833407f80fe3da47bc8b211ee101fe05a807f150640ca05ad0110126418a054c4b30d62144424740a7801a05a2052c00303b5028e0099052813f029c05f409980063e5a045c179019d021e81e8013267d020601d905280f7334c0464075a4660232035c2df02fa04d409140478496) (q (ReplayFast.packedGroup 5 0x78c813401d9df205bc59e8f06801f05ac016400b805a002c001803f008205ac035400b807e000c016801b004200a4005800f1df6426484e81f3211d003e0108029003a0d6477e400b807e000c01080290262007477e8f0707ce06a476940038006002c0128057004200b400980290046003c0178043203500be01680130046000c005802500ae003c0148072804b00a4017400b800600b40148023001600d439892c308820c9c2fc854507ca1084239807d03ca07f40fb87610d1e2314085827106ba448424a848910261f3c47e838b1df63e2c02c901a804300a40058f03004a03b4811803f21460084062403f87da008a016c029004a002c0189031177a00b40018033807e4172018c0c9004500b60148025006500a60028031004a00a4829800b000e416436d9050805300a40188049005a1a5c0038047004a012c0638bc70432426a025c0070062012402380a100ae009408b80c6808f002c83f90850db641f2016c007009200b4056907d005a012c13c8046809700a484d402d80620124025802300ae00b4844404b81aa02b2024c005000e032c005800700620014012804900960614836404b804a40c40118035004a41743179050809300940c28f7a808b00940c780228063008c39887c70376111c961855d0aa20c44220804900fa1ba40f284e10062037c13880c1004a02a2018c0230e621f1c0dd85510882157496180490dd2138403e81fd03ca013c00580050242014422380bd0a8a1d14136826b06520b0c07080d104e2030401187310aba111c05e800500160c441dd802500fe01a2014c5ff004500963008023804a17f40188023005100c6022800700610116005905900663bac001905d00121dec7bb809300a900a6014802500ce011483e804b032e41fa022c02500ce014c001806a805300a40228024809700940339087001642141f384271249010e00e8ee4807f02444308f768067002c82c9051003a3baa018c00b02d900be005908520fa007477c40298bfa00960c29093001201540469159000e000c85e800b2172213c780401d87e20e9c05540198032076418b868e80330d84411400b803a002c00c81c6803b00640c280ba803300a42fe8025005e00a43008055000a006400e804a805f00a400380250c020064042802f214a3a3c782402f814244c404280250052180400c86030f36001c0bc80f30fe600bc17f8345254100a6005811120a6415c2fc905b01461f02011c0130045002e0148013207e05ac00540298016004c2fc802382d6015200ec00b0052009426081890066074424c82c3003a06346b9802304461922014c2eb23c50076012800b0066) (ReplayFast.packedGroup 4 0x3e4a00ac00102f200e40068ef902ea4212008c00d1f16003e0bf816b20f900360bc801d20a600ec00f801d20a60044007905920a2003400a8f76803f01b400ec0a9001e41640088019827202848bc913101f9005624e872720c100460009054801f0044828800f20a6005482d808510e600f40038eea801f004482880070002005482d801120a241543148179177a06e48278019001e41847bb8091010a04e40c187d711ce091c1208271099a417c14b8fd5004e135404f40198c522ef401940158002076a008c00120aa0e9c0848f76801f000401c802b20ae0004015800f000e029401c8055003200740088015003e10d4832401d800200e400e80010056415200ec001005600e42fd81de803300ac00e400f800e029439b8303001e45d4240868b0031007e047801f20b20034807401f8c52403c21a904f003a41440668f76803b001c0dc400f8806347c007884725d1003e00080a5014e1cdc02683028017489c009816b1ee5000e7c7800180160114000816321420c9c0ae90208003000c022800100be3cd40bf8f14801717e401140038062023a000c029005a004c01080031dd20004223803f07dd000601680130052000c77480012075000e01680e50016000c0168021003600a4011830b01e64b0c1f2800f01fe20a400e81c3003e))) (q (ReplayFast.packedGroup 3 0x420412580970019001e003800b8016003c00081790072003404689770017496c005400f800205e401c800f0019002e000800b216a00040bc8039001a03fc8d588bb034e05ec523915304e2091c1209080801700040bc8039001a006c008909d21aa008400580232119008600081790072003400d80cd1f3500460088021004a3e640008179007202fc0064025804a033400f8f88804b00040bc8039001a008e13c817a804300040bc8039001a002c01090a9085e41fa010c6e3103e3e62008c00102f200e4008401f800205e401c816b0019002e005849d003e026c972401f8dc2002a00ec00102f200e40068ed302ea) (q (ReplayFast.packedGroup 2 0x1274003800902c2052c1f283e90a460f8485040098002000c0434007800e424c0018009207d001e00185fd000e06d482840078006002404740038016005c00081790072001c00f800300ca00340bf809c8007000c00c800102f200e4006801f001e001c0bf8014801f001c00e4003800205e401c8003003e) (ReplayFast.packedGroup 1 0x40018037000a17f40098009000e3ddc24e83a7061e4b3a002c001000600140098036800b000400480070006096c0028f911e02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36996 : (runProg 6 (evenMask 217) (s36996,get4 s36996 0) p36996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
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
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h35 h50 h51 h52 h57 h66 h74 h85 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u4 Z141 4)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s36996 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3489,Z7379,(R u1 Z13 1)⟩,⟨(R Z1196 u85 85),Z4876,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1955,Z5356,Z1955,Z1955⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z6326 u52 52),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3699,(R (R Z7636 u21 21) u85 85),(R (R Z352 u67 67) u69 69)⟩,⟨Z1383,Z5015,Z1383,Z1383⟩,⟨(R (R Z2105 u9 9) u33 33),Z5513,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2867,(R (R Z6489 u21 21) u85 85),Z2867,Z2867⟩⟩,⟨⟨(R Z639 u9 9),Z3869,Z7759,(R Z639 u9 9)⟩,⟨(R u32 Z1520 32),Z5117,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),Z5738,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3114,(R (R (R Z6976 u21 21) u52 52) u85 85),Z3114,Z3114⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4743,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1712,Z5214,Z1712,Z1712⟩,⟨(R u48 Z2363 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7222 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3553,(R (R (R Z7428 u21 21) u52 52) u85 85),(R u1 Z201 1)⟩,⟨(R u96 Z1235 96),Z4911,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1976,Z5395,Z1976,Z1976⟩,⟨(R u49 Z2687 49),Z6394,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z405 u68 68),Z3735,(R (R (R Z7661 u21 21) u52 52) u85 85),(R Z405 u68 68)⟩,⟨Z1409,Z5049,Z1409,Z1409⟩,⟨Z2151,Z5560,Z2151,Z2151⟩,⟨(R (R Z2970 u50 50) u57 57),Z6610,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z692,Z3886,Z692,Z692⟩,⟨(R u96 Z1558 96),Z5144,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2292,Z5788,Z2292,Z2292⟩,⟨Z3158,(R Z7062 u52 52),Z3158,Z3158⟩⟩,⟨⟨Z989,Z4767,Z989,Z989⟩,⟨Z1818,Z5251,Z1818,Z1818⟩,⟨(R u48 Z2405 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3328,(R Z7249 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3596,(R (R Z7507 u21 21) u85 85),(R Z272 u2 2)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z4933,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2019,Z5432,Z2019,Z2019⟩,⟨Z2775,Z6446,Z2775,Z2775⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3810,(R (R (R Z7677 u21 21) u52 52) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5069,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),Z5583,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6692,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z747,Z4165,Z747,Z747⟩,⟨(R u96 Z1599 96),Z5166,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2318,Z5841,Z2318,Z2318⟩,⟨Z3202,(R (R Z7114 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z1095,Z4799,Z1095,Z1095⟩,⟨Z1875,Z5269,Z1875,Z1875⟩,⟨(R u112 Z2437 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3394,(R (R Z7282 u52 52) u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z314,Z3644,(R (R Z7577 u21 21) u85 85),Z314⟩,⟨Z1348,Z4972,Z1348,Z1348⟩,⟨(R u48 Z2047 48),Z5460,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2813 u51 51),(R (R Z6468 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z601,Z3849,(R Z7706 u52 52),Z601⟩,⟨Z1489,Z5094,Z1489,Z1489⟩,⟨Z2219,Z5686,Z2219,Z2219⟩,⟨(R Z3077 u52 52),(R Z6926 u52 52),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z777,Z4617,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5188,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2341,Z5943,Z2341,Z2341⟩,⟨Z3236,(R (R Z7182 u52 52) u74 74),Z3236,Z3236⟩⟩,⟨⟨(R Z1146 u85 85),Z4842,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5298,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u112 Z2476 112),(R Z6270 u52 52),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3441,(R (R Z7335 u21 21) u85 85),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3496,(R Z7386 u52 52),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u32 Z1203 32),Z4885,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1959,Z5363,Z1959,Z1959⟩,⟨(R u115 Z2660 115),Z6348,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨(R u4 Z359 4),Z3706,(R (R Z7640 u21 21) u85 85),(R u4 Z359 4)⟩,⟨Z1390,Z5020,Z1390,Z1390⟩,⟨Z2110,Z5528,Z2110,Z2110⟩,⟨Z2878,Z6494,Z2878,Z2878⟩⟩,⟨⟨(R Z644 u9 9),Z3874,Z7811,(R Z644 u9 9)⟩,⟨(R u32 Z1530 32),Z5131,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),Z5746,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3126 u57 57),(R (R Z6980 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u66 Z923 66),Z4749,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5225,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z6071,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7227 u21 21) u74 74) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3561,(R (R Z7432 u21 21) u85 85),Z247⟩,⟨(R u96 Z1242 96),Z4916,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u35 Z1990 35),Z5401,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2734,(R (R Z6401 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨Z478,Z3759,(R (R Z7665 u21 21) u85 85),Z478⟩,⟨Z1413,Z5057,Z1413,Z1413⟩,⟨Z2158,Z5564,Z2158,Z2158⟩,⟨Z2988,Z6622,Z2988,Z2988⟩⟩,⟨⟨Z706,Z4049,Z706,Z706⟩,⟨Z1570,Z5148,Z1570,Z1570⟩,⟨Z2305,Z5816,Z2305,Z2305⟩,⟨Z3175,(R Z7076 u52 52),Z3175,Z3175⟩⟩,⟨⟨(R u4 Z995 4),Z4774,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u35 (R u4 Z1825 4) 35),Z5256,(R u35 (R u4 Z1825 4) 35),(R u35 (R u4 Z1825 4) 35)⟩,⟨(R u48 Z2409 48),Z6126,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3337,(R Z7256 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3616,(R (R Z7511 u21 21) u85 85),(R u66 Z286 66)⟩,⟨Z1312,Z4940,Z1312,Z1312⟩,⟨(R Z2026 u99 99),Z5436,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6452 u21 21) u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z557,Z3823,(R (R Z7681 u21 21) u85 85),Z557⟩,⟨(R u96 Z1451 96),Z5077,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z5603,Z2189,Z2189⟩,⟨Z3032,Z6712,Z3032,Z3032⟩⟩,⟨⟨Z762,Z4333,Z762,Z762⟩,⟨(R u96 Z1604 96),Z5172,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2328,Z5852,Z2328,Z2328⟩,⟨Z3207,Z7126,Z3207,Z3207⟩⟩,⟨⟨Z1121,Z4805,Z1121,Z1121⟩,⟨Z1885,Z5273,Z1885,Z1885⟩,⟨(R u48 Z2459 48),(R Z6202 u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3412,(R (R Z7295 u21 21) u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3651,Z7590,(R Z321 u3 3)⟩,⟨(R Z1356 u74 74),Z4992,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2061 112),Z5469,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2821,(R (R (R Z6472 u21 21) u52 52) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z3856,(R Z7720 u52 52),(R (R Z617 u68 68) u74 74)⟩,⟨Z1502,Z5100,Z1502,Z1502⟩,⟨Z2234,Z5694,Z2234,Z2234⟩,⟨Z3086,(R (R Z6947 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4689,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5196,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2345,(R Z6036 u74 74),Z2345,Z2345⟩,⟨Z3251,(R Z7189 u74 74),Z3251,Z3251⟩⟩,⟨⟨Z1155,Z4854,Z1155,Z1155⟩,⟨Z1931,Z5303,Z1931,Z1931⟩,⟨(R u112 Z2480 112),Z6282,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3451,(R (R Z7339 u21 21) u85 85),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3503,Z7413,(R u4 Z160 4)⟩,⟨(R u32 Z1212 32),Z4899,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1967,Z5375,Z1967,Z1967⟩,⟨(R u115 Z2664 115),(R (R Z6354 u21 21) u85 85),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u4 Z372 4),Z3712,(R (R Z7645 u21 21) u85 85),(R u4 Z372 4)⟩,⟨Z1399,Z5034,Z1399,Z1399⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5537,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2890,(R Z6546 u52 52),Z2890,Z2890⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3878,(R Z7821 u52 52),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5136,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),Z5766,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3135,Z7036,Z3135,Z3135⟩⟩,⟨⟨Z941,Z4757,Z941,Z941⟩,⟨(R u66 Z1753 66),Z5230,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2387 112),Z6094,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3320,(R (R (R (R Z7232 u21 21) u52 52) u74 74) u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z256,Z3574,(R (R Z7489 u21 21) u85 85),Z256⟩,⟨Z1250,Z4921,Z1250,Z1250⟩,⟨(R u35 Z1996 35),Z5407,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2743,Z6410,Z2743,Z2743⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3763,(R (R Z7669 u21 21) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5061,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2164,Z5570,Z2164,Z2164⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6656 u52 52),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4073,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1575 32),Z5152,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2309,Z5826,Z2309,Z2309⟩,⟨Z3181,(R (R Z7095 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z1019,Z4779,Z1019,Z1019⟩,⟨(R (R Z1866 u68 68) u99 99),Z5260,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u112 Z2429 112),Z6142,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3355,(R Z7269 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3620,(R (R Z7568 u21 21) u85 85),(R u66 Z292 66)⟩,⟨Z1327,Z4950,Z1327,Z1327⟩,⟨Z2030,Z5440,Z2030,Z2030⟩,⟨Z2787,(R (R Z6456 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3828,(R (R Z7685 u21 21) u85 85),(R (R Z562 u67 67) u73 73)⟩,⟨Z1466,Z5082,Z1466,Z1466⟩,⟨(R u35 Z2200 35),Z5658,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R u115 Z3042 115),(R Z6902 u74 74),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z767,Z4405,Z767,Z767⟩,⟨(R u96 Z1608 96),Z5178,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2332,Z5865,Z2332,Z2332⟩,⟨Z3222,(R Z7159 u52 52),Z3222,Z3222⟩⟩,⟨⟨Z1138,Z4810,Z1138,Z1138⟩,⟨(R Z1892 u33 33),Z5286,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u48 Z2465 48),(R Z6226 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3420,Z7307,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z334,Z3666,Z7595,Z334⟩,⟨Z1360,Z4998,Z1360,Z1360⟩,⟨(R u112 Z2070 112),Z5480,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u115 Z2831 115),(R (R Z6476 u21 21) u85 85),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z622,Z3860,Z7730,Z622⟩,⟨Z1511,Z5106,Z1511,Z1511⟩,⟨(R Z2239 u99 99),Z5706,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3100,(R Z6965 u52 52),Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4733,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5202,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2349 48),Z6044,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3259,(R Z7202 u74 74),Z3259,Z3259⟩⟩,⟨⟨(R Z1172 u21 21),Z4862,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1943,Z5308,Z1943,Z1943⟩,⟨(R u112 Z2484 112),(R (R Z6301 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3456,Z7343,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3531,(R (R Z7423 u21 21) u85 85),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R u32 Z1219 32),Z4906,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1972,Z5389,Z1972,Z1972⟩,⟨Z2674,(R Z6378 u52 52),Z2674,Z2674⟩⟩,⟨⟨Z389,Z3719,(R (R Z7649 u21 21) u85 85),Z389⟩,⟨Z1403,Z5041,Z1403,Z1403⟩,⟨Z2143,Z5544,Z2143,Z2143⟩,⟨Z2958,Z6566,Z2958,Z2958⟩⟩,⟨⟨Z671,Z3882,(R Z7842 u52 52),Z671⟩,⟨(R u96 Z1548 96),Z5140,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),Z5775,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7051 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z967,Z4762,Z967,Z967⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5242,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨Z2401,Z6106,Z2401,Z2401⟩,⟨Z3324,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z267,Z3589,(R (R Z7502 u21 21) u85 85),Z267⟩,⟨(R (R Z1279 u9 9) u57 57),Z4929,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2007,Z5418,Z2007,Z2007⟩,⟨Z2750,(R Z6428 u52 52),Z2750,Z2750⟩⟩,⟨⟨Z522,Z3769,(R (R (R Z7673 u21 21) u52 52) u85 85),Z522⟩,⟨(R u32 Z1430 32),Z5065,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z5575,Z2170,Z2170⟩,⟨Z3005,(R Z6670 u52 52),Z3005,Z3005⟩⟩,⟨⟨Z737,Z4109,Z737,Z737⟩,⟨(R u32 Z1579 32),Z5157,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,Z5834,Z2313,Z2313⟩,⟨Z3191,(R (R Z7110 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R Z1036 u68 68),Z4792,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1870 u68 68),Z5264,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2433 112),(R Z6175 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3378,(R Z7277 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z302,Z3637,(R (R Z7573 u21 21) u85 85),Z302⟩,⟨Z1337,Z4957,Z1337,Z1337⟩,⟨(R u48 Z2039 48),Z5452,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2797,(R (R Z6464 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z568,Z3832,(R Z7691 u52 52),Z568⟩,⟨Z1478,Z5089,Z1478,Z1478⟩,⟨Z2208,Z5680,Z2208,Z2208⟩,⟨(R Z3048 u121 121),(R Z6916 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z772,Z4509,Z772,Z772⟩,⟨(R u32 Z1633 32),Z5183,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2337,Z5879,Z2337,Z2337⟩,⟨Z3229,(R Z7175 u74 74),Z3229,Z3229⟩⟩,⟨⟨(R Z1142 u85 85),Z4818,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1897 u33 33),Z5291,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u112 Z2472 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3430,Z7325,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3675,Z7615,(R (R Z347 u67 67) u69 69)⟩,⟨Z1375,Z5007,Z1375,Z1375⟩,⟨(R u112 Z2076 112),Z5499,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2861 u52 52),(R (R Z6482 u21 21) u85 85),(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z632,Z3864,Z7752,Z632⟩,⟨(R Z1516 u85 85),Z5110,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2243 48),Z5727,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3105,(R (R Z6971 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z883,Z4737,Z883,Z883⟩,⟨(R u96 Z1655 96),Z5208,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2359 48),Z6052,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3264,(R Z7216 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z1191,Z4866,Z1191,Z1191⟩,⟨Z1950,Z5330,Z1950,Z1950⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6310,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3464,Z7359,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3491,Z7380,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R Z1198 u85 85),Z4877,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1956,Z5357,Z1956,Z1956⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z6328 u52 52),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z353,Z3701,(R (R (R Z7637 u21 21) u52 52) u85 85),Z353⟩,⟨Z1385,Z5016,Z1385,Z1385⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5524,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2869,(R (R Z6490 u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨(R Z640 u9 9),Z3870,Z7761,(R Z640 u9 9)⟩,⟨(R u32 Z1521 32),Z5122,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),Z5743,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,(R (R Z6977 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4744,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1723,Z5217,Z1723,Z1723⟩,⟨(R u48 Z2364 48),Z6062,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7223 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3555,(R (R Z7429 u21 21) u85 85),(R u1 Z205 1)⟩,⟨(R u96 Z1236 96),Z4912,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,Z5396,Z1977,Z1977⟩,⟨(R u49 Z2692 49),Z6396,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z471,Z3738,(R (R Z7662 u21 21) u85 85),Z471⟩,⟨Z1410,Z5052,Z1410,Z1410⟩,⟨Z2154,Z5561,Z2154,Z2154⟩,⟨(R (R Z2971 u50 50) u57 57),Z6614,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z694,Z3973,Z694,Z694⟩,⟨(R u96 Z1559 96),Z5145,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,Z5795,Z2295,Z2295⟩,⟨Z3163,Z7064,Z3163,Z3163⟩⟩,⟨⟨Z990,Z4768,Z990,Z990⟩,⟨(R u35 Z1819 35),Z5252,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u48 Z2406 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3331,(R Z7250 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3613,(R (R Z7508 u21 21) u85 85),(R Z273 u2 2)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z4935,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2023,Z5433,Z2023,Z2023⟩,⟨Z2776,Z6448,Z2776,Z2776⟩⟩,⟨⟨Z544,Z3813,(R (R Z7678 u21 21) u85 85),Z544⟩,⟨(R u96 Z1445 96),Z5070,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2186 u74 74),Z5585,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6702,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z748,Z4177,Z748,Z748⟩,⟨(R u96 Z1600 96),Z5167,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2319,Z5842,Z2319,Z2319⟩,⟨Z3204,(R (R Z7115 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z1114,Z4800,Z1114,Z1114⟩,⟨Z1879,Z5270,Z1879,Z1879⟩,⟨(R u48 Z2456 48),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3395,(R Z7283 u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z315,Z3645,Z7578,Z315⟩,⟨Z1351,Z4973,Z1351,Z1351⟩,⟨(R u48 Z2048 48),Z5464,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u115 Z2818 115),(R (R (R Z6469 u21 21) u52 52) u85 85),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3852,Z7709,(R (R Z612 u68 68) u74 74)⟩,⟨(R Z1490 u21 21),Z5095,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2225,Z5687,Z2225,Z2225⟩,⟨(R Z3078 u52 52),Z6933,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4633,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5189,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2342,Z6030,Z2342,Z2342⟩,⟨Z3248,(R Z7185 u74 74),Z3248,Z3248⟩⟩,⟨⟨Z1147,Z4843,Z1147,Z1147⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5299,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u112 Z2477 112),(R Z6272 u52 52),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3445,(R (R Z7336 u21 21) u85 85),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u66 Z87 66) u68 68) u74 74),Z3498,Z7394,(R (R (R u66 Z87 66) u68 68) u74 74)⟩,⟨(R u32 Z1206 32),Z4887,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1960,Z5366,Z1960,Z1960⟩,⟨(R u115 Z2661 115),Z6350,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u4 Z360 4),Z3707,(R (R Z7641 u21 21) u85 85),(R u4 Z360 4)⟩,⟨Z1394,Z5028,Z1394,Z1394⟩,⟨(R (R Z2130 u97 97) u121 121),Z5529,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2879,(R Z6512 u52 52),Z2879,Z2879⟩⟩,⟨⟨Z654,Z3875,Z7813,Z654⟩,⟨(R u32 Z1531 32),Z5132,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z5749,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3130 u57 57),(R (R Z6981 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u66 Z926 66),Z4751,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5227,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z6076,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3317,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z250,Z3564,(R (R Z7433 u21 21) u85 85),Z250⟩,⟨(R u96 Z1244 96),Z4917,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1992,Z5402,Z1992,Z1992⟩,⟨Z2736,(R (R Z6402 u21 21) u85 85),Z2736,Z2736⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3760,(R (R Z7666 u21 21) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1414 32),Z5058,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2159,Z5565,Z2159,Z2159⟩,⟨Z2991,(R Z6632 u52 52),Z2991,Z2991⟩⟩,⟨⟨Z707,Z4057,Z707,Z707⟩,⟨Z1572,Z5149,Z1572,Z1572⟩,⟨Z2306,Z5817,Z2306,Z2306⟩,⟨Z3176,Z7078,Z3176,Z3176⟩⟩,⟨⟨(R u4 Z997 4),Z4775,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨Z1856,Z5257,Z1856,Z1856⟩,⟨(R u48 Z2410 48),Z6130,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3339,(R (R Z7266 u52 52) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z289,Z3617,Z7542,Z289⟩,⟨Z1315,Z4942,Z1315,Z1315⟩,⟨Z2027,Z5437,Z2027,Z2027⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6453 u21 21) u85 85),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3825,(R (R Z7682 u21 21) u85 85),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5078,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u35 Z2191 35),Z5624,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R u115 Z3033 115),(R (R Z6889 u21 21) u85 85),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z763,Z4353,Z763,Z763⟩,⟨(R u96 Z1605 96),Z5173,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2329,Z5858,Z2329,Z2329⟩,⟨Z3208,Z7145,Z3208,Z3208⟩⟩,⟨⟨Z1133,Z4807,Z1133,Z1133⟩,⟨Z1886,Z5277,Z1886,Z1886⟩,⟨(R u48 Z2461 48),(R Z6214 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3413,Z7297,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3661,(R Z7591 u52 52),(R Z322 u3 3)⟩,⟨(R Z1357 u74 74),Z4994,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u112 Z2064 112),Z5470,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2822,(R (R Z6473 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z618,Z3857,(R Z7722 u52 52),Z618⟩,⟨Z1504,Z5103,Z1504,Z1504⟩,⟨(R Z2236 u99 99),Z5697,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3092,(R (R Z6959 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4713,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5197,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2346,Z6038,Z2346,Z2346⟩,⟨Z3252,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z1165,Z4859,Z1165,Z1165⟩,⟨Z1934,Z5304,Z1934,Z1934⟩,⟨(R u112 Z2481 112),Z6286,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,(R (R Z7340 u21 21) u85 85),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z3505,(R Z7417 u52 52),(R u4 Z161 4)⟩,⟨(R u32 Z1215 32),Z4900,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1969,Z5376,Z1969,Z1969⟩,⟨Z2671,(R (R Z6356 u21 21) u85 85),Z2671,Z2671⟩⟩,⟨⟨Z377,Z3713,(R (R (R Z7646 u21 21) u52 52) u85 85),Z377⟩,⟨Z1400,Z5035,Z1400,Z1400⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5540,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2891,(R Z6548 u52 52),Z2891,Z2891⟩⟩,⟨⟨(R Z668 u69 69),Z3879,Z7828,(R Z668 u69 69)⟩,⟨(R u32 Z1535 32),Z5137,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),Z5768,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,(R Z7039 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4758,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u66 Z1756 66),Z5234,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2388 112),Z6098,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3321,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z261,Z3575,Z7490,Z261⟩,⟨Z1254,Z4923,Z1254,Z1254⟩,⟨Z1997,Z5413,Z1997,Z1997⟩,⟨Z2744,Z6412,Z2744,Z2744⟩⟩,⟨⟨Z512,Z3764,(R (R Z7670 u21 21) u85 85),Z512⟩,⟨(R u32 Z1424 32),Z5062,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2165,Z5571,Z2165,Z2165⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6660 u52 52),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z724,Z4085,Z724,Z724⟩,⟨(R u32 Z1576 32),Z5153,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2310,Z5827,Z2310,Z2310⟩,⟨Z3182,Z7099,Z3182,Z3182⟩⟩,⟨⟨Z1022,Z4785,Z1022,Z1022⟩,⟨(R (R Z1867 u68 68) u99 99),Z5261,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u112 Z2430 112),(R Z6146 u52 52),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3357,(R Z7270 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z293,Z3632,(R (R Z7570 u21 21) u85 85),Z293⟩,⟨Z1329,Z4951,Z1329,Z1329⟩,⟨(R u48 Z2032 48),Z5441,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2789,(R (R Z6461 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3829,(R (R Z7686 u21 21) u85 85),(R (R Z564 u67 67) u73 73)⟩,⟨Z1472,Z5083,Z1472,Z1472⟩,⟨(R u35 Z2203 35),Z5666,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R u115 Z3043 115),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z768,Z4417,Z768,Z768⟩,⟨(R u32 Z1627 32),Z5179,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2333,Z5870,Z2333,Z2333⟩,⟨Z3223,(R Z7161 u52 52),Z3223,Z3223⟩⟩,⟨⟨Z1139,Z4811,Z1139,Z1139⟩,⟨(R Z1893 u33 33),Z5287,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u48 Z2466 48),(R Z6230 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3424,(R (R Z7308 u21 21) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z335,Z3668,(R Z7606 u52 52),Z335⟩,⟨Z1362,Z5000,Z1362,Z1362⟩,⟨(R u112 Z2071 112),Z5483,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2833,(R (R Z6477 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨Z626,Z3861,Z7744,Z626⟩,⟨(R Z1513 u85 85),Z5107,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R Z2240 u99 99),Z5707,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3101,Z6966,Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4734,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1652 96),Z5203,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2350 48),Z6046,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z1173,Z4863,Z1173,Z1173⟩,⟨Z1945,Z5309,Z1945,Z1945⟩,⟨(R u112 Z2485 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3458,Z7350,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3533,(R (R Z7424 u21 21) u85 85),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u32 Z1221 32),Z4907,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1973,Z5390,Z1973,Z1973⟩,⟨(R Z2680 u114 114),(R Z6380 u52 52),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z400 u68 68),Z3722,(R (R Z7650 u21 21) u85 85),(R Z400 u68 68)⟩,⟨Z1406,Z5043,Z1406,Z1406⟩,⟨Z2144,Z5547,Z2144,Z2144⟩,⟨Z2959,Z6602,Z2959,Z2959⟩⟩,⟨⟨Z676,Z3883,Z7845,Z676⟩,⟨(R u96 Z1549 96),Z5141,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),Z5777,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3155 u117 117),Z7055,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u115 Z971 115),Z4763,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5247,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2402 48),Z6110,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3325,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3591,(R (R Z7504 u21 21) u85 85),(R Z268 u2 2)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4930,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2013,Z5422,Z2013,Z2013⟩,⟨Z2754,Z6434,Z2754,Z2754⟩⟩,⟨⟨Z531,Z3771,(R (R (R Z7674 u21 21) u52 52) u85 85),Z531⟩,⟨(R u32 Z1431 32),Z5066,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2176,Z5576,Z2176,Z2176⟩,⟨Z3006,(R Z6672 u52 52),Z3006,Z3006⟩⟩,⟨⟨Z738,Z4113,Z738,Z738⟩,⟨(R u32 Z1580 32),Z5160,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,Z5836,Z2314,Z2314⟩,⟨Z3192,(R (R Z7111 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z1037,Z4793,Z1037,Z1037⟩,⟨Z1871,Z5265,Z1871,Z1871⟩,⟨(R u112 Z2434 112),(R Z6176 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3384,(R (R Z7279 u52 52) u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z308,Z3639,(R (R Z7574 u21 21) u85 85),Z308⟩,⟨Z1338,Z4959,Z1338,Z1338⟩,⟨(R u48 Z2041 48),Z5453,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2801,(R (R Z6465 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R u4 Z580 4),Z3842,Z7693,(R u4 Z580 4)⟩,⟨Z1479,Z5091,Z1479,Z1479⟩,⟨(R u35 Z2209 35),Z5681,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3052,(R (R Z6920 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z773,Z4561,Z773,Z773⟩,⟨(R u32 Z1636 32),Z5184,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2338,(R Z5887 u74 74),Z2338,Z2338⟩,⟨Z3233,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R Z1143 u85 85),Z4819,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1899,Z5292,Z1899,Z1899⟩,⟨(R u112 Z2473 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3433,Z7330,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3677,Z7625,(R (R Z348 u67 67) u69 69)⟩,⟨Z1376,Z5012,Z1376,Z1376⟩,⟨Z2083,Z5505,Z2083,Z2083⟩,⟨Z2864,(R (R Z6484 u21 21) u85 85),Z2864,Z2864⟩⟩,⟨⟨Z633,Z3866,(R Z7755 u52 52),Z633⟩,⟨(R Z1517 u85 85),Z5111,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2247 48),Z5730,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3107,(R (R Z6972 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨Z894,Z4739,Z894,Z894⟩,⟨(R u96 Z1656 96),Z5209,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2360 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7217 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1193,Z4868,Z1193,Z1193⟩,⟨Z1951,Z5333,Z1951,Z1951⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6318,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3465,Z7360,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3493,Z7381,(R u66 (R u65 Z67 65) 66)⟩,⟨Z1199,Z4881,Z1199,Z1199⟩,⟨Z1957,Z5361,Z1957,Z1957⟩,⟨(R u115 (R Z2626 u99 99) 115),Z6334,(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩⟩,⟨⟨(R u4 Z354 4),Z3703,(R (R Z7638 u21 21) u85 85),(R u4 Z354 4)⟩,⟨Z1388,Z5017,Z1388,Z1388⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5525,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2870,(R (R Z6491 u21 21) u85 85),Z2870,Z2870⟩⟩,⟨⟨(R Z641 u9 9),Z3872,(R Z7807 u52 52),(R Z641 u9 9)⟩,⟨(R u32 Z1522 32),Z5127,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z5744,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3120,(R (R Z6978 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨Z920,Z4745,Z920,Z920⟩,⟨(R (R Z1734 u2 2) u33 33),Z5220,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2375 112),Z6064,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7224 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3559,(R (R Z7430 u21 21) u85 85),(R u1 Z207 1)⟩,⟨(R u96 Z1238 96),Z4913,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u35 Z1984 35),Z5397,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u49 Z2693 49),Z6398,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z472,Z3756,(R (R Z7663 u21 21) u85 85),Z472⟩,⟨Z1411,Z5053,Z1411,Z1411⟩,⟨Z2156,Z5562,Z2156,Z2156⟩,⟨Z2984,Z6616,Z2984,Z2984⟩⟩,⟨⟨Z695,Z3985,Z695,Z695⟩,⟨(R u96 Z1560 96),Z5146,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2302,Z5813,Z2302,Z2302⟩,⟨Z3166,(R (R Z7070 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z991,Z4769,Z991,Z991⟩,⟨(R u35 Z1820 35),Z5253,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u48 Z2407 48),(R (R Z6123 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3333,(R Z7253 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3614,(R (R Z7509 u21 21) u85 85),(R u66 Z284 66)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z4936,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R Z2024 u99 99),Z5434,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2780,(R (R Z6449 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨Z545,Z3820,(R (R Z7679 u21 21) u85 85),Z545⟩,⟨(R u96 Z1446 96),Z5071,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u74 74),Z5586,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u115 Z3030 115),Z6708,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z749,Z4185,Z749,Z749⟩,⟨(R u96 Z1601 96),Z5168,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,Z5848,Z2326,Z2326⟩,⟨Z3205,(R (R Z7116 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z1115,Z4802,Z1115,Z1115⟩,⟨Z1880,Z5271,Z1880,Z1880⟩,⟨(R u48 Z2457 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3397,(R Z7287 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z316,Z3647,Z7581,Z316⟩,⟨(R Z1354 u74 74),Z4975,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2050 48),Z5467,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u115 Z2819 115),(R (R (R Z6470 u21 21) u52 52) u85 85),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R Z614 u74 74),Z3854,Z7717,(R Z614 u74 74)⟩,⟨Z1498,Z5096,Z1498,Z1498⟩,⟨Z2228,Z5689,Z2228,Z2228⟩,⟨Z3080,(R (R Z6934 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4645,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5192,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2343,(R Z6034 u74 74),Z2343,Z2343⟩,⟨Z3249,(R Z7186 u74 74),Z3249,Z3249⟩⟩,⟨⟨Z1148,Z4847,Z1148,Z1148⟩,⟨Z1924,Z5301,Z1924,Z1924⟩,⟨(R u112 Z2478 112),Z6274,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3446,(R (R (R Z7337 u21 21) u52 52) u85 85),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3500,(R (R Z7399 u21 21) u85 85),(R u4 Z158 4)⟩,⟨(R u32 Z1209 32),Z4888,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1962,Z5368,Z1962,Z1962⟩,⟨(R u115 Z2662 115),Z6352,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R u4 Z365 4),Z3708,(R (R Z7642 u21 21) u85 85),(R u4 Z365 4)⟩,⟨Z1397,Z5030,Z1397,Z1397⟩,⟨(R (R Z2131 u73 73) u97 97),Z5531,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2882,Z6524,Z2882,Z2882⟩⟩,⟨⟨Z660,Z3876,Z7814,Z660⟩,⟨(R u32 Z1532 32),Z5133,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),Z5761,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3131 u57 57),(R Z7026 u52 52),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4752,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1749,Z5228,Z1749,Z1749⟩,⟨(R u112 Z2385 112),Z6082,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3318,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z251,Z3566,Z7472,Z251⟩,⟨(R u96 Z1245 96),Z4919,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1993,Z5404,Z1993,Z1993⟩,⟨Z2737,(R (R Z6403 u21 21) u85 85),Z2737,Z2737⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3761,(R (R (R Z7667 u21 21) u52 52) u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1418 32),Z5059,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2161,Z5566,Z2161,Z2161⟩,⟨(R (R Z2993 u114 114) u121 121),Z6640,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4065,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1573 32),Z5150,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2307,Z5819,Z2307,Z2307⟩,⟨Z3179,Z7080,Z3179,Z3179⟩⟩,⟨⟨Z1016,Z4777,Z1016,Z1016⟩,⟨Z1858,Z5258,Z1858,Z1858⟩,⟨(R u48 Z2411 48),Z6132,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3351,(R Z7267 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3618,Z7543,(R u66 Z290 66)⟩,⟨Z1316,Z4946,Z1316,Z1316⟩,⟨(R Z2028 u99 99),Z5438,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6454 u21 21) u85 85),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3826,(R (R Z7683 u21 21) u85 85),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1457 96),Z5080,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2192,Z5649,Z2192,Z2192⟩,⟨(R u115 Z3034 115),(R Z6895 u52 52),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z764,Z4361,Z764,Z764⟩,⟨(R u96 Z1606 96),Z5174,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2330,Z5859,Z2330,Z2330⟩,⟨Z3210,Z7150,Z3210,Z3210⟩⟩,⟨⟨Z1134,Z4808,Z1134,Z1134⟩,⟨Z1887,Z5280,Z1887,Z1887⟩,⟨(R u48 Z2462 48),(R Z6216 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3417,Z7300,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3663,Z7592,(R Z323 u3 3)⟩,⟨(R Z1358 u74 74),Z4995,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u112 Z2065 112),Z5472,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2823,(R (R Z6474 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨Z620,Z3858,Z7723,Z620⟩,⟨Z1505,Z5104,Z1505,Z1505⟩,⟨(R Z2237 u99 99),Z5703,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3093,Z6961,Z3093,Z3093⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4717,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5198,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2347,Z6040,Z2347,Z2347⟩,⟨Z3253,(R Z7192 u74 74),Z3253,Z3253⟩⟩,⟨⟨Z1166,Z4860,Z1166,Z1166⟩,⟨Z1937,Z5305,Z1937,Z1937⟩,⟨(R u112 Z2482 112),Z6294,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3454,(R (R Z7341 u21 21) u85 85),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3506,Z7418,(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u32 Z1216 32),Z4903,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1970,Z5378,Z1970,Z1970⟩,⟨Z2672,Z6362,Z2672,Z2672⟩⟩,⟨⟨Z382,Z3715,(R (R Z7647 u21 21) u85 85),Z382⟩,⟨Z1401,Z5036,Z1401,Z1401⟩,⟨Z2136,Z5541,Z2136,Z2136⟩,⟨Z2892,Z6552,Z2892,Z2892⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3880,Z7830,(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5138,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),Z5770,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4760,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5236,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2389 112),Z6100,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3322,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z262,Z3577,Z7497,Z262⟩,⟨Z1255,Z4926,Z1255,Z1255⟩,⟨Z2001,Z5414,Z2001,Z2001⟩,⟨Z2748,Z6418,Z2748,Z2748⟩⟩,⟨⟨Z518,Z3765,(R (R Z7671 u21 21) u85 85),Z518⟩,⟨(R u32 Z1425 32),Z5063,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z5573,Z2167,Z2167⟩,⟨(R Z2998 u114 114),(R Z6664 u52 52),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z735,Z4097,Z735,Z735⟩,⟨(R u32 Z1577 32),Z5155,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,Z5830,Z2311,Z2311⟩,⟨Z3184,(R (R Z7107 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z1028,Z4789,Z1028,Z1028⟩,⟨(R (R Z1868 u68 68) u99 99),Z5262,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u112 Z2431 112),Z6162,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3372,(R Z7274 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3633,(R (R Z7571 u21 21) u85 85),(R Z297 u69 69)⟩,⟨Z1333,Z4953,Z1333,Z1333⟩,⟨(R u48 Z2035 48),Z5442,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2795,(R (R Z6462 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z565,Z3830,(R (R Z7687 u21 21) u85 85),Z565⟩,⟨Z1473,Z5086,Z1473,Z1473⟩,⟨(R u35 Z2204 35),Z5671,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3044,(R Z6909 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z770,Z4489,Z770,Z770⟩,⟨(R u32 Z1628 32),Z5181,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2335,Z5871,Z2335,Z2335⟩,⟨Z3225,Z7168,Z3225,Z3225⟩⟩,⟨⟨Z1140,Z4816,Z1140,Z1140⟩,⟨(R Z1894 u33 33),Z5288,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u48 Z2469 48),Z6238,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3427,(R (R Z7320 u21 21) u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z336,Z3670,Z7609,Z336⟩,⟨Z1371,Z5001,Z1371,Z1371⟩,⟨(R u112 Z2073 112),Z5488,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2837 u117 117),(R (R Z6478 u21 21) u85 85),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z627,Z3862,(R Z7748 u52 52),Z627⟩,⟨(R Z1514 u85 85),Z5108,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R Z2241 u99 99),Z5712,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3103,Z6967,Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4735,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1653 96),Z5204,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2351 48),Z6048,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3261,(R Z7207 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z1180,Z4864,Z1180,Z1180⟩,⟨Z1946,Z5312,Z1946,Z1946⟩,⟨(R u112 Z2487 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,Z7355,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3536,(R (R Z7426 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R u96 Z1229 96),Z4909,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1974,Z5391,Z1974,Z1974⟩,⟨(R u49 Z2682 49),Z6388,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z403,Z3724,(R (R Z7651 u21 21) u85 85),Z403⟩,⟨Z1407,Z5045,Z1407,Z1407⟩,⟨Z2145,Z5549,Z2145,Z2145⟩,⟨Z2962,(R Z6606 u52 52),Z2962,Z2962⟩⟩,⟨⟨Z678,Z3884,Z7848,Z678⟩,⟨(R u96 Z1556 96),Z5142,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),Z5784,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7056 u21 21) u85 85),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u115 Z980 115),Z4764,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5248,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2403 48),Z6114,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3326,(R (R Z7242 u52 52) u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3594,(R (R Z7505 u21 21) u85 85),(R Z269 u2 2)⟩,⟨Z1281,Z4931,Z1281,Z1281⟩,⟨Z2017,Z5423,Z2017,Z2017⟩,⟨(R Z2759 u50 50),Z6436,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3773,(R (R (R Z7675 u21 21) u52 52) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5067,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,Z5577,Z2179,Z2179⟩,⟨Z3009,Z6680,Z3009,Z3009⟩⟩,⟨⟨Z739,Z4117,Z739,Z739⟩,⟨(R u32 Z1581 32),Z5164,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,Z5837,Z2315,Z2315⟩,⟨Z3193,(R (R (R Z7112 u21 21) u52 52) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R Z1040 u68 68),Z4795,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1873,Z5266,Z1873,Z1873⟩,⟨(R u112 Z2435 112),(R Z6182 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3385,(R (R Z7280 u52 52) u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z309,Z3641,(R (R Z7575 u21 21) u85 85),Z309⟩,⟨Z1340,Z4960,Z1340,Z1340⟩,⟨(R u48 Z2044 48),Z5454,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2807,(R (R Z6466 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z581,Z3847,Z7695,Z581⟩,⟨Z1482,Z5092,Z1482,Z1482⟩,⟨Z2212,Z5683,Z2212,Z2212⟩,⟨(R Z3073 u52 52),Z6922,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z774,Z4605,Z774,Z774⟩,⟨(R u32 Z1638 32),Z5185,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2339,(R (R Z5907 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3234,(R Z7178 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R Z1144 u85 85),Z4828,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5293,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u112 Z2474 112),Z6254,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3434,(R (R Z7332 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3680,(R (R Z7633 u21 21) u85 85),(R (R Z349 u67 67) u69 69)⟩,⟨Z1380,Z5013,Z1380,Z1380⟩,⟨Z2084,Z5508,Z2084,Z2084⟩,⟨(R Z2865 u52 52),(R (R Z6486 u21 21) u85 85),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z634,Z3867,(R Z7757 u52 52),Z634⟩,⟨(R Z1518 u85 85),Z5113,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2248 48),Z5731,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3108,(R (R Z6974 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R Z904 u2 2),Z4741,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1657 96),Z5211,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2361 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7220 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1194,Z4870,Z1194,Z1194⟩,⟨Z1953,Z5338,Z1953,Z1953⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6319,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3467,Z7373,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3495,(R Z7384 u52 52),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1201,Z4883,Z1201,Z1201⟩,⟨Z1958,Z5362,Z1958,Z1958⟩,⟨(R u115 Z2659 115),Z6342,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z356,Z3704,(R (R Z7639 u21 21) u85 85),Z356⟩,⟨Z1389,Z5019,Z1389,Z1389⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5526,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2876,(R (R Z6492 u21 21) u85 85),Z2876,Z2876⟩⟩,⟨⟨(R Z643 u9 9),Z3873,Z7808,(R Z643 u9 9)⟩,⟨(R u32 Z1523 32),Z5128,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z5745,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3121,(R (R Z6979 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u66 Z921 66),Z4747,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5224,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z6069,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7225 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3560,(R (R Z7431 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R u96 Z1241 96),Z4915,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u35 Z1989 35),Z5399,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R u49 Z2698 49),Z6400,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z475,Z3758,(R (R Z7664 u21 21) u85 85),Z475⟩,⟨Z1412,Z5056,Z1412,Z1412⟩,⟨Z2157,Z5563,Z2157,Z2157⟩,⟨Z2985,Z6618,Z2985,Z2985⟩⟩,⟨⟨Z697,Z4009,Z697,Z697⟩,⟨(R u96 Z1561 96),Z5147,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2304,Z5815,Z2304,Z2304⟩,⟨Z3167,Z7074,Z3167,Z3167⟩⟩,⟨⟨(R u4 Z992 4),Z4773,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u35 (R u4 Z1822 4) 35),Z5254,(R u35 (R u4 Z1822 4) 35),(R u35 (R u4 Z1822 4) 35)⟩,⟨(R u48 Z2408 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3335,(R Z7255 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3615,(R (R Z7510 u21 21) u85 85),(R u66 Z285 66)⟩,⟨Z1307,Z4938,Z1307,Z1307⟩,⟨(R Z2025 u99 99),Z5435,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6450 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z548,Z3821,(R (R Z7680 u21 21) u85 85),Z548⟩,⟨(R u96 Z1450 96),Z5072,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u74 74),Z5597,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3031,Z6710,Z3031,Z3031⟩⟩,⟨⟨Z761,Z4253,Z761,Z761⟩,⟨(R u96 Z1602 96),Z5170,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,Z5849,Z2327,Z2327⟩,⟨Z3206,(R (R Z7117 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R Z1119 u21 21),Z4803,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1881,Z5272,Z1881,Z1881⟩,⟨(R u48 Z2458 48),(R Z6194 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3399,(R Z7288 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z320,Z3649,Z7583,Z320⟩,⟨Z1355,Z4981,Z1355,Z1355⟩,⟨(R u112 Z2058 112),Z5468,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u115 Z2820 115),(R (R (R Z6471 u21 21) u52 52) u85 85),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R Z616 u68 68),Z3855,(R Z7718 u52 52),(R Z616 u68 68)⟩,⟨Z1499,Z5097,Z1499,Z1499⟩,⟨Z2231,Z5692,Z2231,Z2231⟩,⟨Z3081,Z6935,Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4681,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5194,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2344,(R Z6035 u74 74),Z2344,Z2344⟩,⟨Z3250,(R Z7188 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z1154,Z4848,Z1154,Z1154⟩,⟨Z1930,Z5302,Z1930,Z1930⟩,⟨(R u112 Z2479 112),Z6278,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3447,(R (R Z7338 u21 21) u85 85),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3501,(R (R Z7411 u21 21) u85 85),(R u4 Z159 4)⟩,⟨(R u32 Z1210 32),Z4892,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1966,Z5374,Z1966,Z1966⟩,⟨(R u115 Z2663 115),(R (R Z6353 u21 21) u85 85),(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R u4 Z366 4),Z3710,(R (R Z7644 u21 21) u85 85),(R u4 Z366 4)⟩,⟨Z1398,Z5032,Z1398,Z1398⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5534,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2888,Z6538,Z2888,Z2888⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3877,Z7817,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5134,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),Z5764,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3134,Z7032,Z3134,Z3134⟩⟩,⟨⟨Z936,Z4754,Z936,Z936⟩,⟨(R u66 Z1751 66),Z5229,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2386 112),Z6084,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3319,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z255,Z3572,(R Z7478 u52 52),Z255⟩,⟨(R u96 Z1247 96),Z4920,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u35 Z1995 35),Z5406,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2742,(R (R Z6404 u21 21) u85 85),Z2742,Z2742⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3762,(R (R Z7668 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5060,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2162,Z5568,Z2162,Z2162⟩,⟨(R (R Z2994 u114 114) u121 121),Z6646,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z721,Z4069,Z721,Z721⟩,⟨(R u32 Z1574 32),Z5151,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2308,Z5824,Z2308,Z2308⟩,⟨Z3180,(R (R Z7083 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z1017,Z4778,Z1017,Z1017⟩,⟨(R Z1865 u99 99),Z5259,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2428 112),Z6138,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3352,(R Z7268 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3619,(R (R Z7567 u21 21) u85 85),(R u66 Z291 66)⟩,⟨Z1317,Z4948,Z1317,Z1317⟩,⟨(R Z2029 u99 99),Z5439,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z2786 u114 114),(R (R Z6455 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z561 u73 73),Z3827,(R (R Z7684 u21 21) u85 85),(R Z561 u73 73)⟩,⟨(R u96 Z1458 96),Z5081,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2193,Z5652,Z2193,Z2193⟩,⟨Z3035,Z6899,Z3035,Z3035⟩⟩,⟨⟨Z765,Z4389,Z765,Z765⟩,⟨(R u96 Z1607 96),Z5177,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2331,Z5862,Z2331,Z2331⟩,⟨Z3211,Z7156,Z3211,Z3211⟩⟩,⟨⟨Z1137,Z4809,Z1137,Z1137⟩,⟨Z1891,Z5285,Z1891,Z1891⟩,⟨(R u48 Z2463 48),(R Z6224 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3418,(R Z7301 u52 52),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3665,Z7594,(R Z326 u3 3)⟩,⟨(R Z1359 u74 74),Z4996,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2067 112),Z5473,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u115 Z2830 115),(R (R Z6475 u21 21) u85 85),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z621,Z3859,Z7725,Z621⟩,⟨Z1508,Z5105,Z1508,Z1508⟩,⟨Z2238,Z5704,Z2238,Z2238⟩,⟨Z3094,Z6964,Z3094,Z3094⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4725,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5201,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2348,Z6042,Z2348,Z2348⟩,⟨Z3258,(R Z7200 u74 74),Z3258,Z3258⟩⟩,⟨⟨Z1167,Z4861,Z1167,Z1167⟩,⟨Z1942,Z5306,Z1942,Z1942⟩,⟨(R u112 Z2483 112),Z6298,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3455,(R (R Z7342 u21 21) u85 85),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3528,Z7421,(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R u32 Z1218 32),Z4904,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1971,Z5380,Z1971,Z1971⟩,⟨Z2673,Z6370,Z2673,Z2673⟩⟩,⟨⟨Z383,Z3716,(R (R Z7648 u21 21) u85 85),Z383⟩,⟨Z1402,Z5037,Z1402,Z1402⟩,⟨Z2140,Z5543,Z2140,Z2140⟩,⟨Z2946,Z6554,Z2946,Z2946⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3881,Z7831,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5139,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z5772,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7049 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4761,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u35 Z1770 35),Z5237,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2390 112),(R Z6102 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3323,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z263,Z3579,(R (R Z7501 u21 21) u85 85),Z263⟩,⟨(R (R Z1278 u9 9) u57 57),Z4927,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2006,Z5417,Z2006,Z2006⟩,⟨Z2749,(R Z6426 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z519,Z3767,(R (R Z7672 u21 21) u85 85),Z519⟩,⟨(R u32 Z1426 32),Z5064,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,Z5574,Z2168,Z2168⟩,⟨Z2999,(R Z6668 u52 52),Z2999,Z2999⟩⟩,⟨⟨Z736,Z4105,Z736,Z736⟩,⟨(R u32 Z1578 32),Z5156,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,Z5831,Z2312,Z2312⟩,⟨Z3189,(R (R Z7108 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z1030,Z4791,Z1030,Z1030⟩,⟨(R (R Z1869 u68 68) u99 99),Z5263,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u112 Z2432 112),(R Z6174 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3375,(R Z7276 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z300,Z3635,(R (R (R Z7572 u21 21) u52 52) u85 85),Z300⟩,⟨Z1335,Z4956,Z1335,Z1335⟩,⟨(R u48 Z2038 48),Z5448,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2796,(R (R Z6463 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u4 Z567 4),Z3831,Z7690,(R u4 Z567 4)⟩,⟨Z1476,Z5087,Z1476,Z1476⟩,⟨Z2205,Z5679,Z2205,Z2205⟩,⟨(R u115 Z3045 115),(R Z6910 u74 74),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z771,Z4501,Z771,Z771⟩,⟨(R u32 Z1629 32),Z5182,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2336,Z5872,Z2336,Z2336⟩,⟨Z3228,(R Z7174 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z1141,Z4817,Z1141,Z1141⟩,⟨(R Z1896 u33 33),Z5289,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u48 Z2471 48),Z6242,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3428,Z7324,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z346,Z3672,Z7614,Z346⟩,⟨Z1374,Z5002,Z1374,Z1374⟩,⟨(R u112 Z2074 112),Z5497,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,(R (R Z6480 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z628,Z3863,Z7751,Z628⟩,⟨Z1515,Z5109,Z1515,Z1515⟩,⟨Z2242,Z5720,Z2242,Z2242⟩,⟨Z3104,Z6969,Z3104,Z3104⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4736,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1654 96),Z5206,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2352 48),Z6050,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3262,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z1184,Z4865,Z1184,Z1184⟩,⟨Z1948,Z5314,Z1948,Z1948⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6306,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3462,(R Z7356 u52 52),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3540,(R (R Z7427 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R u96 Z1232 96),Z4910,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1975,Z5393,Z1975,Z1975⟩,⟨(R u49 Z2686 49),Z6392,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z404 u68 68),Z3733,(R (R Z7660 u21 21) u85 85),(R Z404 u68 68)⟩,⟨Z1408,Z5046,Z1408,Z1408⟩,⟨Z2146,Z5559,Z2146,Z2146⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6608 u52 52),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z3885,Z680,Z680⟩,⟨(R u96 Z1557 96),Z5143,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),Z5785,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7057,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4766,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5250,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u48 Z2404 48),Z6118,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3327,(R Z7246 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3595,(R (R (R Z7506 u21 21) u52 52) u85 85),(R Z270 u2 2)⟩,⟨(R (R Z1302 u81 81) u121 121),Z4932,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2018,Z5431,Z2018,Z2018⟩,⟨Z2774,Z6440,Z2774,Z2774⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3774,(R (R (R Z7676 u21 21) u52 52) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5068,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2184 u74 74),Z5582,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3018,Z6686,Z3018,Z3018⟩⟩,⟨⟨Z740,Z4125,Z740,Z740⟩,⟨(R u32 Z1582 32),Z5165,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2316,Z5840,Z2316,Z2316⟩,⟨Z3194,(R (R Z7113 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R Z1041 u68 68),Z4797,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1874,Z5267,Z1874,Z1874⟩,⟨(R u112 Z2436 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,(R (R Z7281 u52 52) u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z310,Z3642,(R (R Z7576 u21 21) u85 85),Z310⟩,⟨Z1342,Z4971,Z1342,Z1342⟩,⟨(R u48 Z2045 48),Z5459,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2810 u51 51),(R (R Z6467 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z588,Z3848,Z7696,Z588⟩,⟨Z1485,Z5093,Z1485,Z1485⟩,⟨Z2218,Z5685,Z2218,Z2218⟩,⟨Z3075,Z6925,Z3075,Z3075⟩⟩,⟨⟨Z775,Z4613,Z775,Z775⟩,⟨(R u32 Z1642 32),Z5186,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2340,Z5923,Z2340,Z2340⟩,⟨Z3235,(R Z7181 u74 74),Z3235,Z3235⟩⟩,⟨⟨(R Z1145 u85 85),Z4831,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5294,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u112 Z2475 112),Z6262,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3437,(R (R Z7333 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3697,(R (R Z7635 u21 21) u85 85),(R Z350 u69 69)⟩,⟨Z1381,Z5014,Z1381,Z1381⟩,⟨(R (R Z2104 u33 33) u57 57),Z5511,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2866 u52 52),(R (R Z6488 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z638,Z3868,(R Z7758 u52 52),Z638⟩,⟨Z1519,Z5116,Z1519,Z1519⟩,⟨(R u48 Z2249 48),Z5733,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3109,(R (R Z6975 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4742,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),Z5213,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2362 48),(R (R Z6055 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7221 u52 52) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1195 u85 85),Z4875,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1954,Z5342,Z1954,Z1954⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6322,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,⟨Z3488,Z7376,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36996 ok36996)
