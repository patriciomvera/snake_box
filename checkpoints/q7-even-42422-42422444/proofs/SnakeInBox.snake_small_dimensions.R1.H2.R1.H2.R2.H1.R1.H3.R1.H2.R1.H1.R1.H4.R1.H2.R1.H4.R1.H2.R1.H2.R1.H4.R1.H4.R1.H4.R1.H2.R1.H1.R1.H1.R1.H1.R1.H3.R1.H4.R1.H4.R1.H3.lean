import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s22721 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 9297933718055750565916) (lf 1138823) (lf 1138823)) (node (lf 59927477723179) (lf 1157515274522755098) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027432081) (lf 84670180179988) (lf 14027432081) (lf 14027432081)) (lf 3277079)) (node (node (lf 112161730035856) (lf 8855256902879259574312) (lf 112161730035856) (lf 112161730035856)) (node (lf 12416639143) (lf 1157536168196784198) (lf 12416639143) (lf 12416639143)) (node (lf 6241820749) (lf 7453232285785140805654) (lf 6241820749) (lf 6241820749)) (lf 3342667)) (node (node (lf 7896026205551422750854) (lf 8855419042361449857082) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325111) (lf 7453160220494521352200) (lf 12819325111) (lf 12819325111)) (node (lf 136905372803241) (lf 8560036937906308562980) (lf 136905372803241) (lf 136905372803241)) (lf 3473789)) (node (node (lf 8191210140627843072142) (lf 1157536164036034568) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14564270279) (lf 765690004797292558) (lf 14564270279) (lf 14564270279)) (node (lf 113643749955257345633878072) (lf 891806192895574058) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7526974227183351070744))) (node (node (node (lf 13356032135) (lf 8043681221830785957916) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 141297579884570) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 91264968343572) (lf 48934106587207) (lf 48934106587207)) (lf 3490079)) (node (node (lf 96217938911367) (lf 9298239969427482083368) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416622761) (lf 1157554860163170378) (lf 12416622761) (lf 12416622761)) (node (lf 8523604059) (lf 82471560036374) (lf 8523604059) (lf 8523604059)) (lf 3440993)) (node (node (lf 50029859676187) (lf 9298239987019668127816) (lf 50029859676187) (lf 50029859676187)) (node (lf 499745) (lf 6272631650169745866760) (lf 499745) (lf 499745)) (node (lf 68727060930605) (lf 891802894092255268) (lf 68727060930605) (lf 68727060930605)) (lf 6862873421732043227152)) (node (node (lf 11544101029) (lf 1157515273717448718) (lf 11544101029) (lf 11544101029)) (node (lf 120410416455883) (lf 693632415725469710) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727732084797) (lf 909835984165224518) (lf 68727732084797) (lf 68727732084797)) (lf 9297870665461944008728))) (node (node (node (lf 110511187435657) (lf 8043555122140730982430) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702993) (lf 141298251022372) (lf 3288702993) (lf 3288702993)) (node (lf 8120901717) (lf 1062958370958917652) (lf 8120901717) (lf 8120901717)) (lf 3375405)) (node (node (lf 11879456905) (lf 9372080992216517935150) (lf 11879456905) (lf 11879456905)) (node (lf 12819325099) (lf 141303082827884) (lf 12819325099) (lf 12819325099)) (node (lf 778321) (lf 7453250302382673575962) (lf 778321) (lf 778321)) (lf 3309933)) (node (node (lf 120409073901723) (lf 9371927891819419615318) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105529) (lf 765686708946944008) (lf 2105529) (lf 2105529)) (node (lf 16174932143) (lf 90168141725732) (lf 16174932143) (lf 16174932143)) (lf 6346391609265000529936)) (node (node (lf 57727112241189) (lf 88521021014036) (lf 57727112241189) (lf 57727112241189)) (node (lf 1941709) (lf 7453250295785603809294) (lf 1941709) (lf 1941709)) (node (lf 1056893) (lf 8188248146) (lf 1056893) (lf 1056893)) (lf 9371765728147973521432))) (node (node (node (lf 13624369291) (lf 8043681222930297585694) (lf 13624369291) (lf 13624369291)) (node (lf 12282405011) (lf 891806189405683745) (lf 12282405011) (lf 12282405011)) (node (lf 67626072694859) (lf 7305604289999667413014) (lf 67626072694859) (lf 67626072694859)) (lf 3506497)) (node (node (lf 47830836387863) (lf 9150548930943806783542) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 738665108095533064) (lf 12685058221) (lf 12685058221)) (node (lf 2105561) (lf 909811795312066586) (lf 2105561) (lf 2105561)) (lf 3342711)) (node (node (lf 34636696870935) (lf 88520216551438) (lf 34636696870935) (lf 34636696870935)) (node (lf 118211393167559) (lf 909801899304763400) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528305913909) (lf 909818391979180070) (lf 66528305913909) (lf 66528305913909)) (lf 9371783738148436525072)) (node (node (lf 8560118005452542083208) (lf 1157518572789252118) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465229) (lf 738672804676943892) (lf 5436465229) (lf 5436465229)) (lf 3383707) (lf 6420178592157042720796)))) (node (node (node (node (lf 172041) (lf 6863008536317934354460) (lf 172041) (lf 172041)) (node (lf 11068532865974057410596) (lf 1157518573057687578) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 50033618231379) (lf 765702099425329172) (lf 50033618231379) (lf 50033618231379)) (lf 3490073)) (node (node (lf 43433863553039) (lf 9297996775047603634216) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292311) (lf 1157552660871446598) (lf 12819292311) (lf 12819292311)) (node (lf 6241755165) (lf 747680009434742806) (lf 6241755165) (lf 6241755165)) (lf 3359055)) (node (node (lf 84626873552489231146975240) (lf 9150666026733141884986) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819292335) (lf 675614719083724808) (lf 12819292335) (lf 12819292335)) (node (lf 136355549880488) (lf 7305676355290286866468) (lf 136355549880488) (lf 136355549880488)) (lf 3383707)) (node (node (lf 270361) (lf 141296371925000) (lf 270361) (lf 270361)) (node (lf 15638077641) (lf 1044913185855012878) (lf 15638077641) (lf 15638077641)) (node (lf 1153058409375531192) (lf 909820591002435626) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 8043483061248158040088))) (node (node (node (lf 22541666230281) (lf 8043735265026314502172) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142112670088899641358) (lf 747687700647411745) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 47834326425623) (lf 91267652698132) (lf 47834326425623) (lf 47834326425623)) (lf 3260711)) (node (node (lf 7600770206283894702214) (lf 9372080988917983051816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711622825) (lf 127550328815649) (lf 16711622825) (lf 16711622825)) (node (lf 8523603999) (lf 7453223280784909303834) (lf 8523603999) (lf 8523603999)) (lf 3539297)) (node (node (lf 1270064576834273307) (lf 9371900864724097204300) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 96718788214909369626001440) (lf 738665113464373256) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 13429734148749316948012) (lf 8707773020082839044132) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 8043465042451602014224)) (node (node (lf 161631296618535) (lf 909805195020738574) (lf 161631296618535) (lf 161631296618535)) (node (lf 119860593516682) (lf 7305649321597894688782) (lf 119860593516682) (lf 119860593516682)) (node (lf 114852675792889672121417788) (lf 108859839103046) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 8043537104443686584344))) (node (node (node (lf 900803498022609030) (lf 6863008537417445982238) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7583703057) (lf 891803990382395425) (lf 7583703057) (lf 7583703057)) (node (lf 103972048106303450790821912) (lf 1044946171204288532) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3506477)) (node (node (lf 1269907) (lf 9298122882434240004148) (lf 1269907) (lf 1269907)) (node (lf 4094124077) (lf 17247977588) (lf 4094124077) (lf 4094124077)) (node (lf 1056849) (lf 765696607235948570) (lf 1056849) (lf 1056849)) (lf 3441009)) (node (node (lf 8043618172539944263818) (lf 9372062999808240975958) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9445588753034933305504) (lf 765686711362863112) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16107815086) (lf 8560054953404329705510) (lf 16107815086) (lf 16107815086)) (lf 7379409277394614468624)) (node (node (lf 89464347826477860678582280) (lf 93461307203604) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 43435743043599) (lf 7453376396575170412558) (lf 43435743043599) (lf 43435743043599)) (lf 2105597) (lf 8043618169236979400728))) (node (node (node (lf 13758505099) (lf 8043708244528061857822) (lf 13758505099) (lf 13758505099)) (node (lf 102266796671122) (lf 93463991631905) (lf 102266796671122) (lf 102266796671122)) (node (lf 104576584825608357357961242) (lf 693636813771980822) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227975)) (node (node (lf 1252047977422454807) (lf 9372026953419035902006) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091053) (lf 909801896485748744) (lf 16980091053) (lf 16980091053)) (node (lf 9445732885817342951584) (lf 84670314856474) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3449251)) (node (node (lf 34636696838159) (lf 10805583988) (lf 34636696838159) (lf 34636696838159)) (node (lf 117661570236615) (lf 1062924286098554888) (lf 117661570236615) (lf 117661570236615)) (node (lf 1675407238955171892) (lf 1062940778772971558) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 8043735258429244735504)) (node (node (lf 32438747504683) (lf 1157536164975558678) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448841) (lf 909809593067159572) (lf 5436448841) (lf 5436448841)) (lf 3260687) (lf 7526983236581629083676)))) (node (node (node (node (lf 10134560903) (lf 7527109337371195686940) (lf 10134560903) (lf 10134560903)) (node (lf 11611234469) (lf 909815645750247450) (lf 11611234469) (lf 11611234469)) (node (lf 185823505580115) (lf 1044925280483049492) (lf 185823505580115) (lf 185823505580115)) (lf 3277083)) (node (node (lf 1216014783430656015) (lf 9371846801737359360040) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639541) (lf 141300532691014) (lf 8120639541) (lf 8120639541)) (node (lf 14832853149) (lf 765694405528338454) (lf 14832853149) (lf 14832853149)) (lf 3277139)) (node (node (lf 119307280507017) (lf 9372062984415078187066) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325167) (lf 7305604282303086018568) (lf 17114325167) (lf 17114325167)) (node (lf 8255283307) (lf 8707628904894762926116) (lf 8255283307) (lf 8255283307)) (lf 3506559)) (node (node (lf 1319065) (lf 78067540328462) (lf 1319065) (lf 1319065)) (node (lf 15638012041) (lf 7305586271203111387150) (lf 15638012041) (lf 15638012041)) (node (lf 68727732002875) (lf 1062942977796227114) (lf 68727732002875) (lf 68727732002875)) (lf 6198817661073102192664))) (node (node (node (lf 9740205152083657228297) (lf 9371927859933582409756) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 105015105904807) (lf 1157533966891794468) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609976533143) (lf 1044928579017981972) (lf 122609976533143) (lf 122609976533143)) (lf 3424553)) (node (node (lf 7600842271574514024582) (lf 9150503889449974857772) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638576050203) (lf 17247928402) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 6272640667264605274138) (lf 14967070879) (lf 14967070879)) (lf 3260771)) (node (node (lf 120407194837147) (lf 9372081008709192351820) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564833) (lf 7305658325498614562824) (lf 1564833) (lf 1564833)) (node (lf 132507057627309) (lf 1044925280483426340) (lf 132507057627309) (lf 132507057627309)) (lf 9371630615761105649680)) (node (node (lf 96218610196615) (lf 1157552657113350158) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249124504285802504266) (lf 738668411999256590) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1153060608667254972) (lf 108859839381574) (lf 1153060608667254972) (lf 1153060608667254972)) (lf 7895981166252251250712))) (node (node (node (lf 1171595) (lf 7527109338470707314718) (lf 1171595) (lf 1171595)) (node (lf 16174686383) (lf 91264968343585) (lf 16174686383) (lf 16174686383)) (node (lf 14564368585) (lf 127550328815636) (lf 14564368585) (lf 14564368585)) (lf 3424565)) (node (node (lf 3556974613) (lf 8855337975369133785142) (lf 3556974613) (lf 3556974613)) (node (lf 8389107765) (lf 6051171642093026263048) (lf 8389107765) (lf 8389107765)) (node (lf 1827033) (lf 891797396399898650) (lf 1827033) (lf 1827033)) (lf 3539313)) (node (node (lf 33537051025429) (lf 9372026973210245202010) (lf 33537051025429) (lf 33537051025429)) (node (lf 1736904) (lf 8560181037701221892104) (lf 1736904) (lf 1736904)) (node (lf 62129722695761) (lf 7453376409769309945894) (lf 62129722695761) (lf 62129722695761)) (lf 8043492064049366286352)) (node (node (lf 92919941079177) (lf 141303082745876) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448519) (lf 909805197839646734) (lf 14027448519) (lf 14027448519)) (lf 3252619) (lf 7896161310237346398232))) (node (node (node (lf 11611119761) (lf 8855419026968287068190) (lf 11611119761) (lf 11611119761)) (node (lf 11363716799950966136868) (lf 1062942977795899425) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122060556427418) (lf 6272631657866327261206) (lf 122060556427418) (lf 122060556427418)) (lf 3424585)) (node (node (lf 118208171548823) (lf 8043681238323460374586) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341791) (lf 74774575480840) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642281) (lf 1044919784133427226) (lf 66528037642281) (lf 66528037642281)) (lf 3219847)) (node (node (lf 86441664369572614550798350) (lf 88519813005320) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661570228358) (lf 1044909888528777224) (lf 117661570228358) (lf 117661570228358)) (node (lf 69826975031351) (lf 1062940779310055462) (lf 69826975031351) (lf 69826975031351)) (lf 9372080975723843518480)) (node (node (lf 102816082665643) (lf 1157552657650221078) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436416017) (lf 82471559544852) (lf 5436416017) (lf 5436416017)) (lf 3440913) (lf 8855148809891132719132)))) (node (node (node (node (lf 11208351879) (lf 8855274910680699322396) (lf 11208351879) (lf 11208351879)) (node (lf 11879686309) (lf 1157552657918656538) (lf 11879686309) (lf 11879686309)) (node (lf 64327403610133) (lf 90168141053972) (lf 64327403610133) (lf 64327403610133)) (lf 3440925)) (node (node (lf 96217938927759) (lf 8855401018067335692328) (lf 96217938927759) (lf 96217938927759)) (node (lf 12416639157) (lf 111059332120650) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 765694408212693014) (lf 14832738461) (lf 14832738461)) (lf 3391835)) (node (node (lf 7969822190145161576584) (lf 9150512912042392404040) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516145) (lf 693629117190586376) (lf 516145) (lf 516145)) (node (lf 8255266859) (lf 891802891676336164) (lf 8255266859) (lf 8255266859)) (lf 6198790635077291409424)) (node (node (lf 3020234789) (lf 1157507577135939598) (lf 3020234789) (lf 3020234789)) (node (lf 12175328519692063703115) (lf 6051225688587089690638) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 13946306041455445885018) (lf 93466408157226) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 6862900447727854010392))) (node (node (node (lf 92919001325703) (lf 6862945487022662680606) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819226791) (lf 1157552658589745188) (lf 12819226791) (lf 12819226791)) (node (lf 118761685827734) (lf 93466675986452) (lf 118761685827734) (lf 118761685827734)) (lf 3244331)) (node (node (lf 10035389090458612408334) (lf 9297996778346138517550) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 11585104751533025091626) (lf 141302814376040) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 17114587343) (lf 8707610884998695272474) (lf 17114587343) (lf 17114587343)) (lf 3211625)) (node (node (lf 120409073885339) (lf 9372026969911710318676) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548449) (lf 747672312853348360) (lf 1548449) (lf 1548449)) (node (lf 138554371571884) (lf 1044925281691566116) (lf 138554371571884) (lf 138554371571884)) (lf 7600761199080276983824)) (node (node (lf 100066833784966) (lf 78073513123854) (lf 100066833784966) (lf 100066833784966)) (node (lf 1679563) (lf 7453232281387094294542) (lf 1679563) (lf 1679563)) (node (lf 14093889002893308837950) (lf 111058593923146) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 7600842268271616311320))) (node (node (node (lf 10403045515) (lf 8855274911780210950174) (lf 10403045515) (lf 10403045515)) (node (lf 11879653521) (lf 1062940778772611105) (lf 11879653521) (lf 11879653521)) (node (lf 16711884953) (lf 8187953172) (lf 16711884953) (lf 16711884953)) (lf 3350935)) (node (node (lf 5704687637) (lf 9371873831031705026614) (lf 5704687637) (lf 5704687637)) (node (lf 12685107381) (lf 639585919380340744) (lf 12685107381) (lf 12685107381)) (node (lf 1810641) (lf 8560199061995336056858) (lf 1810641) (lf 1810641)) (lf 3211639)) (node (node (lf 14832345243) (lf 9298276037806919712880) (lf 14832345243) (lf 14832345243)) (node (lf 1468220762757857351) (lf 891787501197901832) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16175177961) (lf 891803993603883046) (lf 16175177961) (lf 16175177961)) (lf 8043564121643404345360)) (node (node (lf 128104447385737) (lf 17247977492) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197967) (lf 78073110872078) (lf 13893197967) (lf 13893197967)) (lf 3449251) (lf 9372026936926361485336))) (node (node (node (lf 94568470151306) (lf 9372026940224896368670) (lf 94568470151306) (lf 94568470151306)) (node (lf 103366442524836) (lf 93466407551009) (lf 103366442524836) (lf 103366442524836)) (node (lf 6241869909) (lf 738672810179985430) (lf 6241869909) (lf 6241869909)) (lf 3195211)) (node (node (lf 118209782210711) (lf 8043735281518988918842) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 6051207670890045292552) (lf 8523341879) (lf 8523341879)) (node (lf 1621361844068098088) (lf 84670583586842) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3375485)) (node (node (lf 122606218043535) (lf 1157515273314795528) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259986953) (lf 675618010907705358) (lf 57729259986953) (lf 57729259986953)) (node (lf 2039929) (lf 891806190211219498) (lf 2039929) (lf 2039929)) (lf 6420169582758764707864)) (node (node (lf 102266125508746) (lf 88520753365014) (lf 102266125508746) (lf 102266125508746)) (node (lf 16174948559) (lf 891797393312530452) (lf 16174948559) (lf 16174948559)) (lf 3178773) (lf 6862945485923151052828))))) (node (node (node (node (node (lf 1204359) (lf 6862972507520915324956) (lf 1204359) (lf 1204359)) (node (lf 11068316686594672508964) (lf 747686059164614682) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16174948553) (lf 84670314397716) (lf 16174948553) (lf 16174948553)) (lf 3408153)) (node (node (lf 1171471) (lf 9150404808059149271080) (lf 1171471) (lf 1171471)) (node (lf 12416639127) (lf 108857154650145) (lf 12416639127) (lf 12416639127)) (node (lf 8389369941) (lf 747680007018823702) (lf 8389369941) (lf 8389369941)) (lf 3391821)) (node (node (lf 13745439023113) (lf 9150566947541339553850) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 675614716399370248) (lf 12819325103) (lf 12819325103)) (node (lf 132506789159081) (lf 8707610890496253411364) (lf 132506789159081) (lf 132506789159081)) (lf 3506557)) (node (node (lf 1318945) (lf 1157552656710696968) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 891790796242714638) (lf 15638012103) (lf 15638012103)) (node (lf 140754200363192) (lf 909820588720734250) (lf 140754200363192) (lf 140754200363192)) (lf 7600761203478323494936))) (node (node (node (lf 1122313) (lf 8043699236229295472668) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 88521021767706) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426915254355) (lf 1044926379994693652) (lf 65426915254355) (lf 65426915254355)) (lf 3195173)) (node (node (lf 113810124955783) (lf 9372026945722454507560) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622745) (lf 141300801110090) (lf 12416622745) (lf 12416622745)) (node (lf 6376087583) (lf 6125057707475405668378) (lf 6376087583) (lf 6376087583)) (lf 3473761)) (node (node (lf 50031738724379) (lf 9372026963314640552008) (lf 50031738724379) (lf 50031738724379)) (node (lf 466993) (lf 7305649318299359805448) (lf 466993) (lf 466993)) (node (lf 62129722466349) (lf 891802894360690724) (lf 62129722466349) (lf 62129722466349)) (lf 7526956208386795044880)) (node (node (lf 12080971941) (lf 1157516373229092878) (lf 12080971941) (lf 12080971941)) (node (lf 981897982156300426) (lf 693632415859687438) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727329366109) (lf 909835984567877702) (lf 68727329366109) (lf 68727329366109)) (lf 9371657641756916432920))) (node (node (node (lf 110512261177481) (lf 6862972508620426952734) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703085) (lf 765703198936973345) (lf 7583703085) (lf 7583703085)) (node (lf 8120901705) (lf 108859570569236) (lf 8120901705) (lf 8120901705)) (lf 3391789)) (node (node (lf 7674638256168252850312) (lf 9371765743541136310324) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325083) (lf 129753177604204) (lf 12819325083) (lf 12819325083)) (node (lf 778273) (lf 765696604551594010) (lf 778273) (lf 778273)) (lf 3342701)) (node (node (lf 6862900449933387776138) (lf 9150666042126304673878) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1450145) (lf 8560054936911655288840) (lf 1450145) (lf 1450145)) (node (lf 17114456239) (lf 7305676356389798494246) (lf 17114456239) (lf 17114456239)) (lf 6420178585559972954128)) (node (node (lf 57727112241161) (lf 90170758299668) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 765690007481827342) (lf 1695823) (lf 1695823)) (lf 1056889) (lf 7379535382582227583000))) (node (node (node (lf 13624500363) (lf 9150485867354883948574) (lf 13624500363) (lf 13624500363)) (node (lf 12550856851) (lf 1157533967294447658) (lf 12550856851) (lf 12550856851)) (node (lf 50033349713947) (lf 7453178242589612261398) (lf 50033349713947) (lf 50033349713947)) (lf 3522881)) (node (node (lf 47832447000599) (lf 9298122883533751631926) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 747672307484491784) (lf 12685058205) (lf 12685058205)) (node (lf 1777825) (lf 1044919782925287450) (lf 1777825) (lf 1777825)) (lf 3375481)) (node (node (lf 34636696870927) (lf 88521021857818) (lf 34636696870927) (lf 34636696870927)) (node (lf 113812943986823) (lf 909801899438981128) (lf 113812943986823) (lf 113812943986823)) (node (lf 1675407239156768852) (lf 909818392113397798) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 9150485859658302554128)) (node (node (lf 8560118009301034123400) (lf 891795194289332246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436465225) (lf 747680004065902612) (lf 5436465225) (lf 5436465225)) (lf 3260681) (lf 6641539521041959993372)))) (node (node (node (node (lf 303113) (lf 8043600157037493141532) (lf 303113) (lf 303113)) (node (lf 97318390292645) (lf 891797393312587802) (lf 97318390292645) (lf 97318390292645)) (node (lf 1522266157846528083) (lf 891802890870751252) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3522841)) (node (node (lf 43433863667727) (lf 9371783751342576058408) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282290327) (lf 1062958374515998790) (lf 12282290327) (lf 12282290327)) (node (lf 8389369885) (lf 747680009703178262) (lf 8389369885) (lf 8389369885)) (lf 3162451)) (node (node (lf 84628054252200188107210772) (lf 9298239979323086733370) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 6051225685288554807304) (lf 12819292319) (lf 12819292319)) (node (lf 131957033337000) (lf 7453250307880231714852) (lf 131957033337000) (lf 131957033337000)) (lf 3408255)) (node (node (lf 270353) (lf 141296371941384) (lf 270353) (lf 270353)) (node (lf 14027399305) (lf 78073244581902) (lf 14027399305) (lf 14027399305)) (node (lf 69827377979499) (lf 909820591136653354) (lf 69827377979499) (lf 69827377979499)) (lf 9150287705672744402968))) (node (node (node (lf 40133852274697) (lf 8855419025868775440412) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318524510375) (lf 1157516374705487908) (lf 97318524510375) (lf 97318524510375)) (node (lf 65426781003799) (lf 891806189405683732) (lf 65426781003799) (lf 65426781003799)) (lf 3309863)) (node (node (lf 7600842263877932630150) (lf 9150404810258172526636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622809) (lf 141302814277714) (lf 16711622809) (lf 16711622809)) (node (lf 14967070935) (lf 738675006787321882) (lf 14967070935) (lf 14967070935)) (lf 3162467)) (node (node (lf 1270064576834289691) (lf 9372026965513663807564) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564861) (lf 738665113598590984) (lf 1564861) (lf 1564861)) (node (lf 13429788191944845393964) (lf 909817292467552292) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 8855121781696298680336)) (node (node (lf 161631833489447) (lf 1157536164438687758) (lf 161631833489447) (lf 161631833489447)) (node (lf 1679437) (lf 7453223274187839537166) (lf 1679437) (lf 1679437)) (node (lf 114852675792886373586534460) (lf 8707908146763358076998) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 7379472332187444281368))) (node (node (node (lf 900812294115631238) (lf 8043600158137004769310) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11879702701) (lf 1157533967026012198) (lf 11879702701) (lf 11879702701)) (node (lf 14564384981) (lf 1062960569982205972) (lf 14564384981) (lf 14564384981)) (lf 3522861)) (node (node (lf 1946361877) (lf 9372026952319524274228) (lf 1946361877) (lf 1946361877)) (node (lf 4094124061) (lf 17247977590) (lf 4094124061) (lf 4094124061)) (node (lf 663585) (lf 7453376403172240179226) (lf 663585) (lf 663585)) (lf 3457393)) (node (node (lf 8043618171440365453450) (lf 9372081014206750490710) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295867593) (lf 765686711631298568) (lf 14295867593) (lf 14295867593)) (node (lf 139654084542638) (lf 8707628905994274553894) (lf 139654084542638) (lf 139654084542638)) (lf 7526983229984559317008)) (node (node (lf 89464347826477860678565896) (lf 141300532297748) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 52232104534031) (lf 891790797048430606) (lf 52232104534031) (lf 52232104534031)) (lf 2105593) (lf 9297996766251510611992))) (node (node (node (lf 11611119755) (lf 7896161313535881281566) (lf 11611119755) (lf 11611119755)) (node (lf 1482805) (lf 141298653347882) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 693636813906198550) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260743)) (node (node (lf 1252047979033116695) (lf 9298276005921082507318) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091037) (lf 74772293779464) (lf 16980091037) (lf 16980091037)) (node (lf 2900074) (lf 84670583291930) (lf 2900074) (lf 2900074)) (lf 3473785)) (node (node (lf 52231030431767) (lf 17247977505) (lf 52231030431767) (lf 52231030431767)) (node (lf 963883583378350214) (lf 74774575988744) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 69827109511255) (lf 91267250405414) (lf 69827109511255) (lf 69827109511255)) (lf 9298140877041540218896)) (node (node (lf 1342130966160048171) (lf 141297311170582) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 7583965261) (lf 82468875190292) (lf 7583965261) (lf 7583965261)) (lf 3293455) (lf 7600770212876601507868)))) (node (node (node (node (lf 11208302727) (lf 7600896313666168111132) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 1157536165243994138) (lf 130303739125925) (lf 130303739125925)) (node (lf 185823505596499) (lf 1062939679260966932) (lf 185823505596499) (lf 185823505596499)) (lf 3293467)) (node (node (lf 1216014783430770703) (lf 9371864816135868874792) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825541145) (lf 108859839004705) (lf 3825541145) (lf 3825541145)) (node (lf 14832804045) (lf 8560054944608236683286) (lf 14832804045) (lf 14832804045)) (lf 3293523)) (node (node (lf 828750302635278472) (lf 9372080998813587701818) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325151) (lf 7453178234893030866952) (lf 17114325151) (lf 17114325151)) (node (lf 7315742795) (lf 765702104525652004) (lf 7315742795) (lf 7315742795)) (lf 3539327)) (node (node (lf 1319057) (lf 88520215658510) (lf 1319057) (lf 1319057)) (node (lf 8560262142083443769480) (lf 7453160223793056235534) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727731871803) (lf 93466273660970) (lf 68727731871803) (lf 68727731871803)) (lf 6346391613663047041048))) (node (node (node (lf 84122371432583) (lf 9372026939125384740892) (lf 84122371432583) (lf 84122371432583)) (node (lf 96218744414351) (lf 909817295487451172) (lf 96218744414351) (lf 96218744414351)) (node (lf 122060287959238) (lf 1062942977795899412) (lf 122060287959238) (lf 122060287959238)) (lf 3506473)) (node (node (lf 1187857) (lf 9371864818334892130348) (lf 1187857) (lf 1187857)) (node (lf 67624193450027) (lf 17247944786) (lf 67624193450027) (lf 67624193450027)) (node (lf 14967038159) (lf 7305658335394219212826) (lf 14967038159) (lf 14967038159)) (lf 3309923)) (node (node (lf 102814874558611) (lf 9150666037728258162766) (lf 102814874558611) (lf 102814874558611)) (node (lf 2105535) (lf 7453232278088559411208) (lf 2105535) (lf 2105535)) (node (lf 139104127393965) (lf 90167738777636) (lf 139104127393965) (lf 139104127393965)) (lf 5829873768000938803216)) (node (node (lf 819750800968704134) (lf 1062927584633036814) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1495254456089575501) (lf 738668412133474318) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 2089087) (lf 1044946171204354122) (lf 2089087) (lf 2089087)) (lf 8043555118842196099096))) (node (node (node (lf 1269899) (lf 7600896314765679738910) (lf 1269899) (lf 1269899)) (node (lf 11879686313) (lf 91268122820646) (lf 11879686313) (lf 11879686313)) (node (lf 16711885013) (lf 129749620506644) (lf 16711885013) (lf 16711885013)) (lf 3359035)) (node (node (lf 46732801155093) (lf 9150485880549023481910) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009373) (lf 6124958618387998687240) (lf 4094009373) (lf 4094009373)) (node (lf 2105567) (lf 891797396534116378) (lf 2105567) (lf 2105567)) (lf 3178869)) (node (node (lf 10478164998020239958042) (lf 9298276025712291807322) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1736908) (lf 8707754990291166740488) (lf 1736908) (lf 1736908)) (node (lf 13577380161132188794928) (lf 891803991187963942) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 8855148803294062952464)) (node (node (lf 128104447402149) (lf 17247928340) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893198023) (lf 909805197973864462) (lf 13893198023) (lf 13893198023)) (lf 3285391) (lf 9150548914451132366872))) (node (node (node (lf 13758603409) (lf 9150566932148176764958) (lf 13758603409) (lf 13758603409)) (node (lf 93091568025198314593222676) (lf 1157554858015686698) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999920078253801626) (lf 7305649325995941199894) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457353)) (node (node (lf 118209782161559) (lf 8043699252721969889338) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341883) (lf 74774709698568) (lf 8523341883) (lf 8523341883)) (node (lf 62129453998121) (lf 1062934182642941978) (lf 62129453998121) (lf 62129453998121)) (lf 3244411)) (node (node (lf 86441664369572614550765582) (lf 141296371138568) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 1062924286769856520) (lf 1646665) (lf 1646665)) (node (lf 1684415537923154006) (lf 1062940779712708646) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 5829873772398985314328)) (node (node (lf 96218878664843) (lf 1157554856673509398) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965201) (lf 738675003700232212) (lf 7583965201) (lf 7583965201)) (lf 3457297) (lf 9150296715071022415900)))) (node (node (node (node (lf 13355835527) (lf 9150422815860589019164) (lf 13355835527) (lf 13355835527)) (node (lf 12684992677) (lf 1062938033081122842) (lf 12684992677) (lf 12684992677)) (node (lf 12544308438262711230484) (lf 765703198936973332) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3473693)) (node (node (lf 113811198713999) (lf 9150548923247225389096) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639145) (lf 141300800831562) (lf 12416639145) (lf 12416639145)) (node (lf 16980353181) (lf 909809593604456470) (lf 16980353181) (lf 16980353181)) (lf 3318163)) (node (node (lf 972878685320454280) (lf 8855401035659521736776) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516129) (lf 693629117324804104) (lf 516129) (lf 516129)) (node (lf 7181262891) (lf 8560181053094384680996) (lf 7181262891) (lf 7181262891)) (lf 6346364587667236257808)) (node (node (lf 1315079681447624741) (lf 725164211931660302) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486246156383649867) (lf 6125012664882062114830) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 13946306041455445884986) (lf 93466676592682) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 7526983234382605828120))) (node (node (node (lf 110511187370119) (lf 7379454321087469649950) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745419407) (lf 1062939679260966945) (lf 11745419407) (lf 11745419407)) (node (lf 999917878962077846) (lf 909835981346619412) (lf 999917878962077846) (lf 999917878962077846)) (lf 3260715)) (node (node (lf 82209907429036952849072136) (lf 9371783754641110941742) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 94905178124558541550600218) (lf 141302814392424) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14966972575) (lf 747682208323780634) (lf 14966972575) (lf 14966972575)) (lf 3309929)) (node (node (lf 102815008776339) (lf 9372081013107238862932) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105533) (lf 747672313121783816) (lf 2105533) (lf 2105533)) (node (lf 1135039063399170220) (lf 1062939680201080868) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 7895909104260166680592)) (node (node (lf 100067236438150) (lf 88520216494094) (lf 100067236438150) (lf 100067236438150)) (node (lf 15906480331) (lf 747675608972312590) (lf 15906480331) (lf 15906480331)) (node (lf 140754602934462) (lf 111058862358602) (lf 140754602934462) (lf 140754602934462)) (lf 7895990173451506008088))) (node (node (node (lf 11476787339) (lf 9150422816960100646942) (lf 11476787339) (lf 11476787339)) (node (lf 16174686377) (lf 1157554857747251238) (lf 16174686377) (lf 16174686377)) (node (lf 1794139) (lf 129750560243732) (lf 1794139) (lf 1794139)) (lf 3375425)) (node (node (lf 10182981059645553180693) (lf 7896161326730020814902) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12685107373) (lf 639585922064695304) (lf 12685107373) (lf 12685107373)) (node (lf 2105565) (lf 8707773014585280905242) (lf 2105565) (lf 2105565)) (lf 3252619)) (node (node (lf 990895282853224602) (lf 9372063014101892137072) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 179225630408775) (lf 909801897023062024) (lf 179225630408775) (lf 179225630408775)) (node (lf 9445818463007429755056) (lf 891803993872318502) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 9371765723749927010320)) (node (node (lf 6789194545579406164104) (lf 725164212468531222) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893165199) (lf 78073245089806) (lf 13893165199) (lf 13893165199)) (lf 3482023) (lf 9372080980121890029592))) (node (node (node (lf 112160656195722) (lf 9372080983420424912926) (lf 112160656195722) (lf 112160656195722)) (node (lf 1499191) (lf 141298653642794) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 738672810448420886) (lf 6241869901) (lf 6241869901)) (lf 3244363)) (node (node (lf 6715326495144419672198) (lf 8043744288718243676218) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243487) (lf 6124994647185017716744) (lf 4228243487) (lf 4228243487)) (node (lf 1621357445551554600) (lf 6272640672762163413028) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391869)) (node (node (lf 7010483411371519295630) (lf 1157516372826439688) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 99135754527527676485877768) (lf 693632409685622798) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528440393833) (lf 8560181056392919564330) (lf 66528440393833) (lf 66528440393833)) (lf 6641530511643681980440)) (node (node (lf 102266259726474) (lf 141297311498262) (lf 102266259726474) (lf 102266259726474)) (node (lf 14027448465) (lf 909811792090447892) (lf 14027448465) (lf 14027448465)) (lf 3293461) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 1204363) (lf 8043564128240474112028) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 765696601867165722) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399313) (lf 84670582833172) (lf 14027399313) (lf 14027399313)) (lf 3424537)) (node (node (lf 25840603766799) (lf 9371765736944066543656) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107859607) (lf 141300532396102) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 8707610882799672016918) (lf 6241820701) (lf 6241820701)) (lf 3457357)) (node (node (lf 48929945346069) (lf 9298140900131284402234) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325087) (lf 8559964864919107715080) (lf 12819325087) (lf 12819325087)) (node (lf 136904835670185) (lf 747687705881919524) (lf 136904835670185) (lf 136904835670185)) (lf 3539325)) (node (node (lf 270367) (lf 1157554855733985288) (lf 270367) (lf 270367)) (node (lf 13490512009) (lf 909805195020632078) (lf 13490512009) (lf 13490512009)) (node (lf 140754200232120) (lf 8560199070791429079082) (lf 140754200232120) (lf 140754200232120)) (lf 7822122132363240767512))) (node (node (node (lf 1677860873) (lf 9371864809538799108124) (lf 1677860873) (lf 1677860873)) (node (lf 34637770743847) (lf 88521021800474) (lf 34637770743847) (lf 34637770743847)) (node (lf 48934106488855) (lf 91267250044948) (lf 48934106488855) (lf 48934106488855)) (lf 3211559)) (node (node (lf 113811198697607) (lf 9298275998224501112872) (lf 113811198697607) (lf 113811198697607)) (node (lf 16711622837) (lf 111058862293025) (lf 16711622837) (lf 16711622837)) (node (lf 8523604047) (lf 6272631660065350516762) (lf 8523604047) (lf 8523604047)) (lf 3490145)) (node (node (lf 50031738740763) (lf 9372062992111659581512) (lf 50031738740763) (lf 50031738740763)) (node (lf 466977) (lf 7453223270889304653832) (lf 466977) (lf 466977)) (node (lf 68726792233005) (lf 909817290185850916) (lf 68726792233005) (lf 68726792233005)) (lf 7600743184681767469072)) (node (node (lf 12081004709) (lf 765690004797399054) (lf 12081004709) (lf 12081004709)) (node (lf 113263389532298) (lf 693632416128122894) (lf 113263389532298) (lf 113263389532298)) (node (lf 68727329366077) (lf 1062958370959016006) (lf 68727329366077) (lf 68727329366077)) (lf 6346436649659320827928))) (node (node (node (lf 110512261243017) (lf 8043564129339985739806) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670225) (lf 765703206922960934) (lf 3288670225) (lf 3288670225)) (node (lf 5973286937) (lf 108859839004692) (lf 5973286937) (lf 5973286937)) (lf 3440941)) (node (node (lf 10403111059) (lf 8043618184630142189620) (lf 10403111059) (lf 10403111059)) (node (lf 12550758555) (lf 141303082860652) (lf 12550758555) (lf 12550758555)) (node (lf 761937) (lf 8560054946807259938842) (lf 761937) (lf 761937)) (lf 3285391)) (node (node (lf 8043492070650799079562) (lf 9372026971011221946454) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105521) (lf 8707628889501600137224) (lf 2105521) (lf 2105521)) (node (lf 17047617742) (lf 7453250308979743342630) (lf 17047617742) (lf 17047617742)) (lf 6641539514444890226704)) (node (node (lf 57727112224777) (lf 91270269943828) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523139599) (lf 765690009763528718) (lf 44535523139599) (lf 44535523139599)) (lf 1056881) (lf 7600896311467144855576))) (node (node (node (lf 10537279627) (lf 8043699237328807100446) (lf 10537279627) (lf 10537279627)) (node (lf 1499283) (lf 909820588183601185) (lf 1499283) (lf 1499283)) (node (lf 67626072694811) (lf 693636811490279446) (lf 67626072694811) (lf 67626072694811)) (lf 3547567)) (node (node (lf 47832447049751) (lf 9371909859828724056118) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091061) (lf 765686706262409224) (lf 16980091061) (lf 16980091061)) (node (lf 2105553) (lf 1062934181703204890) (lf 2105553) (lf 2105553)) (lf 3408249)) (node (node (lf 52228882915343) (lf 141302814277665) (lf 52228882915343) (lf 52228882915343)) (node (lf 118210990497927) (lf 909801899707416584) (lf 118210990497927) (lf 118210990497927)) (node (lf 1675407239156768820) (lf 909818392381833254) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 9371864802941729341456)) (node (node (lf 8560118009301034107016) (lf 1157533965952270358) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7583965263) (lf 765694402843820052) (lf 7583965263) (lf 7583965263)) (lf 3211535) (lf 6862900449926877265948)))) (node (node (node (node (lf 303125) (lf 9371765730346996776988) (lf 303125) (lf 303125)) (node (lf 11879686315) (lf 891801247240732698) (lf 11879686315) (lf 11879686315)) (node (lf 1522266157846528083) (lf 909817289648668692) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3195163)) (node (node (lf 1215997190170869775) (lf 7600959370658021179432) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 855785096552431766) (lf 1157554859894734918) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853205) (lf 7305676347593705472022) (lf 14832853205) (lf 14832853205)) (lf 3195219)) (node (node (lf 84628054252200188107210760) (lf 9372026955618059157562) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 6125012661583527231496) (lf 17114325175) (lf 17114325175)) (node (lf 136355079848104) (lf 765702102109732900) (lf 136355079848104) (lf 136355079848104)) (lf 3441023)) (node (node (lf 1319071) (lf 88519813840904) (lf 1319071) (lf 1319071)) (node (lf 15638143177) (lf 78073513017358) (lf 15638143177) (lf 15638143177)) (node (lf 69827377979483) (lf 909820591405088810) (lf 69827377979483) (lf 69827377979483)) (lf 9297861658262689251352))) (node (node (node (lf 40134926016521) (lf 9150566931048665137180) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524510351) (lf 765702099425329185) (lf 97318524510351) (lf 97318524510351)) (node (lf 65426780905495) (lf 909820588183601172) (lf 65426780905495) (lf 65426780905495)) (lf 3326247)) (node (node (lf 7600842271574581174410) (lf 9371765739143089799212) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1531963) (lf 129749620506657) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 738675009203240986) (lf 14967070927) (lf 14967070927)) (lf 3195235)) (node (node (lf 87421711769747) (lf 9298276018015710412876) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564857) (lf 738665113867026440) (lf 1564857) (lf 1564857)) (node (lf 139104396091597) (lf 909817292601770020) (lf 139104396091597) (lf 139104396091597)) (lf 9150269686876188377104)) (node (node (lf 161631833538599) (lf 141296774299662) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928820162635) (lf 738668409717555214) (lf 59928820162635) (lf 59928820162635)) (node (lf 140754468831420) (lf 1062958371496099910) (lf 140754468831420) (lf 140754468831420)) (lf 7527046284777389129752))) (node (node (node (lf 900812294652502150) (lf 9371765731446508404766) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879702697) (lf 909818389160312865) (lf 11879702697) (lf 11879702697)) (node (lf 14564384969) (lf 111058593857556) (lf 14564384969) (lf 14564384969)) (lf 3359023)) (node (node (lf 29139004497941) (lf 9372080995515052818484) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 639585915219591176) (lf 8389107771) (lf 8389107771)) (node (lf 106390194915959185433296928) (lf 891797394118197274) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3482023)) (node (node (lf 8043618172539877081226) (lf 9150666044325327929434) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14228750536) (lf 7453376393276635529224) (lf 14228750536) (lf 14228750536)) (node (lf 17047339182) (lf 765703203903062054) (lf 17047339182) (lf 17047339182)) (lf 7822131135164449013776)) (node (node (lf 97318121824421) (lf 111061479538708) (lf 97318121824421) (lf 97318121824421)) (node (lf 12322848423588720590862) (lf 891790799732785166) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 2105585) (lf 9371783742546483036184))) (node (node (node (lf 13758603403) (lf 8043735266125826129950) (lf 13758603403) (lf 13758603403)) (node (lf 33538661720085) (lf 1044928579017981985) (lf 33538661720085) (lf 33538661720085)) (node (lf 122060556427466) (lf 693636814174634006) (lf 122060556427466) (lf 122060556427466)) (lf 3293511)) (node (node (lf 100615582834835) (lf 9372062982216054931510) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341815) (lf 1044909887320129544) (lf 4228341815) (lf 4228341815)) (node (lf 1908841) (lf 1044919783730774042) (lf 1908841) (lf 1908841)) (lf 3539321)) (node (node (lf 86441664234464075638292494) (lf 10805583994) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 113263121064070) (lf 74774710206472) (lf 113263121064070) (lf 113263121064070)) (node (lf 69827109511223) (lf 91267384623142) (lf 69827109511223) (lf 69827109511223)) (lf 9371927853336512643088)) (node (node (lf 1342130966965354539) (lf 1044917583901630486) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5436448785) (lf 1062931982679457812) (lf 5436448785) (lf 5436448785)) (lf 3375377) (lf 7895918118056491204636)))) (node (node (node (node (lf 13355786375) (lf 7822257242551085383708) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884139) (lf 141297579606042) (lf 130304812884139) (lf 130304812884139)) (node (lf 1744981) (lf 90167738400788) (lf 1744981) (lf 1744981)) (lf 3326235)) (node (node (lf 96216999387271) (lf 8855364989270316662824) (lf 96216999387271) (lf 96216999387271)) (node (lf 8120639529) (lf 141300532723782) (lf 8120639529) (lf 8120639529)) (node (lf 16980353237) (lf 765694407810039830) (lf 16980353237) (lf 16980353237)) (lf 3391829)) (node (node (lf 972865490711134344) (lf 9371864833728054919240) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 516157) (lf 693629114908885000) (lf 516157) (lf 516157)) (node (lf 7315742763) (lf 765702104794087460) (lf 7315742763) (lf 7315742763)) (lf 5756068777307456864272)) (node (node (lf 1351717) (lf 78073982779406) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 675618014934253582) (lf 1663051) (lf 1663051)) (node (lf 69827243630651) (lf 93466676314154) (lf 69827243630651) (lf 69827243630651)) (lf 6420178589958019465240))) (node (node (node (lf 92918464454791) (lf 9372080982320913285148) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745452199) (lf 1157536165915082788) (lf 11745452199) (lf 11745452199)) (node (lf 999917878962077846) (lf 93466273333268) (lf 999917878962077846) (lf 999917878962077846)) (lf 3522857)) (node (node (lf 10035244966473436872712) (lf 9372026947921477763116) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 67624193450011) (lf 17247977554) (lf 67624193450011) (lf 67624193450011)) (node (lf 17114587351) (lf 7453232287984164061210) (lf 17114587351) (lf 17114587351)) (lf 3342691)) (node (node (lf 120407060603027) (lf 9372026966613175435342) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548473) (lf 747672310437429256) (lf 1548473) (lf 1548473)) (node (lf 138554573168844) (lf 90167872995364) (lf 138554573168844) (lf 138554573168844)) (lf 6862891436130552741904)) (node (node (lf 100067236446375) (lf 141296774578190) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027432139) (lf 738668412401909774) (lf 14027432139) (lf 14027432139)) (node (lf 115457138711704186634616894) (lf 1062960569982271562) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7379481339386699038744))) (node (node (node (lf 1400971) (lf 7896044219945569435678) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 141298384912422) (lf 11879686289) (lf 11879686289)) (node (lf 14564368537) (lf 7785299988) (lf 14564368537) (lf 14564368537)) (lf 3391803)) (node (node (lf 5704491029) (lf 9371846809433940754486) (lf 5704491029) (lf 5704491029)) (node (lf 8389107757) (lf 6272532570977943535624) (lf 8389107757) (lf 8389107757)) (node (lf 1826977) (lf 891797396802551834) (lf 1826977) (lf 1826977)) (lf 3277173)) (node (node (lf 10478164998020239958036) (lf 9372063002007264231514) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1630279) (lf 891787500795248648) (lf 1630279) (lf 1630279)) (node (lf 13577380161131920359472) (lf 8707755006783841157158) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 9150296708473952649232)) (node (node (lf 128105521160359) (lf 17247944724) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 909805198242299918) (lf 113813078204559) (lf 113813078204559)) (lf 3350935) (lf 9298140881439586730008))) (node (node (node (lf 13758734481) (lf 9298140884738121613342) (lf 13758734481) (lf 13758734481)) (node (lf 12416622757) (lf 93466273333281) (lf 12416622757) (lf 12416622757)) (node (lf 120960977551514) (lf 7453223278585886048278) (lf 120960977551514) (lf 120960977551514)) (lf 3490121)) (node (node (lf 100615985488019) (lf 9371864826031473524794) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 74774978134024) (lf 4228309039) (lf 4228309039)) (node (lf 66527500509225) (lf 84670315135002) (lf 66527500509225) (lf 66527500509225)) (lf 3277179)) (node (node (lf 87421577519247) (lf 725164211529007112) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729796874311) (lf 1062924287038291976) (lf 57729796874311) (lf 57729796874311)) (node (lf 1684415537923153974) (lf 91267653337126) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 6198808653873847435288)) (node (node (lf 102266259734699) (lf 141297311449110) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027448525) (lf 747682203089190932) (lf 14027448525) (lf 14027448525)) (lf 3490065) (lf 9297870667660967264284)))) (node (node (node (node (lf 11208417415) (lf 9297996768450533867548) (lf 11208417415) (lf 11208417415)) (node (lf 15906218149) (lf 1157554856941944858) (lf 15906218149) (lf 15906218149)) (node (lf 14765719765) (lf 891803990382395412) (lf 14765719765) (lf 14765719765)) (lf 3490077)) (node (node (lf 96217938911371) (lf 9298140890235679752232) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639129) (lf 1044946175029739594) (lf 12416639129) (lf 12416639129)) (node (lf 6376087639) (lf 909809596020375574) (lf 6376087639) (lf 6376087639)) (lf 3375457)) (node (node (lf 1269787) (lf 9150548940839411433544) (lf 1269787) (lf 1269787)) (node (lf 499769) (lf 693629117593239560) (lf 499769) (lf 499769)) (node (lf 1941613) (lf 8707755005684329529380) (lf 1941613) (lf 1941613)) (lf 6420151563962208682000)) (node (node (lf 99517413531813) (lf 738668406630522894) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486246157188956235) (lf 7305604285601620901902) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13946297033705294348346) (lf 93466676609066) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 8043492068447412797464))) (node (node (node (lf 110512261111943) (lf 8043537107742221467678) (lf 110512261111943) (lf 110512261111943)) (node (lf 7010555477762724118670) (lf 1157554857613033508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122060220711062) (lf 108857154650132) (lf 122060220711062) (lf 122060220711062)) (lf 3309867)) (node (node (lf 10035389090458612408328) (lf 8043708253324154880046) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 12685107371) (lf 141302814425192) (lf 12685107371) (lf 12685107371)) (node (lf 17114587295) (lf 747682208457998362) (lf 17114587295) (lf 17114587295)) (lf 3178861)) (node (node (lf 120407194820755) (lf 9150566962934502342742) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515697) (lf 7305676339897124077576) (lf 1515697) (lf 1515697)) (node (lf 17114734799) (lf 90167873273892) (lf 17114734799) (lf 17114734799)) (lf 8043483056850111528976)) (node (node (lf 1384489) (lf 141296774627342) (lf 1384489) (lf 1384489)) (node (lf 1712333) (lf 747675611656667150) (lf 1712333) (lf 1712333)) (node (lf 2105473) (lf 1062960570922008650) (lf 2105473) (lf 2105473)) (lf 8043564126041450856472))) (node (node (node (lf 13624270987) (lf 9297996769550045495326) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 141298385207334) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 6051225692985136201750) (lf 52232909840411) (lf 52232909840411)) (lf 3408193)) (node (node (lf 1237015) (lf 9371900852629469298742) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 675614712372822024) (lf 12685107357) (lf 12685107357)) (node (lf 1810593) (lf 909811794909413402) (lf 1810593) (lf 1810593)) (lf 3277175)) (node (node (lf 1302559) (lf 9372081028500401651824) (lf 1302559) (lf 1302559)) (node (lf 179226167279687) (lf 8560199052099731406856) (lf 179226167279687) (lf 179226167279687)) (node (lf 68727597867093) (lf 909818389697478694) (lf 68727597867093) (lf 68727597867093)) (lf 8043618164838932889616)) (node (node (lf 8560118009301034123428) (lf 1157515274254319638) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966972559) (lf 78073513525262) (lf 14966972559) (lf 14966972559)) (lf 3514795) (lf 6198817663272125448220))) (node (node (node (lf 112161729937546) (lf 6420241649148895789096) (lf 112161729937546) (lf 112161729937546)) (node (lf 31339772698647) (lf 141298653675562) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369947) (lf 6272640665065582018582) (lf 8389369947) (lf 8389369947)) (lf 3260747)) (node (node (lf 7895918115861830975622) (lf 9298122885732774887482) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341871) (lf 6272568599774962565128) (lf 8523341871) (lf 8523341871)) (node (lf 1621361843598065704) (lf 7305658340891777351716) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 765686706262515720) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532535098593320968) (lf 738668406630416398) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 66528306077785) (lf 891806192492920874) (lf 66528306077785) (lf 66528306077785)) (lf 6862891440528599253016)) (node (node (lf 1417261) (lf 738675003700289562) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 84667898478612) (lf 14027432137) (lf 14027432137)) (lf 3162391) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 9799024774) (lf 6862999529118679597084) (lf 9799024774) (lf 9799024774)) (node (lf 11068532865974057410602) (lf 765700457674129434) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 16174948497) (lf 747687700647411732) (lf 16174948497) (lf 16174948497)) (lf 3473689)) (node (node (lf 43432789811215) (lf 8043618178033072422952) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292327) (lf 1044943972181000225) (lf 12819292327) (lf 12819292327)) (node (lf 8389369933) (lf 747680009300525078) (lf 8389369933) (lf 8389369933)) (lf 3490125)) (node (node (lf 48929945346057) (lf 9371927876426256826426) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325179) (lf 675614718815289352) (lf 17114325179) (lf 17114325179)) (node (lf 136355549880520) (lf 747687706284572708) (lf 136355549880520) (lf 136355549880520)) (lf 3359103)) (node (node (lf 270365) (lf 88519813791752) (lf 270365) (lf 270365)) (node (lf 128106595147913) (lf 78070828662798) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153058409375531192) (lf 8707773023381373927466) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 7895909108658213191704))) (node (node (node (lf 2751602697) (lf 8043708243428550230044) (lf 2751602697) (lf 2751602697)) (node (lf 25841409253391) (lf 141297579933722) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 91267384262676) (lf 65426781003847) (lf 65426781003847)) (lf 3227943)) (node (node (lf 6420178585566483398790) (lf 9372062974519473537064) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416524441) (lf 141300801159242) (lf 12416524441) (lf 12416524441)) (node (lf 6375989279) (lf 7305649328194964455450) (lf 6375989279) (lf 6375989279)) (lf 3514795)) (node (node (lf 1270064574955225115) (lf 9372081006510169096264) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 401441) (lf 738665111182671880) (lf 401441) (lf 401441)) (node (lf 13429788193594314408012) (lf 8560199067492894195748) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 7895891089861657165840)) (node (node (lf 1368103) (lf 891790796242821134) (lf 1368103) (lf 1368103)) (node (lf 119860459298954) (lf 6272631653468280750094) (lf 119860459298954) (lf 119860459298954)) (node (lf 114852675792889672658288700) (lf 108859436449862) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 6862945483724127797272))) (node (node (node (lf 756688309946753158) (lf 8043591150937750011934) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7583703081) (lf 1157518573862993958) (lf 7583703081) (lf 7583703081)) (node (lf 8120901657) (lf 111056177938452) (lf 8120901657) (lf 8120901657)) (lf 3457325)) (node (node (lf 1237139) (lf 9371864822732938641460) (lf 1237139) (lf 1237139)) (node (lf 855787295844155546) (lf 17247944820) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 761889) (lf 765696606833295386) (lf 761889) (lf 761889)) (lf 3408241)) (node (node (lf 8043618172539944263826) (lf 9298276023513268551766) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105505) (lf 765686711228645384) (lf 2105505) (lf 2105505)) (node (lf 17047617710) (lf 765703201621360678) (lf 17047617710) (lf 17047617710)) (lf 6862900443329807499280)) (node (node (lf 89462576903014139050622984) (lf 141298384551956) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 52232104534087) (lf 765690010166181902) (lf 52232104534087) (lf 52232104534087)) (lf 2105599) (lf 7896044216647034552344))) (node (node (node (lf 11611021451) (lf 9371864810638310735902) (lf 11611021451) (lf 11611021451)) (node (lf 1532051) (lf 1157536166317735978) (lf 1532051) (lf 1532051)) (node (lf 67626072629275) (lf 8559982887014198624278) (lf 67626072629275) (lf 67626072629275)) (lf 3211591)) (node (node (lf 1252030385236410391) (lf 9150666024534118629430) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12684992669) (lf 891787497707831304) (lf 12684992669) (lf 12684992669)) (node (lf 1712289) (lf 84670180638746) (lf 1712289) (lf 1712289)) (lf 3424633)) (node (node (lf 52231030431771) (lf 141303082745889) (lf 52231030431771) (lf 52231030431771)) (node (lf 118211393151111) (lf 1044909887320637448) (lf 118211393151111) (lf 118211393151111)) (node (lf 1675405039931916340) (lf 1044926379995054118) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 8043708236831480463376)) (node (node (lf 1400875) (lf 909809593067249686) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 891795194289242132) (lf 5436465169) (lf 5436465169)) (lf 3244303) (lf 7379409283991684235292)))) (node (node (node (node (lf 9597689991) (lf 7379535384781250838556) (lf 9597689991) (lf 9597689991)) (node (lf 103915460059301) (lf 1157533966220705818) (lf 103915460059301) (lf 103915460059301)) (node (lf 185823237144659) (lf 90165456699412) (lf 185823237144659) (lf 185823237144659)) (lf 3244315)) (node (node (lf 1216014782356914191) (lf 7896107275837910876200) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3825655833) (lf 141300532674630) (lf 3825655833) (lf 3825655833)) (node (lf 14832853197) (lf 7453250300183650320406) (lf 14832853197) (lf 14832853197)) (lf 3227987)) (node (node (lf 84628054252200188107194376) (lf 9298276008120105762874) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 6272586614173472079880) (lf 12819226783) (lf 12819226783)) (node (lf 1117024664621220008) (lf 8560054952304818077732) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473791)) (node (node (lf 1319069) (lf 141296371974152) (lf 1319069) (lf 1319069)) (node (lf 14564270217) (lf 6124994650483552600078) (lf 14564270217) (lf 14564270217)) (node (lf 69827377979451) (lf 1044928579018309674) (lf 69827377979451) (lf 69827377979451)) (lf 9371648634557661675544))) (node (node (node (lf 40134926082057) (lf 9298140883638609985564) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 891802890870751265) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 93463991631892) (lf 119311441649815) (lf 119311441649815)) (lf 3375401)) (node (node (lf 7600842271574581174406) (lf 8043618180232095678508) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 67624059232299) (lf 141303082745938) (lf 67624059232299) (lf 67624059232299)) (node (lf 17114587355) (lf 738675009471676442) (lf 17114587355) (lf 17114587355)) (lf 3228003)) (node (node (lf 102815008792731) (lf 9372062994310682837068) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564849) (lf 6272640657369000624136) (lf 1564849) (lf 1564849)) (node (lf 139104396091565) (lf 909817292870205476) (lf 139104396091565) (lf 139104396091565)) (lf 9297843639466133225488)) (node (node (lf 100617059377319) (lf 1044913185855119374) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625469003) (lf 8707601871202370748430) (lf 59929625469003) (lf 59929625469003)) (node (lf 140754468700348) (lf 1062958371630317638) (lf 140754468700348) (lf 140754468700348)) (lf 7600833261072361553944))) (node (node (node (lf 900812294652559497) (lf 7379535385880762466334) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702673) (lf 1157536166049300518) (lf 11879702673) (lf 11879702673)) (node (lf 14564384921) (lf 111058862293012) (lf 14564384921) (lf 14564384921)) (lf 3391797)) (node (node (lf 46731190542357) (lf 8043618185729653817398) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074909) (lf 5682236760618164142088) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 8560181047596826542106) (lf 1827037) (lf 1827037)) (lf 3506545)) (node (node (lf 1286173) (lf 9298239996915272777818) (lf 1286173) (lf 1286173)) (node (lf 1671368) (lf 891787498513547272) (lf 1671368) (lf 1671368)) (node (lf 1974385) (lf 765703204305715238) (lf 1974385) (lf 1974385)) (lf 7895918111459421437968)) (node (node (lf 101716168335525) (lf 141302814277652) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300559) (lf 909805195557945358) (lf 114912858300559) (lf 114912858300559)) (lf 3187075) (lf 9371864807339775852568))) (node (node (node (lf 13758734475) (lf 8043744273325080887326) (lf 13758734475) (lf 13758734475)) (node (lf 64324987297813) (lf 1157552658992398378) (lf 64324987297813) (lf 64324987297813)) (node (lf 999920078253801626) (lf 6125057705276382412822) (lf 999920078253801626) (lf 999920078253801626)) (lf 3342663)) (node (node (lf 100615985504407) (lf 9372080996614564446262) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341807) (lf 1062924286098046984) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642313) (lf 1044919783864991770) (lf 66528037642313) (lf 66528037642313)) (lf 3187075)) (node (node (lf 86441664369572614550798358) (lf 1157503178686709768) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661167575174) (lf 74774978641928) (lf 117661167575174) (lf 117661167575174)) (node (lf 66528440148023) (lf 91267653058598) (lf 66528440148023) (lf 66528440148023)) (lf 9372026932528314974224)) (node (node (lf 1342130966965370923) (lf 1044923634303172630) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7583965257) (lf 82471291109396) (lf 7583965257) (lf 7583965257)) (lf 3408145) (lf 8043492070646436053020)))) (node (node (node (node (lf 10134610055) (lf 8043618171436002656284) (lf 10134610055) (lf 10134610055)) (node (lf 15906218155) (lf 1044923634571608090) (lf 15906218155) (lf 15906218155)) (node (lf 64327135158293) (lf 90167872618516) (lf 64327135158293) (lf 64327135158293)) (lf 3391773)) (node (node (lf 113809185431687) (lf 9150512894450206359592) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639513) (lf 111056177938465) (lf 8120639513) (lf 8120639513)) (node (lf 14832803997) (lf 765694407944257558) (lf 14832803997) (lf 14832803997)) (lf 3211609)) (node (node (lf 972878685320454294) (lf 8855365006862502707272) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 516153) (lf 8559982879317617229832) (lf 516153) (lf 516153)) (node (lf 8255266891) (lf 7453376408669798318116) (lf 8255266891) (lf 8255266891)) (lf 5829855753602429288464)) (node (node (lf 29140078370853) (lf 141296773791758) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 675618017618608142) (lf 50033081294923) (lf 50033081294923)) (node (lf 69827243499579) (lf 1062942978735964202) (lf 69827243499579) (lf 69827243499579)) (lf 6641539518842936737816))) (node (node (node (lf 110510650499207) (lf 6346436652957855711262) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452175) (lf 90165456699425) (lf 11745452175) (lf 11745452175)) (node (lf 122060287959190) (lf 93466407550996) (lf 122060287959190) (lf 122060287959190)) (lf 3195179)) (node (node (lf 10035389081661512728584) (lf 8043618181331607306286) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 67623924883483) (lf 1157554862176436328) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967038111) (lf 747682206042079258) (lf 14967038111) (lf 14967038111)) (lf 3178857)) (node (node (lf 102814874558603) (lf 9372081009808703979598) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548465) (lf 747672312719130632) (lf 1548465) (lf 1548465)) (node (lf 131957301805228) (lf 90168141430820) (lf 131957301805228) (lf 131957301805228)) (lf 7379400270195359711248)) (node (node (lf 95668787273862) (lf 141296774594574) (lf 95668787273862) (lf 95668787273862)) (node (lf 15906480331) (lf 7305658328797149446158) (lf 15906480331) (lf 15906480331)) (node (lf 14093889002893577273406) (lf 111058459705418) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 7527055291976643887128))) (node (node (node (lf 1663115) (lf 8043618172535514284062) (lf 1663115) (lf 1663115)) (node (lf 16174686381) (lf 1157552658723962918) (lf 16174686381) (lf 16174686381)) (node (lf 14564270233) (lf 7919517716) (lf 14564270233) (lf 14564270233)) (lf 3522875)) (node (node (lf 46732801187861) (lf 9371864823832450269238) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 7453124191697502322696) (lf 8389107741) (lf 8389107741)) (node (lf 1810649) (lf 909811792627712026) (lf 1810649) (lf 1810649)) (lf 3309941)) (node (node (lf 12684861595) (lf 9372081016405773746266) (lf 12684861595) (lf 12684861595)) (node (lf 47834058006599) (lf 891787500929466376) (lf 47834058006599) (lf 47834058006599)) (node (lf 111225898279994892218925104) (lf 891803993469665318) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6346436645261274316816)) (node (node (lf 128104447402121) (lf 10805526548) (lf 128104447402121) (lf 128104447402121)) (node (lf 122609439694991) (lf 1062927584633438222) (lf 122609439694991) (lf 122609439694991)) (lf 3416479) (lf 9371927857734559154200))) (node (node (node (lf 13758734493) (lf 9371927861033094037534) (lf 13758734493) (lf 13758734493)) (node (lf 12685058213) (lf 141298653626410) (lf 12685058213) (lf 12685058213)) (node (lf 122060489179290) (lf 738672807764066326) (lf 122060489179290) (lf 122060489179290)) (lf 3539273)) (node (node (lf 118208171532435) (lf 8043708259921224646714) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 5682272789415183171592) (lf 4228309023) (lf 4228309023)) (node (lf 1621361844068098120) (lf 84670583570458) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3309947)) (node (node (lf 122606218076303) (lf 738678858701897736) (lf 122606218076303) (lf 122606218076303)) (node (lf 57730333745223) (lf 74774978936840) (lf 57730333745223) (lf 57730333745223)) (node (lf 1684412239320891446) (lf 7453376411968333201450) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 6346382606463792283672)) (node (node (lf 95669055742090) (lf 141297311465494) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027448521) (lf 765696601867108372) (lf 14027448521) (lf 14027448521)) (lf 3522833) (lf 9371657643955939688476)))) (node (node (node (node (lf 13355901063) (lf 9371783744745506291740) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488486564) (lf 88521021751322) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1761367) (lf 909818389160312852) (lf 1761367) (lf 1761367)) (lf 3359007)) (node (node (lf 113810124955787) (lf 9371927866530652176424) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711622839) (lf 1157552661139882058) (lf 16711622839) (lf 16711622839)) (node (lf 6376087631) (lf 909809596288811030) (lf 6376087631) (lf 6376087631)) (lf 3408225)) (node (node (lf 32437673631771) (lf 9371909869724328706120) (lf 32437673631771) (lf 32437673631771)) (node (lf 499761) (lf 6125057697579801018376) (lf 499761) (lf 499761)) (node (lf 68727060930637) (lf 891802893958037540) (lf 68727060930637) (lf 68727060930637)) (lf 6641512492847125954576)) (node (node (lf 98967590600869) (lf 738678859104550926) (lf 98967590600869) (lf 98967590600869)) (node (lf 1486246157188972619) (lf 693632413443768334) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 68727732084845) (lf 909835981883523142) (lf 68727732084845) (lf 68727732084845)) (lf 8855148807692109463576))) (node (node (node (lf 92919001391241) (lf 6862963501421172195358) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719377) (lf 90170759004196) (lf 3288719377) (lf 3288719377)) (node (lf 5973385289) (lf 1044943972181000212) (lf 5973385289) (lf 5973385289)) (lf 3326251)) (node (node (lf 9731956873) (lf 9372026949020989390894) (lf 9731956873) (lf 9731956873)) (node (lf 103916399583387) (lf 141303082811500) (lf 103916399583387) (lf 103916399583387)) (node (lf 778333) (lf 747682208726433818) (lf 778333) (lf 778333)) (lf 3244397)) (node (node (lf 102815008776331) (lf 9298140915524447191126) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515681) (lf 7453250292487068925960) (lf 1515681) (lf 1515681)) (node (lf 17114734767) (lf 90168141709348) (lf 17114734767) (lf 17114734767)) (lf 6198817656675055681552)) (node (node (lf 22542605918217) (lf 141297310679060) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810637) (lf 7305676343195658960910) (lf 1810637) (lf 1810637)) (node (lf 1056895) (lf 111058862637130) (lf 1056895) (lf 1056895)) (lf 6862999526919656341528))) (node (node (node (lf 11476885643) (lf 9371783745845017919518) (lf 11476885643) (lf 11476885643)) (node (lf 12550856885) (lf 141298385240102) (lf 12550856885) (lf 12550856885)) (node (lf 67626341195803) (lf 6125012669280108625942) (lf 67626341195803) (lf 67626341195803)) (lf 3473729)) (node (node (lf 30238650343447) (lf 8855401025763917086774) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 693629111150739464) (lf 16980091067) (lf 16980091067)) (node (lf 1777873) (lf 909811795043631130) (lf 1777873) (lf 1777873)) (lf 3309943)) (node (node (lf 17044242358287) (lf 9372081032898448162936) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167328839) (lf 8707773004689676255240) (lf 179226167328839) (lf 179226167328839)) (node (lf 68727597867061) (lf 8707773021182350671910) (lf 68727597867061) (lf 68727597867061)) (lf 9297996761853464100880)) (node (node (lf 8560081976655523119240) (lf 765694402843910166) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8191291231262545068174) (lf 693636807732150292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3547567) (lf 6346391615862070296604))) (node (node (node (lf 112161730035850) (lf 7379517376979811090472) (lf 112161730035850) (lf 112161730035850)) (node (lf 65424633159703) (lf 909835981346619425) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869853) (lf 7305658333195195957270) (lf 6241869853) (lf 6241869853)) (lf 3293515)) (node (node (lf 7896026202252887867526) (lf 9371909862027747311674) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341855) (lf 7305586267904576503816) (lf 8523341855) (lf 8523341855)) (node (lf 136905372803273) (lf 747687703600218148) (lf 136905372803273) (lf 136905372803273)) (lf 3441021)) (node (node (lf 8191210140627843104910) (lf 765686712101060616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399367) (lf 747675606019375118) (lf 14027399367) (lf 14027399367)) (node (lf 113643749955258445145505848) (lf 891806192627138602) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7379400274593406222360)) (node (node (lf 59926403964965) (lf 738678859909857306) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948557) (lf 1044919782924828692) (lf 16174948557) (lf 16174948557)) (lf 3211543) (lf 8043555121041219354652))))))
set_option maxRecDepth 524288 in
private def p22721 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35e1a585c70b9a23a406b88850bba008c2e488ef09c20d1c1a088dd0a423ac445648dd8b92171c47785cb11da23742ae8e29157d035e06b8e29157e171c2e588ed0b9223bc2ae834b11b91a562ee80230b8e172c47684e1068e0d042238eae883717242e388ef05ae122c2e688e907e609240c585cb11da16f41a385810dca1b9c2eb85d90c2e17c435081530172133408e8165010604dc42640d78b8e173447485c911de14844568ec50bba008c2e588ed0b7a13841a38341069623742ae84410906035c27685810dca175c34a841b02361f040678eb481af17242e388ef0696237424185cb11da11042ae85cd11d217740118521115a01d43ad83f3031616f427284e1068e0d141a0839303ca078c010819d0376230c168823b136a01bc03b8007101a032406b8a21026e399c0b2884c8bbb38a42e385cb11da173447485c911de0d141a08ebd09da13c444285dd130a079429088ad033a230c2af89888bbb171c2e688e90b9623b475e84f1110a172447785bd1d82011402187c10eb606241f98ebf11ae147c05e85f50bba1b3c2a94ebf8b8e173447485cb11da3af4278888500861d6c02287c1007a3b0c7608ebe9d8f01840034ebf8b8e173447483f30b9623b4223818909b60d1c19d80bd0bde17c42f985d70bb2176c30b86050cbe1a8c086816b101a01b474a815a82d703742e485c711de16f426983470666122c16b84cd02a60ca40b5811d02fa213275ecec51d7e3af2762c5c70b9623b4270834706820a5c7618eae9d7b171c2e588ed11ba11042e488ef0aba17344748ebd0a3e235c29088ad0b7a160437385d90be201d43ad82491d7701d43ad818b1d753af67148ebc9d870a5414b8885008a1f02760c24704922214021875a9d7f38a42e385cd11d21724477834b11ae147c75ec98507222ada75dc3f301792a6e2338a9a9d7309241f985569d6f0b442d54eb580ee2032759c2d7091616042d586e50df71bf437d4eb180ea1d6c0148eaf82361f02756c0750eb53aae75388c29d5301bc0034e298b9a17247144ea7833a09e2752c5df0c153a8e0ce81dc9d4327542bd89ce91b32364253884c9d3f03241634e9d89c20d1c1a081170022046a74dc05f000d3a6631c868e9d2f014c74ac0c9000d19be316866f06b93a4e1a283330042006c11e4e9180b2001a747c1fd1b953a362e685c90a693a2e182813f02fd162628085889d13094c0ce81da90033a2416682c910013a263fe82d51039399e73381549d0f171c2a341378666134c0bf4133826e04cc0034e85831e056a741c0c9029939862668e6108353a06171818f026a056a520c5cb148139fe17381a49cdf063c16e8301069105260d7828c828f052400281468ab70fdc2568e791cde13a41d0845106a5100e2e684030ab539f626984d5069139ee2e6855a9cf3123424783529cef0e841ef4e758cba0ca26e5c4eb1b9607aa739c451083939be1fb8e6f09d1397672e83289ce306740f2415982b213a2737c38107bd39b61b180069cd7177c3544e698bb21b9a733c4cd0c2e1bf434f4e658dfa190a731c3b907bd398634f86fd0d291a962ee86a509991c1e266869d0bc21c1c2dc46878d4e1a1a72fc3290b72397632d8e5b8e121c1a2ffc6f10bfd396669b84631a5d395e0f1802107253956095868f0c1f1b6c3074a47846207ea520c5050b1128fe51f8a41069119460c88e4f09c20d2230cc15504e61864374865082270644089417b831a05ea4e2c9c5138e0d22522ca45148e0d22707ce0f0bfd18ee30886c50c75394e28d81ea9ca300246064ded9bda07b2727c191023139360c6830502f5392e70786249c9319ec34746f782561674309869b0ded391e2f386689c2710a4709835c8c4f189c2f3c6db0bcd194e38486528b7316fc2dc4e458dfa185a721c5c50aaa18a619486cb0d9a197a2e9c12b0c22174c33e839e8c0318042e986290355390637e86c69c7f1a3c71ec6db0de538ee1c183689c73015410880788d131c2434446bd8dde1af22e7c5cf0d7a149a71bcdfd035138d635684ea9c671b143004e1d9c3a0d6a718c69b0cd938be11381ee9c5b003c0544e2b800e003c0f14e29878214d270cc3c31bdd18fe2e685cb1c3117562ea863e9c4f146c1cf8ded03dd38966f1835a9c4717543164e218c5a0d7c337c5d50cdd179637885e49c3f17342e585070a120dcc0de835b03523876336869b0c55386e2e685cb09e613d44734e1989e613d44a14e17884e38561af8e13882638463338e0f8de21a3233dc6db0cf537ee2e685c91bf538361dc83529c1717342e483450676015c1dc8535043e01fa2fcc6ef0bf1382620f84129c0f00440034e058d361a4a358c6b109d5380e27584110d631ac4348c6c50d21380620e83509bff0e0c2834dfd89d6189437886ac9bf70edc29a40d381a6274a6fcc6b109d537de2898dea9b93372433d4df5806e030a6f9cdcd03d937c61d58dea9bd301446f44def9bce0e7a6f6c63d0cff1a6c33f4deb9bce0e726f4c01b000d379e2e8867a9bcb0d7c6f1cdd10cf1378613f81aa9bbf031c6eec017000d376e0288dd9801e001a6ebc051000d3756275835f1ba71ab46e8c6f10ccd373e2758dcb03dd18e636d86388ba31744357c6af09d537362758dcb8c72372636d86ae9b8f1bc43124dc58b9a171c11a85469b870fbc12384f30aa9) (ReplayFast.packedGroup 6 0x3c73149298b9a171c00080031cda00f447280a50a8d09ce2e385cd11ae1f6411f8245048222fc45188b5036209cc4b98011002a23b44df464f8b8e17343b780010b96256c46b87d9052e111c2e4895d122a00ac491827300fa274c2ae834b127109ce0118341068a171c2e68029114624ac0ed81950056248c46a84ed0b96256c14b84470b9225742de89291d12232c2af864f04e524ae2e685c709a60d1c1998019003a06c44cb8181117e021443c49298b92171c2e6895d09b60d1c1a0833b05ae0b441668833119624340ad8e89025e00640d88879132e021445f49158312043c05e88f58c0a1ba42f848ed8b9a171c27084d306820ccc21d828d128a038c03748e98b9a171c2728347068a0d9c00a8365126a030c491876f0056021c4b748e58b8e17342728345068e030c3b788dd89a60f9c1f689351cc6034a46bce9d118e031c2e685c7000e0144029805711ae20cc46c81378b8e17341a3813710f2136c2698a21024211cc4a848d98b8e17342e4895d0b96256c27084db0aba107449c48d789b60d1c19d88d6918f0d1c1a084e1022d18263538608916717342e3823b0a8d055616b81548eb7157c75b46e58b9a171c37284ef0eb51b962e685c70dca248a2ebc4f10bad224e26686050dd21a82448c5db0be5219e30f8170904b1c2430f46d98de21b623e7c1d103451f0602981368ecb2a34557842715811d6e27a88a28dcb13c444841698b9617242e3895f0ade252a017c5cd0b96143c2e3895b0fb2228c49184f5005e260a069c1691d1a171c2e6892b0b9224c43b2852111661d6c2e5892f09c2136c1a0833b04f2194420e88c70f9e24a42af80d28c9f160432786fd0dc91d967468169147a00344e8465d87220d3a30cc5cd0b96075c28445df8bbe17da2ebc02913050d66064815a85230d64138cdd309d505a62e585c7125e17344958169112613c474685c9126209c41488ab70b3e2af2148c5cb0b9a05a428442718b96171c49785cd125605a444984f10a122ae20b4c1950b8e172c49785c91262173449585bd02d2245422183ef09de175c459819d118e157c16882910b0209c437245d78486148416a82090aae39043214169832a171c2e489310b9a24ac30c802300861d940c5824907e602f42f785d70c8605a4463819d1166148416a820882d3171c30c80450f9e010c3b285cb125e1724498855f02d118662e385cb125e172449884e109b618642ae841d125119062728347068a020403f8051018518660ca85cb0b8e24bc2e4893109ca13841a38345068219743b280c300a21904412807f09160b5c0ce88c70522186406687c08c33061c30c464189ca0d141a380c30106065474685c70b9224c42e6892b0b7a138426d8341067601c445982430a420b544b389850412190432385e10bb6187c380811b13a2056c2d587cf0206047425f89f302da05d4433465d89b60d1c19d80b30cba0674040807d11af014c0ad465d8b8e13841a38341118e1f040b4c5cb0b8e24bc14885c912620b440ca84db068e0cec2238169019a20940ad80530cba09c62eb864f04e119762e585c7125e0a442e4893105a217344958249031616f432e86e50652160427688d50266001c47a812d05e2219a0b4c5cb0b8e24bc22382910b9224c416885cd12560fcc124818b032a16f42698347066609cc32785d70bde180c32e80b902160ca404180dd02d2060443348d589ca13841a28341007a395a461c02103c522b62e685cb03a61422355c6ab09d522162758dc90735185e30b86fd0c0520362ed86ca8f83046c3e7475b868a0cec02a821e8d2b16041be86eb0ce71b34339441b806a001a04dc345068238aa037c5c70b9a23a404d88d507de172c47684ef0b9223bc03788ad0a4216f412185570d8e175c3218e29157e157c46182d506820cec104816b832a09e2037c5c70b9a23a42e588ed013623542778e290b9223bc1a0833b0836157c461806f11ae147c55b82790b9a172c0ce850e80df171c2e588ed00de1f0414b81890136235422185cd11d20fbc34a807700ea20343ad82491d7617bc2f885f30bae17642ed86170c0a197c351816b021921362ef86348837171c03787c10b9a23a471485c911de2afc28f88d708361a562e3806f0f82026c46a802b1d5901be34a809b0ca201bc1a746958b8e173447485cb11da026c46a84ef1c52172447784e1068e0d0419d88ad0a422adc55f855f118609e408d868383b2068220dc5c70b9a23a42e588ed01362354277844307de16f414b85810dce176420d81890be22034038875b049202f220dc5c70b9a23a42e588ed0136235427784430b9223bc2de8eb30836147c3ad807511ad194627083470682045c74e80c7000d17760638e0681af0314703409b89ca177401184e101360e4c27685c70b9a23a406b88d707d61724477851f090e172c47685bd06820cec1d986830d0a175c2ed86c70e02155c18f8243048e16ac45688850abe3aaa04dce290b8e173447485c911de035c46b851f12ce0fac24385dd0046172c47685bd068a0d041c18651156e13c444281e303760ecc34a86830bae1a7c36384cd01361d6c12485528137171c2728347068a030c04d809911b119462e385cd11d2172447780d711ae147c2ee80231c52134c1a3834506820cec199801b003e0d940c0865113e6239442680e10f81)) (q (ReplayFast.packedGroup 6 0x8c13784ef09e2249c4548247008a010c3ed877103120a5c22383f3017a17cc3668607021a03740c080e110f50f962e485c706820cec41a80cf019a24ec466834b04f20674040426f87de0e441f78247005e17242e385bd09ca134c137855507ca0fac49b8e63126109be1f78ab9048e008c2e485c70b96257c1a0833b0d961b4436686650c6a143c3ed804511520a540e58195139e09e413788cc8a1f181c3758965151217242e385cb12be16f427084d3052e111c2bf810d085a03743214247805e17242e38247049222a4021877087df008c2e485c70b96257c01785bd124e0fbc221850f0fb60df433a86a70d9e15546e18249115200fc3b8450f8a1e03742e485c70b96257c4938443005e0fbc0118189052e043430586650cee0df2287c5c90b8e0d1c2698333030221ec46387db0a1e1f044f8450f8b8e172446387db124e008c2e685cb0a1e076437c85c90b8e172c4af8297005e16f41a0833b04f2233434a861c8df3171c2e488c70fb6134c1998347030221ec3e089dc8d2b17242e384d306660d1c0c0887b04de1f044df40a38b92171c2e5895f005e16f41a384e109a60ccc34a892707de13bc22180a3002a00440c0887b0ede2a244f887c10fb600cc01c87711152092414a85550d961b3437586f90afd1f062e485c709c2134c07046f9885a190a051c02f0b92171c2e5895f0d2a249c277834709ca13841a2834101861dc437c801f02321f6c01580a313051be601785c90b8e172c4af8695124e13bc27284d30ede26c454486f9153e0f7c1e489368edf1a5405146f98d2a1b9e1dc834e8d2b173427284d311460d8c1ef86950dce3a1a34ac8a306c600bc2e385c90d2a1dc41f982490316172c4af85bd068e138426983330046004401e803b030222a43ed887b09e20a5422385550d961b3430380e102191b9e34a85cd0b961394270834506820ccc1c985090362076c11e800104221b8e1dc807c8beb1a9c2fa4695868e13941a28df48c9f09241f980b881c30384321c43b1295187e74b815a8baf175c454461d87de13bc22186948c0b17342e584e509a60f7c1b185068bc307fc51c4169870a0d3a071c5c90b8e05a4071894a85a31a9c30e40e381c627da085c10b1062207c09287f68217042c42f8121120d05be110854a826b18a42ab4133805e172c2e3891109e2222a085c123023e21da069c2b703d901be007805b000d00be2e485c70b9a25742e5895b11ae1f640c48447052e01bc4658605021618142e385cd01a621e401788d70fb2062426d83470676056c08e805302660b44003890d0df204d417885e112a2187c251816e85a317242e385cd12ba172c4ad806f1196157c168802f0b7a014c0998007121a04d44a8847d0b26169a0aac189091603340aa461789b60d1c19d815a8c0b17342e388d70fb2034c43c80e1128a037409bc4e109a610da037c5c70b9a034c43c802f11ae1f6446c8137000e031c130806f13e904de2e385cd09b60d1c19d805100a6015c0ad8137106517be75089d28bb703142ecc053000d0bd6374860481a7034c017800705ab134c1a38333018e03240be427381ea001a085c833091603340aa86170215034e1a380510f8101be06f806e81430f6c2a5409587861512017c5c70b9a235c3ec802f0142025404b854a8143171c2e585cd12b613941a383450186004400a8013006e00d4372850f11da27c2017c5cd0b9600bc050803d0a0e17342e380a100260d14199800f0ede008c017803d12460fc41a081dd01a6080e11e80b481a706542e385cd11ae1f640c485c912ba079c10888b505aa090410180bd0c861bf42f740b58b9a3a1a050c02f0b9a0d141a080a10146078c0d88e86814717342e58506814300bc13985c70b9a1dbc2e5895b11ae1f6414b8447031217244ae85bd09b60d1c1a0833b11aa13b43278083002e0064051893507ce034c45f80a110f2129c05a8319048222d474488cb0abe03342c088330dc6056c2f0811d10cd02d62e385cd11ae1f640c48341066602e42ec82f70169034e2e385cd11ae1f640c48341066608fc05c85d905ea02d6146806e8147193c00c8083005e235427685c70b9a235c3ec876f04e6172c4ad8297088e06242e4895d0b7a028c0528879117e0bec11f85d9017202d426083ed0206034c0b9834b0c3e24e42f0855d0dc616022ecc5c70b9617344ad8297088e06242e4895d0b7a0d042f885f30bb2176c373865f0b020ca42af82d511963a2445a464f8b8e173446b87d90ede00bc32784e50002134c1a283410666228c1ef8e87077206c411e807d0422076a451c5cd0b8e1512327c003000217342e385cb09a60d1c1a283410666007c00d80210302078c43c88e90a0e251473680e1126a021c4cc402f8b8e17343b780030002235c3ec8189114600a4122864f005e23742ec85f1017a02d41f38083126a39b447248dd848a00a42e385cb0b9a256c14b84470312139427086050c62043406e88dd072613b40e481a711d9237600180010b9a171c2698347066639b400d893512de060404388788c9f171c2e6876f1146091446b87d90052172c4ad8297088e06240078011002a004c32780bd0be2176430288ed0219193e2e385cd09ca2372139c5c70b9a1dbc001800111ae1f6427284d304e6193c1f683e707e2034c49a89231cda24a4451802912e6) (q (ReplayFast.packedGroup 6 0x17dc333845b0df1066e2e385cd0a8e08dc46684e50a8a134c1ef806304420f0c2e584e1058a03240fc83470a12387c0de8a91152a2a3c5428433035218ac31686250d36196437886930d6a1b84311819b04d209ec1f2887f1bf61d921f2c5c90bee15dc22d840b0ac21574464419b837a07f4135819d033628c21a3c4e50b8e17342a284d30a8e08dc1ef8063119a0b140fc80c9044237142e585c9068e2a445448a95151e15ec1f2827b035a18b432c86b50dc213ac2ba85910b16243a1f2ca89152213842698433068a0d0413483e50cde3a8c2b843e59522138426984330b961f6444d88e0868f171c2e685450786151c11084e509a608dc1ef834704f618740d688990c5a19646fd86b510fe1d921a3c4d30b8e17342a2854709ca08dc1ef8063068e19bc1f24347919a0b140648dc50b8e17342a283c30a8e088427284d3046e0f7c0318347066606043ec814d06be11043338e8d0de21ab431f88c7157918fe3ec835f0cda1a6c31581a909c2134c219863f10f21f422f5c69b0bd52356216835e90f30d6c43c86670dca09fc37889f30d5a21fa466c4e50b8e17342a284d30a8e08dc1ef806309b611c446645718ae218d2469c4650825234600a8006919b0ee41d348cb8026001a431c57b0aed1d8e43180870ec5190e2e68643119613d42788916919717342e5893309e624622b8c5710c151b761af85770cd61b1436e46f58d8a1bd2463c87f156d15c62b886748c8717342e58642911f223c53d48bf837a38da44cca9511322b2a450c8a114b922d65448abb084e2aaa454c33b06660b1a453cdcd1c5d2286525842714a9223e535842714c5182e2e5860b111d227e12f81a49137292c13f89e49133109c55a46e594be09fc4fd460b8b961b9431f860a911f1b9448e84f1111d225e44b8a9b1429225e2328461142522562e585c7005e2554278889e911b2b2c2bd8ac89117136c269846c910717342e4802f129e163c480488188b6104a43fc51109d521e670e81ac8bef17242e385f70bae23fc2c688fc90d7109c6ea4867858a11ca379c51708ce0e7a2fbc5c90b8e17dc47d45d18ba21bca40fc4650d29165600b85948fb31dbc40f8a908edf1f643b748338b96171c017894909de247a418c5cd0b96250c2b688de8fa3138426d841d068e0d0408b84d308662a4455989d513ee2b1c20b842910d6236c06f87d0903f2a1421589e48fb3109c21689ea8dcb173437247c18442373a0b7c3c302dd17be2e685cb0b9217ba3b7cab3085227da3acce3106bd1b9644c863f123518d62e585c7005e1b9431a84f312491be6378868d08251bae4bd8009138916560628175020116462c8859501451b2e21386958d62104a33ac5cd0b9619d470d88d109e2234a33bc5191b9d19d62e685cb1102220c277887e8cdf139427085dd072519466fe81aa8c87225444b84ef111918d62e585c70dca229a30fc01702ea02c230ece210359182e277889a8bef24fc2c789408be71ad427545ef92b2228427a89208baf165c2c980a28b7b146c442457f844e372a045c5550ea2022c3ac4555810e0224422450f88ce145c6f5449586e6101e2758dd306b50976203825d0185110e17585b088830fd473b43fd87fa123c27444358b8a15521f7c4950b5d0e8e16b85a8823303cc14e811886b3113425983f709d10b5600b80a6848f015c1d14119889e045a059c0170bb5028e0518051048e001c1a080a3002e0064199828d0165038e33781aa8167171c2e483470682028c00b84e1001e04643ed80b306f623bc07184e109a610d2123c247016617242e385cb12be0d1c270834107ca274c1c8811b0fb6110c49d8561119a098406382d511de26fc06f887a848f000c05985c90b8e0d1c27084db06820cec1f2839102361f6c221893b019e187c41a40b38146020c2e485c70b96257c017834709ca138426d833b01660fbc221893b0882143c27784f1124e22a41c9803d008601140118247000e1dc43ed818b07e602ec14b85f30d9a181c08780cf06b220d2287c9cf0b8e1724221893b1572105c555444389c2136c20e43ef80a2028a1f2c4e109b638020adc23303f502ce2e385c9068e138426d833b07ca00140648651083a02cc0ad87db1276033c41a43e59bd2028a1bdc5cd0b9637fa14ac055000d09be4da89b10af626da070c2950395028e07085c90b8e0d1c27284e109b60d14051877101860e1470040a38146008c01783f30492062c07083550b92171c2e5895f017a17dc332867704de249c277844306f509be1c280e0814703842e485c707de249c0518383016717242e385cb0bde257a051c5c90b8e0fbc49383470682138408d87db0166038405185cb12be00bc137838307ca175a1f7c5c70b920d1c1a084e102361f6c2e5895f0a1e00ba070c0a30b92171c1a384d3066603841f7887a87d70ee402b807a81c317242e383eb09ca0d141a380e101861dc42e5895f005e1384269834102361f6c2878927072615fc01488a907ca265c4e58085010e24dc70f83df138e37144568e0a8aff03842e385c909ca0d141a380c30ee20fac270802f0b96257c1a0811b0fb6143c49383930b9a25cc1f285088a1f111c1f98249031613bc01580bd06fa17dc332867687df06042ed817e87d7028c137c34709b60cec30f40e18b92171c2e5895f005e0d1c27084d30666) (ReplayFast.packedGroup 6 0x13d452d48678b9a172c26d84d3129a219c484451f8b1e145c2e685c71b8617cc1e185d5125d13ce736837309e63a1c28f8e2914ee29cc36d851709d619fc2f985d51d0129de290859f1c0229da28fce890a3e145c46e88a29d13145c52dce29016a37141108e3714b53a1e736851709de0dcc2e585c909b6134c1a8841508da254c2308df90d6e158c5584e818a2e17342e3839b0d6a0f0c2eb892f925e152a35ec6bd0a55380628b85f30d5e175433d8e0102df17342e381eb02de0e7a73bc6a30d5539b67148aa11cd638a4550851109de0dcc6fc86b706a210542b18aa29cd7167c55149f3838206a2452c9830012273a2f7c3730b9617242f784f309de2292499c0191d21222628d8888912b06f44f9488992660e6a099c8890266175c44a48898b9a172c2e48e6b0bae1634485890f09e22222735c5c91106399c278889d0b1e221a733c5cb0b92398e4a9858f1205397619d83331d3d374e6e985529caf17342e38345066608f41ec85448ae715ec2b94e418b9a171c1e985449c5f00541b74e2b842e01540fb4e2581ea05f2483c9071b862412710c04301851a5e37d86969c3b03247484e1b88c2104a705c4610d2938062eb81ec9bf70b140fd4df58042076a6f2ce350d5213f26f1ce250735374e406870e9b9307445644dc38b1a37ba548c57b1521361e02b8c1587760e92564c013036d026e0018019013525ee5648983038225ea564c1bf038a295a560c29f0b0d2afe02e8006957300840dd4ab3861e05fa54dc45108960da21c0c38106a127c62bd84f893df27c44f78348950b113c08d4a638df639d252acc5100122d9a45fc227117d15a61a984150ad1292e170824b069128f60e881a094632cd4510c009184128562bd84fc8acb15ec2b248bf917e28521ffc40304b60d3c1ff8e7a942b3a3c0d049f588aa045a4f9c26b034527ae35784eb0cf638c437749e583b2068a46bc42711ad27760fe81ec93a7031c0be4935885624d24e8c42706b9272e0e981b6938f39742db49c58d5e13ac33d8e050736103c1e1841f06d5231e23186af09d619ec70288c68807100c12d8257034124ce4998680937f003461e492f844207ba1e8c3d1125d26d60eb804c93330a7c2c24997801a2b9a377c3c90dde0d6a4c4c1c3035526165948009182925ce00a8967963e002460349658016256e0068ae292970aa42c2494987560d4a339c37d0ce61a7a4a2c00d1599250e0068c2092830e0c1a746bd8d7a1aaa43fc87f08251d661e4875883ab075414281b8927f39242084159801a002c5734145828a063c0ac493b882e103a447c463111d24e6724839e926f0e441a8493584fe03aa499c5d503d524c61c28350925f0dfc1b6492b8db60e6a494c27f03591bc631083288dbf1bc436f48d784e2235c493c351082a23ba492c27106b91036206834c92470e0c1a8492186a20d3c225849309d11b363668cfc923f070c71b491d86e6246e20a83508aef06fc71b42f98aee15cc2df82f90eb616da206c415081924661bc835c922f064c03c490d83a2067a47fc57b0acd23f60048c0091df1bc427548ed879237941cd48e9869e0d4c1b9841511cb0d74470ce11081d237e2318dea91bb0f0c44244018802030a46dc3f31c8523661df835291af0dcc1ae48cd884e10ac63948c987f2096c73d48c78d8a0e7c20f88a187860dc2447c39f1c921b1243fce490d6921e611d81b6906315ec3e8ce350db215da384c4630e111d6e35287108e130e7420886fd875610541a946f19c0a103a377c39b0dd30dcc36dc3ab069d1b561c2801500911b4e00f85da8d9b003460e46c588c6104a35fc3c906bd1ae62a986a7901a1a7a34dc19b111d1996418802e874717041d146598b861d6a2c4c5cb0b1116062e1858082a7061c0a945b58b7e16d22dbc5bf0b6d02de0c580b6817b062c05e40b9831602e22abc5c50aad043e0c4810e82130624084410d831204322d3c5c10b4d16ae2e085aa8b5317042d445538b8a154a32bc6650cad192e332864a8c431a9c31046158cb21852309c69b0c2517ee34d85fa8d0b1b3434246478d9a191a338c6e90ce11a6637e86988cab1bf432a46b78d8a1b52308c6c50c211ace36d86be88931bc422446a98de21ae2351c6ef0da51a8637786b689d71acc27544cd8d52133234fc6a309991a7635084cc8d2f1a7c26646618d3a1332224c69708910ca633083288cbf197c194416d830a05b20b8c18502e102ee0c580ba82e706140b943ef8b920fba221c5c90885193e0c5864e8df3171475c46e1831a3a2a061c193018506060c6818082fb06340be46b58a360e72356c5c51b85046e0c8811a822b064408a41178322045a2c3c5cb0b0d16162e585848b07172c2c1417f831a05fa2ddc5c70b7516c62e485b08b5f17242d745ad8b9216b22b0c0550ac109760c9825c8233064408c469389223a02337c063075119b60cd8a628c631ba431846638652133473586628ccf118c1cf465b86e60d6a326c65b065118fe19486650cc518b61ed801b06e1189602880bf00f9188e28b85190a22361a30fc0590c3d17de21385f68c3b1c24326415b80b6056a2fbc4611c2915d62148dd48ac3085c0fc44419bc60e7a205c233003206ea1f2c05b01610d1e00885da8337171c2e68dc5033623342a283c3058a297c52584e109a610cc52a88a106be)))) (q (q (ReplayFast.packedGroup 6 0x28417c83410b9a172c283837306c6136c269847306ca19a428d819b115217242e38369056e119c483436986b6283a1b2c0a105f20d042e685cb0a0e0dcc1b1851b0cf6225c1cf4363833638a43368a7314fa28241ad851308ce11021a0c05901363a52052c5cb0b9a0d94284834506820cec19980a509ca134c1b188a286cb228c09b836514ad0d9e04d8dd686cb1394269836391660f7a101c2b7019228620edc2211111029605281d90dd502962e685cb0a0e14241a283410722076a04dc5cd0b960d141a0833b0666026c10180a5033604dc522861714dd029610180210036268c2728345002a030c2698333003e06042e685cb06820a3452e80a506ce0d9428384f314ae00bc32186350cea15b43b140a5840600841a08333003e0a342e685cb06d214241b180a486d300841a0801b002a0d140f186051145080e2e685cb0406141c1b185cd0b96080c28383730a1206f404d819b0cda0be400b89e114f6038e216827f01c5080e04d8203033604dc537420384060d8e1b188a28407007c27084d3086e0d141a081a7002a078c00d84d30666007c0c080a11c520cec1b483c304062adc4f78abb016a144c13f8221035a18ac33f892a84070d0419981a7051a00bc30585710cea27dc4c580e5038620ea052ca570ae2297204dc0a50136079c101409b83ce0cec1a28e290136087c0fe80a109ca13840108013003222b409b8a89072626c41e480b504421b6c444409b8136101c21d81a0880f026c0108137080e17342e585e10c2f142421dc1b10169026e0f38203080e028428d80010b9a172c27084d30032006c00b800f026e18640d0809b0c2e141c1b9843b0eae24941a08333051a199471485c9151a226c29088e28eaf262c00489d48c3317342e58345068217840ed85088c2f005c00d87d8880f101c052c0b5014a228a203c4070342079c2e685c7068a0d0417c80211d2600540f186050a95101e0f385cd0b96101c30b82f913420084749801514be28ac4bc8509044e28e40e1887c8c2f17342e583450682006400d800f026e076c2848a38880f17342e584e1068a0d0419d8333080e006400d8017001e04dc72781db0a1225ec4f789830f4a040c4e7440783ce17342e584e509a60d1419982f90042007c749801514be0604061850912f620dc3ab887d010a002c4b742f989ca134c43340a181420be409b8a9f0c322604456800b14690be62e685c70a8e02846e2822114ce2a9c7148aa10a2a028401085f30baa07bc15b8e9714250286050861707b6228a050c0a10442293c5408137153e0be470f40a19c522a842e685cb0b8e02840cd8a81026e299c54f85150a0e0dcc2a583c3080d028630b85cd0b8e028230bc61704070d1419982028c2f066c4d5801f018e3a6c55184db09a611b45538e2915421724199817f1426225c4f486171cd63806482811f105d2a8e5538e291542144415682c5112e2a8c2e8c59f0ba216724f4ce291542172471349ab89b6134c2368aa7135638a455085c9066606044f48e01058a284c44b815f1c4f39ac43a4e0189b6134c2368aa70b92171c7008a13112e057c43b88750b1e215a700c05f1d051f063e085469beb14543574de3858e39742ec489d8b3e22726e1c467056e389a496c05500f922c62e585c9125a14844584a9188c6104253bc0210371297e1a28341002a37d22f0ce290bc22ada52dc15d044202c250ec057074d2806215869492d717ac275493d8b1a217a461c06303f107fe0f38e2911860adc50e81ff1401237602b80069157018c0fd489980ae0ee41d2488d843e01e2441c513110904de2e685c7026e1512419c3c9080d1b961e48de2826f20cc09b86e50a2600bc1e188830756378a441c4db06a639cc1a74833826e13b427284e109a619b441983ab069e0e4c45183df00a202fc54a807d03fa3802419c5cd0b8e151409b86e50a262372372c137005e1b943b2ce290ec91b960cd8e2914e6146c4928a8c8a3f109c47743758a46220a09bc13705f30f0c4514137805e04da148c56b052104de0cd8a671c522a8428a8407150100be09b888d005e0dcc71485cb0b92138426d84d3158a2a9c4b58a950a260ddc1ba846d08662b2c44c8947106624f423e84a11c6a1b6417c413786e600bc36d8e29158a2a9c289813711ba17342e3851e826f0dcc37283c306d20db400f81368dcb0dcc01786e50db6296c33c8dc711560dbc00a8021131e262452f48ab805e22341b986db0c86296c33e8691156a136c269846d154e107c45586c5144d22ae7148ac509a60ccc064805f058a05341ed81811b8a03e44554a5b9c522b14553851307351b9636d8e29158a2a9c28986e5003e296a372cacb09c2134c21b86e511d700841b748e784220682455c4ed0b9a172c2e48345068223ac47386750a42077410888aa8c8713b4279864294b723741b6494d875605a2497c069000d242617f85b6918738a41a2834106760ccc5628a3f03fe29f22e7c0130b9d2236017888c91172a4454745cf83a2013228fc36d1d26152a279c345068213ca0b7c5f309d6175433f816e89e70db400a88c2805f13cc017851f0a22173c2c6859f0dd237ac55145cf89e6147c2888373069e0eac2e786aa90cf0f7c451451f89e638a42e685c91542147c445894f08c22aba28fce291542145c279802f0b1e163428f8a7310ce) (q (ReplayFast.packedGroup 6 0x49a433c2a308aa046a420c233036d12de25b817c854b0a942c3483f876e0e9a0ffc37103fe0db241dc8d308ca3952172c21d015e0f0429b82e50a7120de1c28e2e8fbf12f42dd47d9846e07ea3e0c51708c2104471f859c8f4b0e0c285476f802a0dc23b2c193031a38b2279c0c909e51af62cf86bc8ec71ad428d8dec8eaf0f0c05446eb853a06e2371c2a1053206e2057c21d034902b60568001015d1b6e12483f3086910f614b8447021a23d405d4439887a134421c41e3853609340d781e28d7712f40c0469b88ca104210dc49108e1086610c821b01290f5602e83d5074906c61b081b1069e124c1a84675803221e2336c3d907491996214840e8c87101406146418776087403e463783720c2414c802e8c6b0c4c25e817e8c17082c30541f383a600040d081f31395182e10781d303e206d418081a305320252302c2110c090fe61fc854103ee082c1098e7a8973018c2f081a5034207e416c860a85bf0b7c0fc437589720dd2315c4b9060e16ea0d8c1b109660d44225809a89570d4c1d3834f08a212b424683f7013507fe25581fe8bdf12dc55945d78422239c2eb85ef0349186623084108c2f0004302c1f903ee06840d285e105b218122f7c2d90bdd182e46181f70c0b0c0c2f7c24d012917860d282a10341175e10888e7054206922e6c6150d01172e010836c8b93074417045c7803208ec0dd42e183420b840d1459180c60e922b8c2a701f5134e2bd84d309f915b6230857082b7016c11980190ada056a12bc22b04b6095c0db800103ed07fe22681fe8ae30e7c2b7ce49082515b60db81f706020a6c16d455b861603e425b818089f708d428484fb060a1b840c081f7003a06ec0db828505b513ee11a8509096a07ec18584fa8a1312ec25e854c89f7017c0bf42db84a60b6c04a44e180321382274c1930322004c27444f3831a063c162814289d3074402344e583260634270c233014d136e2148e1485cb0b9429683ef06a5134e71886ba896b08d40fd8001037510ee2a3854d119206da0a0c305096205040be44079b8e37441ae856f0355090e290824285530aa4520415389161bec7228e650b52054c15b820687fb03bc08b42438486154a1d0c4b506e90dee05780ab096e03e4185805902f90dd618685ba86d3116408b4367871a14321acc2351c550d261e0834e868b15642a4433b80fe01ec12a80c2805f00bc525426f805e24820a2c02f028907fe01783fc836300bc1ac419b805e156a051c02f1cdd026e01784e8812b0d24017c02f114602540518e410cda026c1b385d7078629ac34d8e14814706c404a833b068a38a401785cd0b8e151c72b80a3115a087c45183d90b96141c284819b06ce07fc03086e2836317342e385470442026c1b385911b95028e0178e4101360d9c2c888a30786028c5478ab110d62b1a051c02f1c820da404d83670b22175c15685cd0b8e151c11088a30b9617242cf80a31c6a1abc6e8863906ea06c444589591cce07ac29183a103fa22c20d8c02f1c82026c1b3859106d238d46e883750bca167c26984e10866228c1ec85cb0b9206c413789b7135a109c4a341b189a613840178e41086602542e685c70a8e395c11088a30786024c1ad835f02ba17bc3b781b1035e031c0804375805e228c1e18e41151222d41af436981360d9c2c8802f11460f0c7208e29151a1d946ea4367805e228c1e18e4101360d9c28883690cda38d46e8835b06e61b9a1b4c367013614442e685c70f810d9e2e685c70a8e088404a809b1c5219dc539434188b619ba0f7ce0110e9066e27283451c4105be090881c814322e445d858d116d026e04d8a951c522b1404a8a7d0a2a13ac71880a1069e0dcc45183c306b502861dc802e813739040174095805e39040cd402f81420254017816f0a26026c4fd834107561b4c51388df1569076e1e181da8353105c701409b813607bc04a800701ba02840b78513005e1384269843706e20f0c0648a27156a06a456543639046219408f88f2868300bc1a089d883df07bc017805300a2015451389bd14fa057c1b143658fbe2104091883e86c702840b78513012a17342e38547114608841e180930bca18dc33c81eb073607f41d5894d0c8107be26d833b03de3a121a0c02f012a00240b4898e8667021c042888883df032402981ee85f302fc0244203885623ba0f7c09b000d07b60a9864f1122186a0d4c42b111d05be7148ac5005f00bc1bd809482670884052c1c3035100be01780a10a2e0294535846103dd029605085170266029405041338136015400380c9112d02962e685c71c321512017c0a5014205bc23081e708b6175c01785170d5e38d431c867b0d5207b41018133037a13ec17c85231d010be67148aae8407026c19d83331bc505be26d84d308da028428b8deb0142145c714816f155e07be050809501361abc275867b1c0a0e7c1e18e0906e105be28b81ef02de0ab41ba41ef8d5e04de71e863903da14942ce40a5814a0f0c04d809506da0e1445240a58142145c0f7867b0142145c35740958142066c09b809514de146c6f385cd014a08842e3813703360254537854b0786028428d8abd03df0e7c2308aaa814b04dc04a80a1033629bc28d8dcd014204dc0cd809514de146c55e82f903de080c1b340958b9a171c04a80a4816b0adc0f740a5816a08840528e1f152a) (ReplayFast.packedGroup 6 0x14f42a085b10216210c0b782fd047e0b5c4e34581819a1e7425288a3088e1d6c0c6818f05ee1f9423f81930e8e02dc0c188ad0216128435284cd0e22177c2c085b7063222cc290884f005222d441c4581819a1e7425288a3088e060c0c6818f05ee1f9423f875b115a042c25084cd03261d1c45280250a43177c05e44a7831a0d841e9884f09de2a7221ec4e7068613fc73d42f78326063c06681210e6a129c40c83f30492063421e810b0b7e0bdc251879d016e138c19f8183067213742db870f0e22203421a84ed0b6205bc23e86a5088e161c45144a7831a063c21e810b0b7e0bdc0c980cd02421cd4251879d016e139c1a181911cf613b42d185b702de1c34388871308fa2b0c73484a71146226c27f88b10ff1129e0c9818f0e6a060c14b84470b021a942d283e70c7e204c11f8541100510f60c9818f019a048439a80b7031a10f440c853f0a7a200c0568085137510f6066843d0a42064c0c781210e6a200c04283f304921714251879d0306111c25384cd0bbe009405d443d819a064c0c781210e6a128c3ce85431026021c253843d0a431294451443d888e10f2253c18f0672137423e85b1103910f60c9818f0e6a0fcc12485c509c6060c27386a50cc2133436786890bbe10d41e680bb09da13bc1aa80230726203a17bc193031e033409087350f3a063418c82ff02c6058417d82f70216200c404853f0572206445183f3004a10f2066c18d031e033442b85211202129c44bc2ff05f6042c29f88b6894f063c0668817031a215c29089010b46380416b848b03221f242528903088e0a5c3ad81930eba02dc0c184a7021612a42db87110e261a9431f83e7047e21ce47b8541116d129e0c9875d031a215c0c1853f0a7a22dc47b823f094e0f9c331482f89522422290c191019a1f2425289030eb6063c40b81930eba063442b818306721374290816784920a5c16b882f02ce059419485f50c9d20be16b848b07e6092422382970cc613340b185df0c9d1d6e05b896c8ca7063442b82f70572233a290c5b11c0114162fa88b2819b06341488505023e03342238873094b138c19f8584843f063417682b9109503360c68505023e064c3a882cb052202dc19f8183031e0ce410f883d0052091414984a50216148443885c507e6194c176884b057221cc2788915017a03342f888470c6205ac07046538526091401483290c9b17d405e4521832606343a881830a7a14fc43480ad108a0f9c2aa82ef12c2225a252c2910526064c0c6811f0ea2091401482cb030616fc179863f06521c4c2fa80bd098216da10fc18d0a0a047c148821f051e0a5c42588730573138c4cc421f831a063c10f82f3115a042a10fc505023e20bc0c9818d0ea202dc0c1818f0672137410f823f0492211443888b50a8214fc430886902160fc425285b10b6e162c3ad421f8a0a047c4178193031a1d44165829109c6060c19485f51166218410f82a910e5087e282811f031a0a440c98751030620bc16583290bea22cc43088b510e21934329863f0e0a0ce426e85b10a0a0b2c08f80b7031a063c19c83430b1621d41d185a70abe14844238365033a087c0f382b8916b139c1a185031cf522ce01583f1017920be0c685c50b8621c444d88728a0b063c19c84dd0a0a16c4417482d912202f2376c0230725168e26e83390b6114160c6818f0fde0bc414882cd0a0a20b414b84470b82063c0c9873d031a1fbc05b84d50306139c1a18331158616ec08584a90b4613b473d882b0492271a2d1c18d031e1fbc25485c103261cf40c188b3105609241f9863f0cc61bb42d18580916706340c787ef095217040c9873d030616dc38687110e2639a431f8581047e168c40286a50a820f9c41345058522138c19f8587016e063c0c9873d031a1fbc459898d005600a441085050ff522ce0c98191116622d42828046916b064c0c880489167003c00889bb02be27e2458c04f00522632456c4d5066216ea05bc4d5066216ec05b48a9831a063c09281230b261fd2452c193031a1d1c1248858914706340c7885b0242206a0b7c18d031e05ba446c193031a1d1c1f983e710b214f4429479d831a063c0c8877d02421e6236dc82d023e21ca2c5c11f091621d2148c18d031e06443ce811f0f1102de26e83390b62064c0c68183031e139c1a18191021616fc446888b10ae1d7448288170f9212a424582910492091411f8901110e028473d85010a06150448188f111ee111c01583f1010e1a7c44880b68523063c40b84dd067216c4482848b05ae063442b84a905fe06443e481930eba16fc0c184e70686228c194863f0e261bb42dc86db120239ec2768291120613fc47883f1088a198a148c18f102e137419c85b1120a122c2c5818d10ae12a40c887c903261d742df81830ad6111c47d86a50b020fc41f3859f11e20a4447b836115151b6e0c1863f0da206443e481930eba138c19f83f30db6198c27684470b0e240a451c18d10ae12a40c887c903261d742df84e3067e060c1498297110e240c44d890107e6161c2768505086a23c436784450d49226e27383430a0239ea44bc0bb1122197a0b9c0df051e1bc40b9488d831a063c2cb858f03dd222e0c6818f0b1a05be0b7885c87ab0ee444c83a707aa066c1a74889884e24ea43ec3430672063c0c9888c90f3061c0c581850e6601043f3486b8c1e))) (q (ReplayFast.packedGroup 6 0x5c60c887c9052e06ac14988870646138c19f833909ba162448085af02e207b2066c33909ba0334104c5af1209033618e81ab0aba23e42af88c503221f2406681930eba0b5c457824102a200b428e833f067209e40ca834b041223c42828648863b064c3ae82d7115e09040b889010b8205440c887c909c60cfc0c185870ca6162427f888711e20a4c2828328819b064c06682d783261d74271833f06720a940f682cf048a092444389010b1206ac2af8ea711890b3e15281ed03261d740c68857005a05c4480853111e60fb41678891017202140438872859f00b415281ed03221f2419f83390c360554462821d04f105c62e0815103261d740c887c9031a215c050802d0a3a138c19f818302ce06ac2c3865309da1be4368863f051e0ae40b842a5867213742d74151814200b418e831f05a60b3c0a882d7115e2314482852f12020ccc0c9875d07e606443e4802d0a3a138c05e89150bea111c36781ab0aae13b4152433383261d740c880250f9104d612483f302690b560c781930e7a205c050802d048209243ff852f03dd0abe1f986a70df107be0c6818f1056047c43841ab814206ac48141ed814206340c781ee83b7084c0fa41ab831a063c36d4171814206340c788cf1092048440441478af607146f240a1805a06340c7814701421584503416b80b61f62083c193031a21a43b38085117902860c6818f028e041c0508a25005a138c26a833f0672137419885af143e288c2dd8585016e285c2bd8e6312a902de2ac854681430ce426e85af09aa0cc405085bb016d0286083818d031e051c51284d5066216ec050818d031e051c50f896309c60cfc0d58585047e06340c1819103b60acc15785930fb621ec4af84a3010a05ac0b841db847e06340c1819110be1f3448989110946021417d81710b4205ae14b86f0814306340c78147143e138c19f85b30b2e12842c680a110ba0bf404281710c421c442dc858502d506ae05085931181041e19c84dd115a16bc083818d031e051c51280b70356165c2c784e3067e076c2c2895283b70ce426e88ad0b5e041c0c6818f028e289405b81ab0b2e06442c787d5055e0acc4b1802d0a3a060c14b81db129e09241f9862901c9076e0c6818f028e287c0168559142e15ec51141ab855e0acc0c6818f028e287c01684e3067e060c0c88a230b0a06ac2c987d712aa15ec14b8a170ab2254412488da835706340c781471446258c01681830322255c3ed883510f6257c23f84a30af6111c50b851d0ab203844ae4107831a063c0a38107144905b61ec83a882d706340c7814712c600b428e81830322241440e87cb121e11fc2bd8447142e03842ac890a820f088433b40e58492154a070c24907e61ae2067c057107d03360c78080816f06340c78147144a064c19c84dd016e16bc07040b7831a063c0a38a2503260ce40c8873d0e521d743b6858f0ed60fbc0678768805b0ce401680b7031a063c0a3819309ba16c451280cd115a038607085930b1a1d82070c75f0b2e1dc2066c0b7031a063c0a38a2509ba0ce42d8802d1436064c070876a805b02dc0c6818f028e15bc0b5802d0756286c50385150326063c04081fd00f601444cd808503d618e46fa402d831a063c0a380b7143615bc503851502d6064c01681fd00f2014402b899b1422021c442402d816e06340c781470ade281c0b58a1b032616045088333133601440168975001e1d940ed80a6805b281c199899b0a2a064c0c681070d6a19e43408dd11b8e17540f58221019a029c16a801b0032276c5068a0306b60d7c01680e50355041e503851502da0ccc4b184a30a5614a423e810682db1b04361867f0baa0e6c06681ea820f060c0c7819107e6193c2f68891104a1a7c0b68171020e0c5417881ed0ef916060c7819307d515be0c78193031a051c05b8e3913fe00344e0443d8ade0e7221ac4611bd50d8628886bc85ef0bdc2c9858f10ed0bde49e885682d706340c78147016e289450d80e1031a063c0a380b7144a137419c85b109aa0cc443a885d0b2e16ec43d40cd8442064c0c683c3019903862cf8a1e819f033c4e040cd815a02244cd40b789c60cfc0c9818d0306063c19c84dd032202dc06682f7024a048c3b9873301c21fc42e2824907e605ac456810b05e616c42db87f50e1e396c23e880d0cc210d422384ed0b0e1fca0b5c18f019a0bdc0918125031a0ce426e816b059a16c43fa416b85ee03340928123031a063c250810b093e1fac2a187e105de06443b9849d0fda12943f9829703261ccc07087f107e609242e284e30306139c721832909da13bc2fa87e706c20e4c01180bc81c3033417b8123024a06340c780e10942127c085853d0fd5038606682f7024a048c2d28581031a063c27383431cf6168c3fa82cd08fa170427681930e6606443b980b703061a9434e87030c6619c42d380e10fce00ac1be40e1831a063c27383431cf6168c3fa84ed03261ccc0c88773067e0ce421e88b50fe61f742af8029048a03840b587e28b4b06340c8818f0ee6111422387e7087a1fca2c0c2f7031a03340928123031e168c3fa82cd0b82064c39981910ee602dc0c184c107ce0fc43f587e70a7a150421e810b0fc21fcc179823f052e271a17bc0cd016e064c0c68183031e0ce426e879d05ee1f943a3875b094a228c14b858109820fcc1f3885910a6) (q (ReplayFast.packedGroup 6 0x2154065853d10b206340c9874709c6139c25380e50d9e1b4428285210dda213a065c18d0982147427680cb0aae156442c40cb831a117c0c787e508fe147419c84dd0d8e1bec042c3a30b5e05ba015c081014200b428e84e3067e064c0c68191010a048409187470f32216c06582a90b0e162442784ed10b2229401540cb810202840428121031a048c41c80a1010202140918191031a04843cc81930e8e00a4122885b005a1474271833f0b0e032c05e818d03261d1c19f84e30b0e032c27681910f3200a412285f10bea19c4367855710b213fc087884e81970fcc1f8885909fe213a042c081014200b428e84e3067e064c0c780cb0b0e021406f879d0e6a042408f83f307e2206427f880e823f064c0c787350ff200a4122811f017504260c9818f0e6a1fe40148245052606343f2833f09c6161c276851d03060ce40af81630ab220642e286f9026a1b3c3688609109a04240e5819504da09e4403411f8326063c39a87f90052091419f84e30b0e13b42f885f50ce21b3c2ab881909fe203c087c44506f9037e19f84e30102161c27680a1005a06340c781250fba037c2ac87f081bf06340c8818f01420204092877303261ccc0148245005a14741f980df0df10216050808101960cfc271858709da00b428e80850552047c0c9818f0f3a1cd440c810f101d047e19f84e30102161c27680a1005a14740c9818d031e064409287330ee61fc43f3810f849200ae1f986f90056037e32686ce819706340c788a3024a1fca042c4e3067e063c04285891035021604080a109c60cfc0c6818f024a16243f940818142138c19f8193031e020440b873d010a091412487fb03de032c2c481aa819700b404080850142063c40b81930e7a09240f780cb048a1fec11f8805064606343f781910f120cfc1988447021e043406e80df0292202a087c081010a0b540f6818f03261cf412087ff005a028440b824903de14c44118487063e147430186fb023e16a2066c15f02ca224c08640cb831e064c39e82450ff609043ff81910f120cfc1a1802300562084281821d03c902161528084810f009408640858196063c04081930e7a02140668087017503360c8818f0f12064c012873c810f063c040881703da0b342e0818d0fde0bc40c8878909c60cfc0c185f5019a0ca2042c081031e06343f781930e7a021c4138085100a0284087810b023e032c40b802d0a3a15044178dd303dd043e0c7818d01021fbc0c9873d02a2209c08780850a862012087c081031e07b4087848310520634050848706c612fc40b82cd0b82032c3f782f103221e240c9873d030605cc40582b903560a5c32f8891017600ac1a5882082a3063c04081ed021e063425f8817059a170406587ef05e206443c481930e7a060c043817310160ae40d5829702a1043e0f6810f023f1354198818d031e02840f68081102e163c2dd810a821f063c0408817059a17040c687ef05e206443c4802d0a3a138c19f81830b521c1431f80cd852e16140d540cb831e020440b818d0fde0bc40c8878903261cf4050802d0a3a138c0c184c9098a0fb41f983e706c607bc41385310a5a07b440080cb0b521c1431f8293051e0a5c3fd880b0356140456040cb814206340c7858f017314f40854081814200b428e818d019a0a4408f81550102054c18b82b5043e06ac22380b903da162c1d186ff05ea059c065810e82cf0284066811f031a064c3a8829102aa02040a9802d0a3a0ad405c858b03da0e8c381850510c21c0440682ef108a0bb44258023005220f40f184ed0a061be40f740b981420334148811f02aa02040a9821f0356111c0c6818f05e6042c177884505da212c15881930ea20b2c016851d030614fc0f783f302ce0d942998865091205c436785f50d0e1a9405c83b10796150c4344171832606343a883f301c9059e1f982070c9239942fa86c7017a155c011802909da078c41e40818326063405080cd023e00b40c785c50b8207bc43a852d0a5e02020aac193031a0284066811f0ea208fc124884503de14fc0c9818d0142033408f8751049207bc016818f04820d94297858b03da0a4428e833f06720bdc1d18703043a0b440aa8279108d054e05080cd0522054c22384a50355054e0c680a1019a047c1488153051e0a5c42582b90355054e0c9818d0142033408f875105960a440c1818f0cbe18fc73a83290d0a2034382850510c2054c0b381710cc612242428363069621b20b8c0a1019a047c0c681930ea20b2c016851d097e154c0f7817103da16a417b853d0a7e15544344171831a0284066811f005a147429683b310c9059e0c180cd059639d40a9865f1122064c0c680a1023e02e43a841538326063405080cd023e1d44165802d0a3a063c1f683f306c607bc296853103da054c1b241518cbe224405c40cd83221f2416b81ab0b86064c3ae818d10ae02840c1833909ba03344808167041103360c688570142063c44b82d70356170c0b880cd02a2064c016851d0306063c18e863f059e1c14040852d03da122c2d5431d83221f2416b81ab088e170c066815103261d740c68857014200b428e8183031e090411f88af116e0a94298853f03da23cc085848b0b560fb4254869685af05c4066815103261d740c887c9005a1474271833f0306194c4b4858709da04d4480858909fe221c0278029130d) (ReplayFast.packedGroup 6 0x2c8a168c00b05a10b5e0068bea85ab00340058ae885a700245f042cd817e000c16642d1801a2baa167c009164d0b3617c80bb8176012a165c113008d07b621481ec8593105c47742b988520d72158c2350375044e089811708ae012a157c07900fa126474242ab8b3e1f02154c079080201fa0d7c1af17aa14645e042a5831e245a14bc22f03690a4e2cf859c85231a4c03f428f86020252142c013136909b616e8e84849b007414285710371092618181ba848b004c0dc4241853a045a10fc22103690826231839c83ff0f4c1d481ff074907be2468493074d00a602b802883db116c70a41e386be07861e188810751077e725840e83ab00541c3836e835f145c28d8bc68357118428b8e0282e70f0c1a04171829e07f403f416f8a3622fa09bc515026d0516029814482cf015c1ea41658606175a0b1c4ab074902861fa80a082c30064420415b83c20cf40ef41558426185a0a9c0570c81054614e83fc8293056c2e3413580b61392092c18d09f5048e02d84e0824308d42a6411f80be37ea087c3130fbd043618986ba8217017c279410985560da2072c01d03a9038624d844281bf101c27e40cd93a2032e21388e081770a9c08b40b980c60e9a050c3f7069d022623b84cf08e9021e00e8085845e06ea040c42d06b900b610e81a08057093418481af047900a61da834f07ee0e92012c18d031e00b428e80a1010200940918125010a042c0158029097e130424f87eb054a1fd416685a90e0220340c78193031a1ccc29e80e50fe100ae19c84dd0b5e22a2014c18d031e0284042810b005602040128123032204943b9844703261ccc2e1802d0a3a060c043831505de1f8404480290fea16a438186a507e614fc3f84029805a00ac2e180a1010200940918125031a06440c78773088e021c18a80890052192c158831903261ccc28e8183040e02e41b24089831a063c19c84dd08fa16bc3fa4087831a063c050802b010200940918191024a1dcc22381930e66170c016851d010e1b4404483650592090401484c508fa11ec3fa87e90a5a154c3f840298e0a14740c68183031e13342d480290fe902260c78193031a1ccc0c18089099a0fb41f987e90a621fc2044c18d031e02ea043c02b014202040128123031a06440c781250ee60a5c0c987330b8600b40c1808906ca021c05dc47d08f61fd429987e8810f02840c7818d0102009409281830056170c09181930e6606443b9829701120d94223802d0a3a021c3fa80b98a5e03843f840898592090431f4087805602840408025024606340c8818f024a1dcc14b844703261ccc2e1802d0a3a060c16685a90c7e1c0c12482410d4a1fc41b283ed0a621fa2042c02b014202040128123031a06440c781250ee60a5c22381930e66170c016851d0306165c25082f3010a1fd423e82cd0b521c0c38286a50c7e0fb41f982410fd21fc42988364810b009417980810942165c01580a1024606340c8818f024a1dcc14b81930e66170c0168183010a11ec3f4852d0a661fc41b282490592271a042c02d014202040128123024a00a417984a10b2e00ac0c68191031e1dcc14b84470b86060c33084cd1cb63a942da856b0fda06340c8818f0ee6064c39984e309aa10dc06e80868053063c0c9818d0e660fb41f987e90a5a1fc2012c08101420214090879d004a00b4050808101120214090818f08f6204423c881503261cd4014881907e60924015879d052e111c28e80b902be04344168606804b063c0c980250e6902e60c9818f0e6a0fcc12480bb0bea1b3c37c84ef0696203a044c193031e0204050808502421cd4014881907e60924251802b0f3a0a5c22385c3030613342ef8025019a02ea014c193031e0204050808502421cd4251802b0f3a0a5c22385c3005a14740c68183021200a43fc80890d3e1a94342870301961ff412083b3102214b405c816f10021634331810b05f614fc40140cb8212063c28e833f067214bc0b786591d4e201a05cc1090a3a063c298852d100216a40b74089810202840428121031e064c39a802b0f3a0a5c2e1802d031a0fb41f38811102614c43fe853d0482042c17f80cb011100a601680a1010204840848193031e1cd4251802b0f3a0a5c22385c3031a060c06f83ed07ce2044409852d02de00a42c680b8805304840c781930e6a060c3ce84a30212037c1f688110a5a05bc29888010052091428e80890b52058437f82f5021904260c7847d08f605bc296881081bf00a412280cd099a177c05d40898326063c39a851d030613141f688110a6214b4400816f0c7e1c142d44085831a064c3a380a1005a063c04488a5048208fc1b288430a6221441f6853f01090226040818d031e1f9423f81930e8e00ac050879d052e170c016851d0306022408580cb010a0fb41f983e710a2216442985310a5a15041b2816f10860b4c2d482fd14c502160508081031a063c08580cb09421f9423f802b0f3a111c2e1802d0a3a060c19c84dd0d4a1c0c04240cb867213742d7888a811302040c6818f0fca11fc0c98747005602843ce84470b8600b428e8183019602242768559055e2162044c18d03261d1c271818309ce037c42c853d111a14fc4298661099a210c34485df0a4202241e688b300460d541c9884e81bf14740c180e08197063405080810f3a00ac016851d0982117424f849d10a6))))) (q (q (q (ReplayFast.packedGroup 6 0x6b60a4811d0262038425280db06420c6c2618189030e04ec07a813d0efa1e24280810d0f1e165c15d86550e1616da0a4c1870312062c25281310e2a06b4070413181c2052409881ad817e08b20a4c13101c2036c09785208263038406d8149026204b4037413181b603841858131035a052400380f502fa12ec11b80aa8293036c070830b026206b41398148835b0044007814982f604bc0fc413181c20c2c25280db0312060c0c582e7041a03e404a8011001e0a7c0bd872d0262052439440f9808e0a6c07c414986160c8418d84c30312062c2ad817b021a1c9c08e812f0e621c842cb856b057605242da409981b602642b041498cae1c4a04cc0db042e036c28e80e1061612941938325064206240c38183004607dc0d68207013213c43bb822d0276052414780950ef60a7c14d878b0eea065c10286450c62072c27a877f006e001a116c30b045913c604c830b025e08b60bd801104e5081e28e84a501b6131c1938325064206240c381830316008c38a871b05ba028c147829f05361c7c3968719032e081432286470c621c040e5865909e21cbc395852d125906b60c481870316093c1168715025e05fc267826c81c314a4070851d031212940c381850ee60b740c5871701b60c9c1928321030609ec01180bf018201c471580a3051e1e4c110829b0f2e02bc10387910c8a065c318899d035a071a070c189094a061c0c2877301c2062425281850a521e840c48187030a1dcc16e818b0e2e060c060807300e2028c147879b0f260a6c3cb819f0a4a1e440cb8a3a8a5714fc3cf45298312061425280db030e1dcc0c587170a4301c40fc44a5894a036a282c463024d140609d816a894b0a742528455022e00440768294894b0154207c29d06a20104022803b02260a0e076800684ab03b408941d5950e27b42148aa881f30b9c04a82530a01036e53a8a6901b6105c4e440db94ea29a453c80f904aa09ac4e48189030e036c2fd85f90dae1a2c47f840f111229b420f81d514c103e625289df030e062c0c280f901de044439982830e9903e625289df14f229a40c4818b030a1c5c07c87270daa109c5304255894a277c53c8255051228b2281c86b0d1d0a2600689c88507125c20e425585120a0c0c18255012a39fc281803f0345140e0c48187030a1dcc07c810f0f0e1e3c0d1856b03b2160c3c5425584aa09640cf450184aa011a252ca6904f627242528e330cd617f42fc8189030e0034516850104d6036c20a835106e60e1415c8a608a031f3c0d18a43037a180425244ff801a068c51644fd8312061c3c4878d0b1a1e3a27dc1c306f2038a147c299051d03de02d80f7000d13e65cf8bcf08ce2f7212bc2570a8d13ce2798caf1956118465444f39cb2119c2328d2489df23342148d2089d3018c1608a4689cb007407d4445888a35bc65b84671ab91116222846508c232d2222c445197d1386063824c899b03244e9433b839a0cea18fc0a7063e02aa264c4971d090fee00e828b03650cee10581a084a30c241288094812f01ec1fd8097067510be00f842f023603ea1f7c5590a6e14d417483ee88eb003460d43b580260ed2069c51901a5085628a8474816b146405a414980be085209ac149003204d2262c021076907fe02b81fe898308d40db43f987f2151a25fc51516e909160eb8244874701541d14443818e110a25bc0c718e90a4600282908957032466944a98af21432253c1a3034a073c10c44a5830a062407344a386e60ae2250c427081d05ce0b9841285271444149449d893a368c28d8d80893b146428b8d76891b000c13282b0891711946d14489884e234a10ac215057e07e2243c15f10750a4606783bb043a0a4405740c384b2030a242ce0f081d120e10b83bb0a6d11fe69285171a6d11f623d8d830a2e365223dc5190a3636ea095c15f025511de23a86231b2d11d628c851b1b791176231893f0411111e002821d005a010c03e444588c63592221c0c918bd11060648cb6886f031c5f241df925210ac0ef4411818e2f8a203c0c9018e31aa200c0c919790ff60648bf487ef032460143f3818e31c21dac4e907690fb606383ec87e3031c5f843ed819231b21f3c0c717d10f961ed8bd287ab032460243d381922fda1e6c46707390ed62e48dc903a228f40dc81a304960c2437180948763272c0e981a30c6e0682017c6e3005d0ea60af85d28747181410882a485e7032466140f781ee0bca1bec0c701922f7a07bc00307b608dc31680f707c90bce1be82f28737146c60443938d6a1734095438781922fe21bec00302d608dc1ed813b07c90da636f8862860b0c2411e42f3800600141ed816b0c5a08dc0588305096d08fe001800507b20bca05ec4170821024e0af83c906be0da4334866b08ba179c719808f012603a411f80bd020a177c26643698792110435f43658192335a1b1c3ab0c490d6e477841718190d062e285c309f10cce1e4888e865314446274323818e31da075c15f01d50c7e25d817c863b0ae47088664863314442e84317882e199218ac96b011d0c0e0648bfc85f3114422a82f885ff09ec2e341ad811a189c0d640eb885a03aa17ec5150a3234ea17dc51109d50bbe71a8e031ba2105417742f783760a6c0db42f385e60ea217ac1d10ce90bce0b58237028202c2178c1b703760a6c0f242ef8cb60d32176cc0b0012) (q (ReplayFast.packedGroup 6 0x45c1e0887d00020304046833f03260d0c0c8804701de0772053c08d01b602340c7819307d6045c1e0805110fa08dc05380c1811a030208ec0db011b063c0c983eb1c72023208cc4150639029e0c9818d001e029a08bc193031e01ec02a808c82270174336410d88c2136a084c5170ad9041e11a81f681f3144c22e40f580c220fa077c19303220e4402440e78b020232070c0570bb9036e4c9800d133d03060608971001a25da060c00b0012270a051c3b7069d027e1568292813b074c0da409987561d8a045c193031a022c083408d89c613540c6833909ce1374198846d004a099c0a282c680ef003c55f4071860e0b1a036c493083901ae54284e480cf073c13a81a280cb105c1b4404183460b6c0d2403f80ba02c201dc021045e06dc12d8548807311541204037806a332c2458d9e806b00cc6d48467199900ce231846119a900ae0c58187006600ac01a800f006e0c2c0778039017e00ec02280070e6e027404f805900ba0dec39c876f02fa1cec1ab84b114fe282c39e8463150500ee01b802b053a03bc01a80bf001e044a01cc30b0076133201bc0350066061c0c58185017e1cca01ac02b006a00dc18580ef0976060201bc02b0066061c0c581850e6621e401f87dd006e13b427a87f308b22b0201bc18700660614015818b0e6600fc060804110f200d41e1809903ce008c01b81a7060a1f8411389af0a16156409885150cba1b9c1d58885135100de0c381850fba0c9c19281c90c5e18c472d861d0d92061c0c287dd07860c9c18d84c303161ab43f885410a7a1f843fb82290b6e146418a4035806e061c0c28033005600d408c87ec806f107c3b7802b006602640f381870316061401b873310f21fac01f80c106ae269c01c87e1060a0264015818b006606140c38733007e00e413d808d0bd238cc1458189030a039c4f140398442089c5648a48806f00ac01ac30b01de00ec0c0402b806606240c3818b030a1dcc38a830b006a156c3c38039030205ec25884bb0f121e0c029802b0eee01d43c08247072e279c01b8a7f002a3a5201bc429152d00ae0c48033030e06143b98035061600e40bd80990ab61e1c08681810976014c0c5871501821e0c2588789023a1e3c0f384c70636130c0fe807f006e1de411e8013119604ec3be85970b6e1c2c34c846908121e14015834b009900de0c4818703161c540c2877303d21df409d80071196005401b877f06ae269c1138a48807300cc0c38189030a1dcc0c58715002203d4003803900ce1dda01cc1870312062c01987150072010c00881850ee603d404c8035000e0c2c0f380c1068e01a402b817f0f0212c425d87890f060e5c4d4806502961de2032c221044e0fec5264039802206240c38033030a1dcc07a8099006a156c3c3800703161c540f3877f009a00ac3bc81e90efa1b8425884bb0f121e0c1b5806900ae0d5c3c0839714fd00d60c38189031600cc05f8714806700cc01a803901de0c2c0328ddb030101960198035007703bc2688240807303bc185812d02a213440be4035806a00e40288265000d00e6019803900ca00d401d812d000d00ee185827302f500e601a8033061602640f381890306062c07c80470e360a6c015871d03d21c8409780a30c6a05fc12d84bb0a9500d6019830b0026004401a833d051900d601980110616003c0bd818109a209040ab812f023a12ec258855b021a004c04c81e7098e0c6c261818903160c1473e8299053600d439487250e421cc438e859703d216dc38d870b00ee1a64391839708d500d600a818900e201cc01b819f048e00ec01a87b70f721eec3de80390f6900ee0c487b30f5e1ec43d687ab00730e5c1ab8a7e806b06240f487c30f4e1efc3e387c5032e00e2019c09903ce06240c1818b030a01ac019871702ae01c405f80c10f2601b400983050f2a07a43cc828f006a06140c487970f261e440cf80da80730d5c51740338232062c0c2806d002a004401d8039006604243a4873f0e9e1d5427a850d03a901b674b806b80da01ac00781890316061405f8717000e0a7407689f5081d01b6028806b81c201ac0398065008200cc14e834d08aa0a0c08b406b831606140a4874b00da1264035874101c20a7404c81e7055e09b419583370e8e07a43a1802b047a004c12a88ca8293062c0c2806b0e8203840a4874704be1d1408c826d0e9e125c248874d0ea206b4204873f033e065c51b41ad875601141a6414980d60eac03e8001031606143a080e10132079c0f487430056012c22b81850316079c3a081e90e860c2414e8119022e052419b814b851608f20a4c18503161d3c1d58741030609447428753092e124424d85230e9a1d4429d8409155901ae070829d05ce01ac74284d7022e0044141413194b2089c4d940e18312062c0c2871700e2062c0c281890e2e02640f384cb064e0c9418d84c30306008c3c980e10f3207a43ca802b0612093c11e8791034e0a0404a82eb05c61e843cb8197038e18c448689fd0e1a1b2415b85b7048614ac3d140e1830a06243c9818b0e2e02640f3830104c6097c3cb80650182001c4658035047a1e440cf879501b7065c4ce82271451026606d805501b606b403781ad02921294098809901c20c2c06d855b0296381c0c0414b8312061c26784b1097a12ec0a587830cde0afc2d884fd13722a941e4876f1525) (ReplayFast.packedGroup 6 0x1d603180a702260f640b58237028207dc03a80ac80f301e403d81fd0131043e0878143029a12440d6409b800a3834373889903de11441eb809a84c70adc18c425d80122c9212dcdfd131109660048b2c84af002458542558772044a129c259063d09460068c24849f0a9c3754249883e24ea05ec9390179091e23180bc848b0eac22e40df86f2070c35480de84870c2c71242418042081641b838507a208141b64207841e081a11ec517086903de00d80f6812f000404b421181ba13ba077c2a101dd06de1158256824b0f6c0db40c3826a0492021c4050086030a0eac003011d067e28d8d64830707940ad829b157106060068b8082ff2cac0048c1681fb05fc07e8d59085235b207ec42b085a354a077c2531ce103b60c0819f030502a61c7835108aa012201ec0d3056e03f2016c0a91bb62e3c0778c7f011a3204016800100aa31f41148373069e08f41a8402d8152001c0768c85069200f4016404f8cba24dc1c8868313ca076403a804f054627d2076c0a91bb62e3c0468c8101de31fc28980ed07560752076c0a901de31fc6ed8b8f011a32041e48495069d02a60778c7f01da0d441b98243190a3834640851306a60eac3728b8f071e23641c5809b0422317c1ee80a88423320c1218c8501de03b47068c810a260d4c1d588de81df09041d18c7c81db10540768c7d042203bc6458c810356320a076cc7f000a09140768c80848b105428d8c830a3e3222121c3490782111a120c38502d20d2437383ab190a320428a8c83086a322a11ecea900d217844fa804882a7015c01682910836054a085c561021638aa117c3bf01360d9c229819a815708dc02d81f700ea02aa0dbc01b06d9065e01081b682ef0a2c0428197012902a602c80bf001e0e3c0548177013506fe1c1850708a6248a047c383011d067e0df81c51845062e5f38bef084e2faa0c4c5bf0e0d061e138808083032bb40c08ae0830b0fa4240819e82cb03cc59041639cee23fa080c5130aa20eb429340f984fe1942079c00d15c903a61e783a4811f0dbc1b68165040900ae5348189011e277c07c81850056298407485ff0d1a38cc33580f185720dcc48d8664811f00ac53080f9011e03144748a0502020ee4532408f811e001c00b80f0811f03e4079800101f200ac53080b31d8e269453283c9011d05560c381850a0903c64d2802b14c203e4078808f831606140478e4706bd049e28b815481f300ac530842714f103c61e48a65011b015c0764031802e375a015c189030a00ac4ef808d070a25f401885e31c6603a42158a78811b03c401589df030a0a245168351098a10545218a790856121449a402b81e20e1401580c5140a0d241a8834f14e204c420a83ab01f22992018c18903160dcc1c1803114da06f40e181c502c6290a015c01f011a049c07f802b01e1058e0128a2c824f007c20f8007045e03ce502810100ae2992078c97d00122722046c0f301e20234218838502c605a2079c22f01e62812080c187030a118c28186c481e7007c0038187031606140288057134a299423181270c1a1794450808e811b023407989c9085e0a8c15384fe811b007c080802b053a02341c0811a845f007c2ec422d8a2e0f240aa42298a3620ca10ec23908760c340dd4219825e02540e681a0841b0f0c2de420b9b0e0eec10e815307b2097429b41d79c6219fc377403983ae00e20a5c2d90295081e1058095060e0c440fd42058966039a025cdd1094500e60098391126e197401c804b00d2232a0ffce2b090615046c340cf82be10a441d40a1819e361c25683bb014602841a984511cf2026a0fcc57b1bc907c602689f506a107a61db81128247172c47583f50245079e559810083bb08dc30f41d58792220a0e5ce770acd0726127864282fb0c4c0be41c78022031476341b18b5a0ba416f41ad895e11b20cfc43f1cc1066e1c6835082fb12f40be419783760c3c19586e3037203ec080844f04f2074408d4117834a068c1348249022d009601081b714ee068c0d083090049064e60a883f01b6028a0c8c0ef041e0cec27480670129063e00083a501b60e9a076c3b901d9063613889d08307301c0e18c1083030704571417f98fe32242138c8282db002c58d4167801a301207ec63d0c2604a2046c0fd02021154046416587ea0e241a74163877a039a0abc44b086505562308dee82a3085431184770a263632017c3c902110096012802e829700941474041804a01020a4c025094d051601283b0827700940ff4131804a059a097c025043104b60128154824700940d8411d804a182a08bc02505b5042e012816481df009425c40ed804a058a073c02504dd036e012819a8137009404d4095804a0252060c93514b624a201cc245050a03b401c40a780ba05b2046c29d0235022e28d839e808f11841ce4025808e063c0c983eb09aa0634273808d014e0094073805502460a9408e81f101822ae41ef808a8183039c02a808d014e0094023826311960302046c08d031e064c1f581170782014c085887c814f063c0c983eb09aa13742374047808e063c0c983eb0216029c0448024814f011c085818f03260fac053808309aa139c0c880c10daa0f7c02a82a509ba07c4239808b811602340c7819307d60cfc19c83430662036c0068a3313fe119c51f40db939a270423389d6808f02340c7819307d6))) (q (ReplayFast.packedGroup 6 0x38d21b0c41f1c750c1e215830686af0004047434d964e0024607434b8a360e1400a834f06a210541d589c4868b13e46f5419f8a32067a10ac13104290c1e2f98e2304fe378418387d086872ccc0048c1e867f0c046854317862e2c3219ecb2f0012306a19cc2211b850cde15b8d2e866b00346274331801a2e32193c46704c50c7e18f894515a10c7e005800916f90c6e59d800918510c4e0048b4a86172ce40048c2685a70b4c57c4309804225ca182c01502d224bc36a43018a36145c68a42f98a26145c69d42f19692002461b42eb8a36145c6a742e38a362d2a0bbc0c702ed045e033811685bf145c16f420b8a2e0f320a9c153041505de00e8176845f0ef411742df86020f3216dc0c718f1095e0018256859702fc165832d066a0c7c18d82ae859b00340058ddb15d50ae66ed8b40851b01446ef427188c60c3202cc0591bb1095e17c82cc848b00341c340c188561b14447868d078617fc6e380c08467003462340e9844e03a2118c27104a508ae289830c830b37ac6f78e351c060f841e38dd1090206141ae84211cc1078e2408e6081d303a471b41c58016003457940f3801603ca0cdc00d1855044e0b48931082a091206dc0db0dcd02ae0068be480eb01d400b83d90156044a0ccc131175105b60988d0882c313ac0a3ce051c62109c0f140eb84fe03aa074c1990afd026e1dc80e9013505061dc828d0dcd03fe1b98a1481771b9c1dc889901b6287205bcb151bb62e7a042c05b1bbd01ee02a88ca80d307940da402f828202dc05d82df00ca01ec034808519a633e46358ce9005e2e8a042c06902da021400980ff0a2e31b466a8cf7174a33c4158842d079215ec13d86dc81ff38d43578dd10cf60ae43778c61028e3332042c30901fe145c58e8ceb19e207141894069803a0a2c06381bb0372021407d824f03ca0116022806880f700640b0840b0466016c145828700f60c7c05f82f082db04d41754141816e0b7c05d80e58042050415840b785be0c8417182df007202ec03282eb0612039405b82db02da03fe71a8dd104ae0f2418286be816f08d407f8345016e18ac25a40e580720074072828b018e06ec118822b01f609a4433819b02350c1646a842718c90bae6578cad194e2e640568caa85c70b7c09a80ba85732e7c46b8b9c84af002c56741b78852382a05dc0bb0572095c0db42a58032375a12bc065054a0b7c12b82e305d6109c2758e051c360c12175c03314023182171c2a5003a0a2c0dd830b084e0b8c27583271c0a0f2444485c716f50b8e67b80ad04762e8212bc06505be329c6528caf09e6109c0568b990b8e0a2c62e8e130dd221fa0a3c033140104263ac84ea8177019416f814719f233a405d8385021220da0b3c0091635051e16f802100ca0a9415c82570642051c1c2883702ce042608485ca85730ae4655414785d613ac702816708c20b8c0d4837317fe051c56f432789d6049c702893b18090c9647e8b1886430084047402f885200ba18dc1fd0442394a186c30d1c050c5e0048bf4861f11840d5830d882a37c41a9430980162c42182ccd5180a31b418b8cf6809b0e4402642df85be328c0068bf485bf06dc18682df00ca0c3c18481670a2e11846fc86910636070411e83ab060a06a40fc8bf906e6109c206431b97fe333c4448cec862733dc66a82bf19e10c2616f8065061a0c4c0b385171bf21a441848315870a0054171431380160b7a188c23d0dfa06aa187c30d05be019400581670a2e1184174830f16310ba61748936861f06a456f430d85720b7a185c00d17f10c260068ade860f06f42544305801a3002180c3ab12810b7e0328caf1956145c12b82df194d095e1028256837f1e946ff81bf1295095e12b8bf2840b005410242eb80162c62174c41503550b9e2138e1a85c70dbc20f8e1a85bf109c70542db8a2e144c67942d980aa177215cc00d17f90a9628b851b199106de656800d180501960db82a50572019467085110a32336c6608213046a227c0ed41b7854a0ae40328ce10a22146466d8cc1025a0ac20a0c235004209040a08197036e060a07fc0b706ea0d1207dc0fb0bde03fa15cccdf0572332c46b8cd68247048c1a742b980ca0a9426282b882230d842cf83ab0ad101360268069822201b2032c2a50572337c65a8cd700d2318c215827f17f6013c66c806519b901a615c8cd719be00442ee8cdd17f6105c1638ccb084e23941b98069069d0b1e008838502d201a6036806901510afe213837909a6246215ec01f011d0aee010814485732c4c0048bfa854b32a40068bfa8547109c418429f8a2637e214ecb1700122ffa040c373010102ee58d800b1959012605d8048853730bc0068d0c8213107c1e181088533026c6eb429180ae064a147c4cf09a21072146c59101b602e2144cda9056e3332026c01100990a1626c84df083a0dfc1a8412b856e02d431d812a81d30174074428386e60d22140c163123a07e213cc2b7114d09d66ca859f1b2509ce0048c5084df00245b6426d8db21aa42bd857309ee16cc2a78544839f089c05241cd839a073c04a417987060492036c35100da0d3a04cc05d0226029c1ec848f0c3e02640bc847084a7109c35f422b845607de15e809483df006c70e41ad8a2a38d20a6c2c502d5050e213881e82830e841ba8370815b0f242fb4099802e02c203dc32f04a5) (q (ReplayFast.packedGroup 6 0x2f41c58098817b0f240668d351a7a350460b84610a2e02f2066c3c9047e0332056cd33015a34fa066c4f31c2e11fc6f740cb8af6159406c856281870edc1c4409785f227aa022c15f0ded00ee066803b175a01145d5807b976a0186230851700c101a628b81b680c32df40d48bb0808b033401d8bad1766025c0668bb5174e14645d88199084e0b245be403b819a00ec0228d190176349423f89ea808b00ec06680451a4201a409c80611a5a07841e48d4108c234f405e8c1680c303340648061119605fa034c0cd007601146908cad00d234b41e48d41021a007414583a103760ce46894069808a0334656803b1a42350404b8d13031e033c1d28c78808b00ec0668045027201a403d80c303c2235a061c039019a0bb203dc0c900f6004c2ec40a39816347c043c461035101ee09c80c900f6050c00e828b010e06e40f282a1049a09a409f800680f70784108807b0462039203dc1e11a46382c68b406980760114066813900c2064c17e80c900c203340b082c4808b00ec0668045007201a405d811b028501a601d80cd01ba084421c8069005e13cc044815f082621bc346868f018639346e8867b02f623ec1298337072d01a602280390255011601d80cd00d205d4009807b008a050a03dc07b0026033405180cb008b031c14581b90376011407d40a3819a0bf41db80a3074a0d4c1b98c7318e2105418e4175819a00ec03480bb0286031c00e828b010e06e40dd81e5054e03ea0a1cc7318f602b463a40cb98e631740a18c7a80d300ec06680dd00d201ec065802f03c205ec0ba8375035e34ba065c0cd02f6235c06582fc82f7329c68481af1a4501a601d80dd08720334108812b005e13cc044815f10de05ec196832f050e01a2095c3b9049e086c44c40e5831a2c941bc8d2680770084190824103923a5c0668d3701ca34340988d2503c2008401784f3007631dc191839c80770adc095833f04420f0c0cb803b0305072606681c9048205fa0e4c1c900423a5a0e4c321048203341cf82d3026200bc0728367035e03d2034c23900d106be15b83b0827308d408f40cd874e003409c80cd170e0e9c09c80cd0392003403d847d071d03360e4800d019a01ec0d784eb1c0a2e145c682e7171503360e4800d070e01ec1a483c106e60d4c20a80cd189a08a461b4387839201ec006815113d6235c6264139874e04e40e4c1c905a10a0e2168b0283930c7c00580bb03920b8c46b81c48393002c05d8355046a0e8408f8439005e02240e4838716c60a0c0ba8b06870f030c21383a911ae057c1c3846310dd0efe4f58d8282370a2c00e80c702350ef6619851118710ea658480ad16010e9e1d383a8876310ac24343a9801a30f400683a90762127461d83bb861e31121d8c13902b10ea60068c3d012e002c11a83a1023e00dc03d8b57169a2d6457f851714010e9e12082d10262002c00682d506222bd2171c3a70a2e0b8a1d3cb650a322cfa1d2c01d049d0e8600e828b05610e7e01080c7073b0a2c08d43979a2a079c685437583c2342c68a83751a190c7628c831d18f50cfe23383a885f30be469785111a510bf617e8d150a223442086cd41021a31e20f0c30103c20cfa1c7c9eb188d01ee246807a871b017c06b438b87820e261f78352870f2d94288835916bd0a0e5bb851116e5093e06d88dc83cf0f24379411b837603ec127811b09a2113c0f3413981b60a0a04bc0570772226406d88cb11ba0e1c50e8097027208d4455438780ae0ee444c80db1196237410dca1d012e12b410d4381803a176a07fc1bd01fd036e00288990772036c1d3437f80162bd21bdc00918a90d8e275800d0cfe38143848c3a854b30f40048b4e8457118c115423b885213ac4778e310475082e233820b075604f2132c2a504ca171a121c3630d6908ee20a84a306a105c600683f0807f00fc152413d800a0adc06981710251029e34d8e9901a500fe00c823b0b8e029c1ec803f027a14241214375836e31c20cdc19b1a110dbe0068c4486d706dc5f0435d80122dba199c37912490c160068c4285b70c1422a806c858b0bb4141c01311b907261e08349042e38ac0e4892c82bb05743ab427980ba37720bac429066501ae14581750b2a1384035425988520b22065c427076e032a0b6cddb165904663738e0d06e6046207ac2591831026604c80f51a2e348c28885191a3a07fc0b640f581ea34bc07a809903c2342c69285111a5234b4213823f00ca234c3468dd10506274211fc2c50ac1078628c8d2e8197028c1a98373082a032c1ae40f5813203d40f081471a29078605082fc81eb144428c80f5028f09540a040f58142344204cc0991a2e302c68d8d231a32348468f86ab0d4615ec0d484170ac6116c232859f194e03d468e40998132037e69288d71a59026604c80df000a13ac075814705b5037e06f88d704aa2eca06fc0830772037c46e418f9a820adc65640eb89d6381421481e10ae902666988cff013203ac6868cab031e09e469b418f84aa2eb2075c063031e17740758bad047e01da075c0991956018c2ee8c771bf238cc0758d34831f2c9c1bc81c31a6607e469a40998192026459380771d8e0ee406fc18f069d026606f8d0d123e08841138bad013231dc27d8d3481bf018408f8d35044217cc06f8e23164e24a406b8c7686d3105470643679642002460440df81be) (ReplayFast.packedGroup 6 0x6a45a34059806e001c007849d185636040438d7c806f001c0078d79006e08145a04037800e027a00fc0a701aa00f2003c007001e007c0638063014a1774163849d187636840d488bf006e01645e440a580c6007c05282e5051a085405d88bf00122e12052c063001e028e0518b4c80c7007c003800f0a3602c42ee82c7051a018c095401f800e007c10280b1040a0b9410a80a502f20e0c491894100da1054147822f153606f4059822701a62fa40ef8c4c81672e4c07c83e4814b08140598ae91892247c45f8221170a014400d81ef024a0f6c05240b389d638140048b61025e02ea058c007003e02c41728215016605bc1388b8d03de3012059c2e5000e007c058821502de09c40048b1d03de2b6a058c2e5042a0c3a00fc007001e127400f8c3b1b42028c5a688bf03522f2401a80368147002461d401f803e0eec031c30f1b6206a445f8033179a00d60648058803f0eec187800916b1001e01a828d018e0b9423d800f0186007c00388bf058e2e1c06f8009014500d6172847b001e00d46cf8db71b76311c6da80df1bf2167c0bc86b71b66032c6dc403585ca11ec00780b10046018c45f80b7006a0e140b489310756095c1a240359b5236946d3803505120c62058c47b001e02c415283831246250403683ab041a2a6a058c2e5117e0a94051800918a22e1c48f8051003607bc09283db0442029620180b102fa152a051c11103de2b62031c0c900b2030c1c282db1261003e031800f05ca05440518c2d1b12105c28f8d8a8147003c03182e502a202cc05a80a5051a0d1c06780a2814b02cc0528461036e06a464a40b393d609c411d80b3170102d6007806305ca054405a828d018a033e230822d03522f1205ac063001e0b940a88009168e096457e4063801e0b946c88d831b2a30bc01581511b2609d41df82fb053e2f0c33f86af1c6a1adc37a828d0d66324404f8b410572013c1798d8f08ce143c37980630196040418c8599075e0f1c15a8188813f0024617400f801e0b940a8809f019e02d46df82c9085222fc64f828d17a9033e45f823b170a0a345f440b5816a0a3406780d3801202ea067c34700ca119445f81a917a102ee45f8ad6816b08ec46b8c9c81532d8412c8b00813f0c3c04f816f04762e341468bf0813f0c3c0b78009013e02941a3828d01750296138823b01b20fb46ed409f95b60a34067404995ba0a34566400f85ca05440078db7153236ec54b8db501be17cc357859f051a175471e8c9b00920d9415b80b501a6036c18c859b04460894100827f04fa117c72f4049988e376c0048b5a801f0b9404f800f18b231545fe832718a5003e04f82e506aa05bc09c80050006031c0048111027e2f742f980bf0baa02a4024800f06e606f4052413f8be613ac6fc86150baa19fc35b820b018e013c6738ce519c6167c0658ce88223044458a413985ca002405bc0b70222376c27c8bd917ba098c5eb411196de2dac1938b68813f0b94064816f0222316462a8b8718a600c40d6829f17d6371c35b809f1bc2315a088c0c902de0b940888bdd1bb60d72088c0c902de044409f8009027104fe6ed8347172904e656c8031160504460b78009019204e40de81a1034607f4135813f1bb62f640888bd6827f2dac5b48111853e1adc0884139819204e46ed865104fe2f6a09cc65104fe2db209bc06915e904ce35782b708ce04dc28740db8be619442ea81bd01b504be124862c825705bc5c140b397ca02cc5fb411b8a32146c627410d826230aa082cc390a2e30b207dcc2f00122d0207ac2c103ed03960988c8c81c72d2c2888b4481bf360c45f8bce81bb04bc0d040db93ba068206cc9eb04762e5a067c23b161103164f58bc6818722fc5e540bd993203e46ce40bb97aa09c45d240a59b5232840718dc0814736341388cc8809b0764026409f837a068c0d0826b03fa0442035c0c500d5026e0e2817e812f0a6412740938136036a048ccff0117099401d40618012024a007c00f0595009e0138061175901ee17d867f0b3e14641498df70116166415983af078e0622031c377083210942be810508910186013807b175600ec030835500c62ebc061809880c70244013807b1756018c0308bb50a2205845d9407b804e01ea030c027176a06640308baa8123009c5da809117522ec45be8097017a2eaa04bc027174e14640434091804e081418f4027804e025c68c8c0f040a0b3a013c03b004e025c67e820512cd009e05280a3013e0c0405d8d1506962cb411385f31c4638dc27585eb039e009c69c809107060f0c1b089268177029404f8301061d027e04f80a3040a03d204fc0a3013e08144c2409f8146029402a820500fe145c23083950be637e411e81a91c461bd41d58c1315c2250404f81331821028e05280971a46145c05140a5812e029405d8d171a5e078468582270be6373c71182b7005e1b4c06740a5812e050468b80551a5e34ac03f82f91a5217cc6fc8e230dea027c1108205164a029469382bd019f033c63a409f823e07ec279809e819f24a469640cd9c0a38c40b9835e817b0ee41488899143a0bf41e1845b05dd01fe02a83c10ac2085c1a9807f0a72125c16e85ae815b0f246f740978176025c05e81e1015a0334213823106b503364f58d24817b34d4696822d1a8102b60568d2a812f02ec01d80bd05f2025c06f40bd86aa)))) (q (q (ReplayFast.packedGroup 6 0x5062148465018904fe17286cc827b036c110863901b103a61e180e88267105c06540d5885203c2069c12f015100460088cbb1ad603541028d57017a0d1c643401180220234054401181a635340998d71002235d2099c25105ca3412008c011026504e60088306801f0044007413780220a0209ac0111be502b600880ac808b0044022412f802227aa084c011021104b600886ca825700440c34129802209c2092c0110619044e008811281f3004407c40c180220302090c0110395047600882a2823700440b14115802215da088c0111061042e00881d6820b00440fc4103802210f2080c0110ccd0186008806081ff004410440f5802206a2078c01111dd03ae0088dea81d3004444240e3802223b206fc0111bf1036e00886ae81b300440f540d5966e002461240d38746094468240a99aba004460f80a91902358420b88ef0856358a067c0110be501be037893a815300441a185dd1ac20b1c6fc86911ac635440548d5c8197004410140c580221a52061c0111c6d02fe00388d1166902f6008823a817700446e540b9824603fc01240b7802238d205ac0110a3d02ce00888d6808300445dd8bbd00820c3c5dc4041802204c45dd8bbd1c6a37446fc8691176e03c45c78b7f0082071c5cd83690d35029600886aa812f0044275406f80221ac2027c2d916f101060048ad28023013c05a804105ca0044004800b073601ba027c0970022002c0378517009e01040858d06812f01bc28d804f014901be00880b3012e01bc0f48040816701bc0a9804080df0044004806f009e010460f811b00ce0414059833b01e901be027806f183e046c0508104816b0d64020404f8022002c0038027008207a402780070a2e01bc60c40b3846a076a057c007012f002c013406f80120042020c08d0081016611c89cb0439013e0038e51002101060088009009d00460208011016602bc2888d65000e01bc0138059012d02be059801100b201040578d5e8167016400880410a2e144c6b980af800e01bc0138097801a013a02cc07f00b1010602c80a1008204b411a82b103b6097c057404180b2028411a8097000207cc260821d05620bdc0e6820f03ea097c020409780b20284083802900ce081a014c0a1020e08d40fd811d07f20482008c059074600440ff8058802300a4288806f004e003402c8091026231141dc8899049e02e41e1801118b2116c26d8bf0805301bc013800d026201640148aef1882025c1dc8899002202e41e18c5303da2fb2037c05900ea02cc02c823700de016405b8517016902de02c8b650a2238ac5af404f809e312c28b8c5a816b144c7158b7481670164053c26702d5028609a803a80b3016405380a101660412050c059014e001c05082fd001a0ef2059c007001a078202cc0a700b2001c0f0851b0a320cd202cc0a1014e001c17e800d00b1029e05380b3007e00ec1da80b501c6146425f40b58166029c05a803f007502d60a980b3814e0b8c058c3b50115029e05280a7033d02a64448c1e814f029405085150a3235ca052cd4f05d614446a280a11a95027e0458cfa812300341bf4087884e145c199405780122cea028c943012100f628c800e805b00240068afb005a31ba00dc0bf00a2119c15b803c801f003c02b80870036027c00a838502760d3c1d580e9001a2e3411e8b84813f006c00380e9063d006e00d8dd7051a04ec04f838504ae24c204fc00b001a0b541878af4810f003c02b807d840a0b4202bc00f0262001c013800f024a015c03e8c0d070a097203ec007004e006c46381ef005d015e0078007004e0494316844d0036069c1c18385181e34c40ad8b270386375c14681ef06460454279808902061ea2024c16d004d003e00780070092009c074807d0126001c013800d063e2e1c02b8e0701d62de2007c049001e021c00380e9004d021e5e48bcb061e2f3203ec0791705003e0248007004e003c07480070662009a007c007004e03a403c8b87170a26444ca8007001e009a03cc00700c70034013404980c6012412a8079137e0d8c122407980f201f404380c90006001400682d507ce313c05f8429006e0adc70a815d1075021e138807d8192019400680c701920f540db8bde80f308cc03c86af001a183c31c867b0416316203cc00d0605018e024825500c500f603c814f025200f430881fd0cfa090a031c00700c6346468b830f1a45018e0648007005e018c11d8271096d018e0648007005e34942798d371bd61abc1d5860f0c7204f2007c4eb1c0a08f42308e031c3600342408421001e0612024c063059a09546ed808302b2002c0068049026e2ba201bc461006d018e12a8ddb0062018a023c4151292011a03dc00b001a0b5409b8adc80c7001c1768007069a018c60c836b1819018e00480a91652021c596404380ae0ee4373804300f9011e28b8046809f144c194404d809a013a003c3a3000d016628c851518b5001e0468006806f1194032400f88c2146c2758df9047a049c70286f507c20f1c70d869f084e1a1403d83b2800f001c00780371aee30b41028009167d00de02c820500b200dc00382e502a2018c15e8383124625040368415051e0eac1178a9b037a0f0c05e84610c3239241cc406380c630d461c8ae5186230cc230859f053e096c18c82710d6e09ec15683d304d209ac2b28c3680c70c4c28b84610012) (q (ReplayFast.packedGroup 6 0x66a056c0451671021604280268143256c58f4085808a018a02cc079005101460058c3f05d22b9a014c08500a2019c02c8001010a01440838207005101660288085067608d41588059034a052c0fa405980a208d417b80850676083c1098095010a016402840858142014604283a300a1021606380ad074603040a380a9004e328c23180c5010a10a463740c78022031c20b80ad028e02a403f83a3004e340c0b582ad05560092063c0c70049032605e8be2815b03040a380a9001600340568ae3071a00d45f1804108520422063c0c1028e02a4116812700d2031c02040ad801606540608147015200bc2318025015a0504020805b0172021457d40c7878607745f140c1818e030400a83a312ca0c22063cc1d001a0e8c67e4003800624ca05fc003017d012600180488183000c14a40bb800609e205cc0031bb1029e001810e8127000c08b4077800601da047c0031bd101160018dda8063000c6eb4025811a02a46b780311ab601140128cbe806302340548d6f025e00c4020408180062372037c2d10699018e0ac82ec80c3001c0174057800e02a2029c00304d1012e04180268063000c6f480311ab602f4645404580a6000c468831a804b30a40898056803f0024618401b81161b32002cd19000e354a001c01f0006031c00d800505ad006e00f800302e10016002801b04ce07ec110801f004a000c063804b06fa119408a80c515ba08140c54025803e0094001800d0821007e0308007004a007c03080070006009402284110886118c07a8010808b000c01280c71906001c1914003812601bc001801b014e009c03e801b014e009c001800d188e30f40978b868007009402280030096018c60e80b3184d012e00d800d009601be1d1801a80c7009400d81d5184600341d18d008007000c003801b014e018a001c093000e011400180610252312416a8c4d072204e2030c01b0097029c013404580060114012809301f90116003801b000a029c133802703f6070411080c2804b123400d4003800603246008cf5085602f40788cd1082a24c40048b188007000c06480bd004a334c0998bf8804b009420b801b019203d4078842b008a1004003800d195901160458191006e33e2012c0c91806050c05b827f0d520ff405c808a800703240128cef008a0094001808f07ee12ac20b80d4808b00940648cf4804b0324001802519da023c0598cd0804b10ac03780c900062ffc04780b317f1006e06480030036022c0a2802500961f3c14e80450036022c02581a3037a1f3c01280c900c210541a88373020a0c92030c061008a032c00d808b0096068c0de87cf008a0094001814500c2031c0648c6715ee31a408282bf06e6048c630404b808a009400d808b0006051403080c7019209ac0258bdf18ce02ec634404b8036022c022802500ce000c0a28061018e0324215804b19da2ffc49d868d1ba2002458b84c503a207c40408cce809709ac022802500c203240258cc717ee02ee20b811a8097006c04582610006012c09e81a08097006c045826b008a009406481bd03a204dc1924045804a006c04580610192101c1fb80bd19a613140b340258036022c033804b004a098413b8044804b030411080250036022c0d281fd01750306025801b0116030413081488183000c0dd404b8036000c14381bb0472006a022c003039a02540d0824b036500960128061018e02f45f28c97192a109c037402581c6000c00d808b028a00946bd81311b090096071804500c200946bf8c2b085601bc6be40258036022c2628025024606f41b9804b020a0bc2025c0611b3210ac03080df0d22234c6cd4045818e0394647401b803603040688d4300c2031c016cc7d0852306c03780108037031c06080c90036317c0688061008a00b40544045823232ca016c0c901a2030400d8cb300c2031c62f8069197d006e06080c90036024c222401b812603040638045009600b403080c1015201a400d404b80360304063804b1915011606480890182006c0688061018e1044614842904ce0adc21c88fa8037034403080c1018e31fc60e8d5b0036007e04980a88037006c09f8d5480370adc23180091662006c020815f008a0e4c292801e8097018421480c10152118c08186c507561a34025834e81fb04a405440d181a2030406481310152038c01782e51971038e094806081a3081406880c1026202a4115806081a30304064831680c303040688a3101a203046b680c71906018405486e702620dcc0958d5280c3034406081531ad205442208c21018e055c0208205190629445298d5301fa038c1d683af00c1055e220801b1add054e06880c105ca0142068c0030116034462b8153034609840dc41538116074413740d181a2054209ec1fd027903460458003028a03440ab81bd03a2054a0abc08b000606840d181fd04c204f609e81b282a7054c5b3810516d5054e1bd810504e50346001808b028a019c2c180c706e60d44091841513ea0a3c0ab85cf14aa031c152837916d62c0c575857b023610b406887d282a303046a3808b185e00241da8b4081830304007800705350306060800f001a0f4c61c843708ca054461686e702620dcc7098c2a82a30304007800d062230e2060c00f000e03240018005004e0fcc6868ca504aa342c0608d12829f118c062412d88c604b20a1c42b0221) (ReplayFast.packedGroup 6 0x2cc001800f06160026045800d04ca02c4172800b019e175401d8009002a06840218062802b000c0fe80ef043e0362004c00b0116068c00481a4801b002c00081bb011608e402d400b81160a1c02d4009800607f40ce804700a5000e00482050006002400a800b023e0a140068383037e150471d80e709a201b2006c0f70016047c1108029000e009c0d380c3001a03b2005c029000e03dc01380910052001c07b8027001a005c0148007026200bc07b802701b6002c33d82df15d1005e0148131006e022400380f7004e069c0ad807901da002c578805500fe06c444e8aee802b000c0048029000e03dc03e80268013000c0048015002e01640a38005012e38145748c47189e006c03284891899006e623805f01ae02f45f44017872a00540018029000e0024013800500b2025c0678e23002e00bc08f822113e6042c5668b8d170e0ba45c44017812e19fc00b83c903ce040462c401780062b345c68b870282013a00ac003001202bc0144009800600540a6802900ea001c004800b1a4a34ac60684f301e90026005802900ea001c03080090252303a00ac0050006011400a8029000e01bc03a828d00f62c9200ac00300520114003839500de0a3403d804900d20b4a001c00301f6000c00d8d0d000e0ed46a34003802e00540028033000e000c00e8095008100760198015000a02f406f869100ce00ac00e828b012609dc0bb40038106005c01c802d000602c400f8020805b00cc0038015000a2cbc0168035015204a46584039802e00cc0048038805b02ec0164039800e099460d4033802a0014276801b0116027c01380991a2a344c043805c802b006c00a8031811e009a010cad5007e2cfa00ac0311d2e00840038015067900c60108007196204a4098805680430084262813b1d2e00c400480c480632cfc00fc129161d005e00d80171a1e001c0188005003e00ca018c031017a324a018c01b1a1e001c04e801d0702020466281291b09005e01c80170036012c003804d0679005e00d8017013e009c0bc8c090012017200bc007008205e40028031000e005c01640398076022a019c01b013e081459782bb168500ae64b8c9511122f9200dc1950536006c002802b025e00340468c2c8057006c00280bd03020a34055401b86aa003461c80df0d220434616831501e5004e006800b128600ac0548013003600141a58ae28057006c09880048037006c1468041025e259407080a8803700340648942802700a423a4005800a004c6bc803306223602009c01b007a0dbc00980848037006c009c02b076a0a94009803380a2023405140138066004c1728c408067004c015803900120b946d58b531b5e36b43e7857b082e09ac0904013805600e428e808d000a016c195828700660004009823900c606d402983ff058601c42a3406380b60a1c197832b04ca08e40da83ff01de0aa403182c3014e151a031c2af099201cc1a940339d2e00ca02dc067029209dc10c402b800e354c04680a9000e00aa01cc00700b6354c01c82a480b7023402d80510145016e003803b009a0c4418d40338066049201dc1d305c2019c01d80dc80a3014400780050181014604680b10151011e1568134800b00a40038005004e016c05c8062800b051c014800d00a2001461f81a71876002c0234051800a003462284ed028e014461d40058052069c4df8004808f00640238d59000e0c140134047803200ac0038027132e001c01381c101f2003c0238bbf05b22e42023c097001a07040618221014a1a841a08e0501b619ec307804718560e5408f806102aa040407f86c515220f2c1e2842303c5011e0e08395001a27c42a78c2b0a92047c1e1810100c100ae06d80971c0a19ec0238024803301dc00c808b00d6026c00c808b005601dc06380ad011602a42138035029e00ba04dc0770032022c0504019818e01dc01580190152026c02280cc813701dc00c806b808a2cc200cc0c7005602d404d82f500322d5404b8e05019601ac588824715cd032e5ab8aff08561b1470e8b108137026c5a640b5818e00ac065809b16c62d8405a841715d1032e00c80c705ea032c0948e1d1635032e0638427029e031c06582f50032387458c82ff0239032e02280c700ee00ac065808b1662022c06680a88197031c03b802b019602a459880cd8062005c57d80690049032e063802b0032032c0a28b508197032c06685c705162c140348b70819b00640a240cb803205145ae40c780ee011459a8b4f01160064063814516cd031e5b685c704f60a2c5b582830221026e17a808a80ef0174003804505a22c9a02ec02b00ee017402d800701720b54592405d8056017403b809b025a0534030409b808a2b9c5ac846101ea2d5203bc00f000e01140b2405d808a001c04d402b818e13b402e80cb00ee003c05c807501a225fc5a0802b012e109c7188e0513a20d7c2508413087e0f8c24f84790ce501de03b803f166200fc59a805d1bbe02f457d40cb819601dc01f8b388197003c03b80cc818f00fc0658077018e2ce400780cd80ea2d22063c3950132031c00780d1019a01d45a040d180ea2cf2066c097084e033407940c7818e2cc2065c077000e2cc459c80c781662cd204ec0291a91011e023861880770a1c045809d047200ea062cc2d02522fda04ac08d01a500ee2e3803b039a0a5c04a40c1800e))) (q (ReplayFast.packedGroup 2 0x6ac02b4001801600041d58005000e002402b800d144202fa006c23d004900061d5800900ae03a4005800500020db41b98371083e0d5c1d580070012004402b80b701d600942308d6d04da359a005c00d0016008c003835500120064020812f011a015a006c355004e002c01180188017000c00780091462) (q (ReplayFast.packedGroup 1 0x2c01880048003002c00281310012002c0028007002200041a7835312820dcc20a800d000e00246b68d6702362254082400d8012001c0128353082a) (ReplayFast.packedGroup 0 0x800f0005000600480130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22721 : (runProg 6 (evenMask 217) (s22721,get4 s22721 0) p22721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h70 h74 h89 h98 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u55 := (R u119 Z2787 119)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s22721 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1104,Z6296,Z1104,Z1104⟩,⟨(R u112 Z2071 112),(R (R Z7199 u74 74) u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3427⟩,⟨⟨(R u70 (R Z299 u66 66) 70),Z5359,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u89 Z1388 89),Z6572,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2359 48),Z7324,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3670⟩,⟨⟨Z564,Z5743,Z564,Z564⟩,⟨(R u96 Z1599 96),Z6771,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2672,Z7495,Z2672,Z2672⟩,Z3877⟩,⟨⟨Z775,Z6000,Z775,Z775⟩,⟨(R u98 Z1846 98),(R Z7041 u74 74),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z3078,(R Z7659 u125 125),Z3078,Z3078⟩,Z4912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5152,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R Z6340 u122 122),Z1148,Z1148⟩,⟨Z2191,(R (R Z7220 u74 74) u105 105),Z2191,Z2191⟩,Z3465⟩,⟨⟨Z343,Z5413,Z343,Z343⟩,⟨(R u96 Z1450 96),Z6612,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2404 48),(R (R Z7382 u105 105) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3760⟩,⟨⟨Z622,Z5784,Z622,Z622⟩,⟨(R u32 Z1634 32),Z6794,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2749,(R Z7537 u123 123),Z2749,Z2749⟩,Z4740⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6116,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1899,(R Z7079 u122 122),Z1899,Z1899⟩,⟨Z3165,(R Z7773 u122 122),Z3165,Z3165⟩,Z4935⟩⟩,⟨⟨⟨Z185,Z5217,Z185,Z185⟩,⟨(R u32 Z1215 32),(R Z6400 u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2254 48),(R Z7260 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3527⟩,⟨⟨(R u70 Z391 70),Z5586,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u89 Z1503 89),(R Z6684 u123 123),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2458 48),Z7426,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3816⟩,⟨⟨Z660,Z5856,Z660,Z660⟩,⟨(R u96 Z1654 96),(R Z6822 u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u119 Z2823 119),(R (R Z7566 u123 123) u125 125),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z4769⟩,⟨⟨Z993,(R Z6174 u74 74),Z993,Z993⟩,⟨(R u98 (R u70 Z1969 70) 98),Z7110,(R u98 (R u70 Z1969 70) 98),(R u98 (R u70 Z1969 70) 98)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7832 u105 105) u123 123) u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5001⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5272,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 Z1283 89),Z6457,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2312,Z7298,Z2312,Z2312⟩,Z3618⟩,⟨⟨Z519,Z5695,Z519,Z519⟩,⟨(R u96 Z1556 96),(R Z6750 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2482 112),(R Z7467 u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3857⟩,⟨⟨Z736,Z5883,Z736,Z736⟩,⟨Z1796,(R Z6860 u122 122),Z1796,Z1796⟩,⟨Z2962,(R Z7609 u122 122),Z2962,Z2962⟩,Z4858⟩,⟨⟨Z1039,Z6248,Z1039,Z1039⟩,⟨(R u48 Z2032 48),(R Z7174 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3341,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5127,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R Z1121 u6 6),Z6304,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2084,(R Z7203 u74 74),Z2084,Z2084⟩,Z3437⟩,⟨⟨Z310,Z5371,Z310,Z310⟩,⟨(R u89 Z1398 89),Z6580,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2363 48),(R Z7330 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3680⟩,⟨⟨Z586,Z5747,Z586,Z586⟩,⟨(R u96 Z1603 96),(R Z6778 u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7503,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3881⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6020 u122 122),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1856 98),(R Z7047 u74 74),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z3104 u122 122),(R Z7664 u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z4916⟩⟩,⟨⟨⟨Z158,Z5173,Z158,Z158⟩,⟨(R Z1173 u55 55),Z6349,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2204,(R (R Z7226 u74 74) u125 125),Z2204,Z2204⟩,Z3503⟩,⟨⟨Z348,Z5417,Z348,Z348⟩,⟨(R u96 Z1457 96),(R Z6629 u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2411 48),Z7403,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3764⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5801,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),(R Z6803 u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2757 u50 50),Z7541,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z4746⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6137,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7086,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3182,(R (R Z7781 u105 105) u125 125),Z3182,Z3182⟩,Z4947⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5247,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1221 32),Z6413,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2266,(R Z7266 u74 74),Z2266,Z2266⟩,Z3533⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5641,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1521 32),(R (R Z6708 u122 122) u125 125),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2468 48),(R Z7433 u125 125),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3828⟩,⟨⟨Z668,Z5861,Z668,Z668⟩,⟨(R u96 Z1658 96),(R Z6827 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7572,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,Z4774⟩,⟨⟨Z1014,(R Z6185 u74 74),Z1014,Z1014⟩,⟨Z1990,Z7137,Z1990,Z1990⟩,(R u112 (R u96 Z3306 96) 112),Z5007⟩⟩,⟨⟨⟨(R u70 Z277 70),Z5287,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z6465 u105 105),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2318,(R Z7304 u122 122),Z2318,Z2318⟩,Z3645⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5704,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6756 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2487 112),(R (R Z7472 u105 105) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3861⟩,⟨⟨Z741,(R Z5943 u122 122),Z741,Z741⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6864 u105 105),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7613 u105 105),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4884⟩,⟨⟨Z1044,Z6264,Z1044,Z1044⟩,⟨(R u48 Z2041 48),(R Z7180 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3386,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5139,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1127 70),Z6318,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7209 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3446⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5381,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),(R Z6596 u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2378 112),(R Z7336 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3703⟩,⟨⟨Z600,Z5751,Z600,Z600⟩,⟨(R u96 Z1607 96),Z6784,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u49 Z2686 49),Z7507,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3885⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6101 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1860 98),Z7059,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z3114,(R Z7668 u105 105),Z3114,Z3114⟩,Z4921⟩⟩,⟨⟨⟨(R Z166 u3 3),Z5186,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1185,Z6368,Z1185,Z1185⟩,⟨Z2233,(R Z7232 u74 74),Z2233,Z2233⟩,Z3510⟩,⟨⟨Z352,Z5478,Z352,Z352⟩,⟨Z1480,(R (R Z6644 u105 105) u122 122),Z1480,Z1480⟩,⟨(R u112 Z2431 112),Z7411,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3771⟩,⟨⟨Z648,Z5816,Z648,Z648⟩,⟨(R u96 Z1646 96),Z6809,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2776,(R Z7546 u105 105),Z2776,Z2776⟩,Z4750⟩,⟨⟨Z968,Z6148,Z968,Z968⟩,⟨(R Z1948 u6 6),(R Z7092 u122 122),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z3208 u125 125),(R (R Z7795 u122 122) u125 125),(R Z3208 u125 125),(R Z3208 u125 125)⟩,Z4960⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5259,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u96 Z1236 96),(R Z6421 u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2279 112),(R (R Z7272 u74 74) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3566⟩,⟨⟨(R u2 Z473 2),Z5668,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1532 32),Z6734,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2473 112),(R Z7458 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3832⟩,⟨⟨Z677,Z5865,Z677,Z677⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6850,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2852,Z7597,Z2852,Z2852⟩,Z4779⟩,⟨⟨Z1018,(R Z6216 u74 74),Z1018,Z1018⟩,⟨(R u119 Z2009 119),(R Z7149 u122 122),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3322,Z5036⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5303,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R Z1329 u25 25),Z6473,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7308,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3654⟩,⟨⟨Z545,Z5712,Z545,Z545⟩,⟨(R u32 Z1575 32),(R (R Z6761 u74 74) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2646,(R Z7478 u125 125),Z2646,Z2646⟩,Z3868⟩,⟨⟨Z748,(R Z5962 u74 74),Z748,Z748⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6873 u125 125),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z3018,(R Z7624 u122 122),Z3018,Z3018⟩,Z4903⟩,⟨⟨Z1070,Z6272,Z1070,Z1070⟩,⟨(R u48 Z2048 48),(R (R Z7187 u74 74) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3394,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5144,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1133 70),Z6328,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2152,(R (R Z7214 u74 74) u125 125),Z2152,Z2152⟩,Z3454⟩,⟨⟨Z334,Z5404,Z334,Z334⟩,⟨(R u96 Z1440 96),(R Z6603 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2389 112),(R Z7342 u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3735⟩,⟨⟨Z616,Z5765,Z616,Z616⟩,⟨(R u32 Z1629 32),(R Z6790 u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2699 49),(R Z7532 u105 105),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z4735⟩,⟨⟨(R u2 Z895 2),Z6108,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R Z1892 u33 33),Z7068,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z3126 u57 57),(R (R Z7685 u122 122) u123 123),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4926⟩⟩,⟨⟨⟨Z175,Z5197,Z175,Z175⟩,⟨(R u119 Z1192 119),Z6380,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R Z7237 u74 74) u125 125),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3521⟩,⟨⟨(R Z377 u6 6),Z5540,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R Z1488 u25 25),(R Z6664 u122 122),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2435 112),Z7418,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3794⟩,⟨⟨Z654,Z5849,Z654,Z654⟩,⟨(R u96 Z1650 96),(R Z6816 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7556 u125 125),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4760⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R Z6165 u125 125),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u98 (R u70 Z1957 70) 98),Z7099,(R u98 (R u70 Z1957 70) 98),(R u98 (R u70 Z1957 70) 98)⟩,⟨(R Z3236 u55 55),(R (R Z7801 u105 105) u123 123),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z4971⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5264,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1244 96),Z6429,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z7277 u74 74) u105 105) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3613⟩,⟨⟨(R u2 Z479 2),Z5686,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1546 96),(R Z6741 u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2478 112),Z7462,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3852⟩,⟨⟨(R u70 Z706 70),Z5869,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6855 u125 125),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u119 Z2867 119),(R Z7603 u123 123),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z4821⟩,⟨⟨Z1031,(R (R Z6232 u74 74) u125 125),Z1031,Z1031⟩,⟨(R u119 Z2019 119),(R (R Z7155 u105 105) u122 122),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3333,Z5053⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z5309,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6485 u123 123),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u48 Z2349 48),(R Z7318 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3663⟩,⟨⟨Z557,Z5733,Z557,Z557⟩,⟨(R u32 Z1579 32),Z6765,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7488 u123 123) u125 125),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3873⟩,⟨⟨Z768,Z5976,Z768,Z768⟩,⟨Z1828,(R Z7037 u74 74),Z1828,Z1828⟩,⟨Z3052,(R Z7653 u105 105),Z3052,Z3052⟩,Z4907⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z6290 u125 125),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u112 Z2064 112),(R Z7193 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3412,Z5077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1116 u6 6),Z6298,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u112 Z2073 112),(R (R Z7200 u74 74) u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3433⟩,⟨⟨Z300,Z5360,Z300,Z300⟩,⟨(R u89 Z1389 89),(R Z6573 u105 105),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2360 48),(R Z7325 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3672⟩,⟨⟨Z567,Z5744,Z567,Z567⟩,⟨(R u96 Z1600 96),(R Z6772 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2673,Z7496,Z2673,Z2673⟩,Z3878⟩,⟨⟨Z777,Z6008,Z777,Z777⟩,⟨(R u98 Z1847 98),(R Z7044 u74 74),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z7660 u105 105),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩,Z4913⟩⟩,⟨⟨⟨Z141,Z5160,Z141,Z141⟩,⟨Z1149,(R Z6342 u123 123),Z1149,Z1149⟩,⟨Z2192,(R Z7221 u74 74),Z2192,Z2192⟩,Z3489⟩,⟨⟨Z344,Z5414,Z344,Z344⟩,⟨(R u96 Z1451 96),(R Z6620 u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2405 48),Z7398,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3761⟩,⟨⟨Z628,Z5785,Z628,Z628⟩,⟨(R u32 Z1636 32),Z6797,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2750,(R Z7538 u125 125),Z2750,Z2750⟩,Z4742⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6120,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R Z1919 u97 97),(R Z7080 u123 123),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z3175,(R Z7775 u125 125),Z3175,Z3175⟩,Z4936⟩⟩,⟨⟨⟨Z186,Z5224,Z186,Z186⟩,⟨(R u32 Z1216 32),Z6401,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2259 48),(R (R Z7263 u74 74) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3528⟩,⟨⟨Z404,Z5597,Z404,Z404⟩,⟨(R u89 Z1504 89),(R Z6686 u125 125),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2460 48),(R Z7427 u105 105),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3817⟩,⟨⟨Z665,Z5857,Z665,Z665⟩,⟨(R u96 Z1655 96),Z6823,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 Z2833 119),Z7569,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z4770⟩,⟨⟨Z999,(R Z6178 u74 74),Z999,Z999⟩,⟨Z1977,(R Z7111 u105 105),Z1977,Z1977⟩,(R u48 (R u32 Z3283 32) 48),Z5002⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5274,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u89 Z1292 89),Z6460,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2313,Z7299,Z2313,Z2313⟩,Z3619⟩,⟨⟨Z522,Z5696,Z522,Z522⟩,⟨(R u96 Z1557 96),(R Z6751 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2483 112),(R Z7468 u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3858⟩,⟨⟨Z738,Z5895,Z738,Z738⟩,⟨Z1798,(R Z6861 u123 123),Z1798,Z1798⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7610 u123 123),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4865⟩,⟨⟨Z1040,Z6257,Z1040,Z1040⟩,⟨(R u48 Z2035 48),(R Z7175 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3355,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5133,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1122,Z6313,Z1122,Z1122⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z7206 u74 74),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3439⟩,⟨⟨Z320,Z5372,Z320,Z320⟩,⟨(R u89 Z1400 89),Z6582,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2364 48),(R Z7331 u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3697⟩,⟨⟨Z588,Z5748,Z588,Z588⟩,⟨(R u96 Z1604 96),Z6779,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7504,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3882⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6024 u123 123),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1857 98),(R (R Z7051 u74 74) u123 123),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z3107,(R Z7665 u123 123),Z3107,Z3107⟩,Z4918⟩⟩,⟨⟨⟨Z159,Z5183,Z159,Z159⟩,⟨Z1175,Z6352,Z1175,Z1175⟩,⟨Z2205,(R Z7229 u74 74),Z2205,Z2205⟩,Z3505⟩,⟨⟨Z349,Z5451,Z349,Z349⟩,⟨(R u96 Z1458 96),(R Z6632 u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2428 112),(R Z7404 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3765⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5813,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),(R Z6804 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2759 u50 50),(R Z7543 u122 122),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z4747⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6140,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1924,Z7087,Z1924,Z1924⟩,⟨Z3184,Z7782,Z3184,Z3184⟩,Z4956⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5253,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1229 96),Z6416,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2269 112),(R Z7267 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3534⟩,⟨⟨(R u2 Z470 2),Z5649,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1522 32),(R (R Z6712 u123 123) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2469 48),Z7453,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3829⟩,⟨⟨Z669,Z5862,Z669,Z669⟩,⟨(R u98 Z1749 98),(R Z6828 u125 125),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7573,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z4775⟩,⟨⟨Z1015,(R Z6200 u74 74),Z1015,Z1015⟩,⟨Z1992,(R Z7138 u105 105),Z1992,Z1992⟩,(R u112 (R u96 Z3309 96) 112),Z5010⟩⟩,⟨⟨⟨(R u70 Z281 70),Z5292,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1307,(R Z6468 u105 105),Z1307,Z1307⟩,⟨Z2319,(R Z7305 u123 123),Z2319,Z2319⟩,Z3647⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5705,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R (R Z6757 u74 74) u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7473 u105 105) u125 125),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3862⟩,⟨⟨Z743,(R Z5950 u125 125),Z743,Z743⟩,⟨(R Z1813 u97 97),(R (R Z6866 u105 105) u122 122),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z3005,(R (R Z7615 u105 105) u122 122),Z3005,Z3005⟩,Z4896⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6268 u105 105),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2044 48),(R (R Z7181 u74 74) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3388,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5140,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z6320,Z1128,Z1128⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7210 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3447⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5389,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),(R Z6597 u125 125),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2385 112),Z7337,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3704⟩,⟨⟨(R Z612 u74 74),Z5752,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1608 96),Z6785,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2687 49),(R Z7510 u123 123),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3886⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6102 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1869,Z7060,Z1869,Z1869⟩,⟨Z3115,(R (R Z7670 u105 105) u122 122),Z3115,Z3115⟩,Z4922⟩⟩,⟨⟨⟨Z172,Z5189,Z172,Z172⟩,⟨Z1186,Z6370,Z1186,Z1186⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z7233 u74 74),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3514⟩,⟨⟨Z353,Z5480,Z353,Z353⟩,⟨Z1481,(R (R Z6648 u105 105) u123 123),Z1481,Z1481⟩,⟨(R u112 Z2432 112),Z7414,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3773⟩,⟨⟨Z650,Z5832,Z650,Z650⟩,⟨(R u96 Z1647 96),Z6810,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2780,(R (R Z7549 u105 105) u122 122),Z2780,Z2780⟩,Z4751⟩,⟨⟨(R Z983 u81 81),Z6149,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1950 u6 6) u34 34),(R Z7093 u123 123),(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨Z3211,(R Z7797 u105 105),Z3211,Z3211⟩,Z4961⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5260,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1238 96),(R Z6423 u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2280 112),(R (R Z7273 u74 74) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3589⟩,⟨⟨Z475,Z5669,Z475,Z475⟩,⟨(R u32 Z1533 32),Z6735,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2475 112),(R Z7459 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3842⟩,⟨⟨(R Z695 u6 6),Z5866,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6851,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R Z2864 u55 55),(R Z7598 u105 105),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4780⟩,⟨⟨Z1019,(R (R Z6224 u74 74) u122 122),Z1019,Z1019⟩,⟨(R u119 Z2015 119),(R Z7150 u123 123),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3324,Z5044⟩⟩,⟨⟨⟨(R u70 Z288 70),Z5304,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1333,Z6476,Z1333,Z1333⟩,⟨(R Z2345 u125 125),Z7311,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3656⟩,⟨⟨Z548,Z5720,Z548,Z548⟩,⟨(R u32 Z1576 32),(R (R Z6762 u74 74) u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2647,(R Z7482 u125 125),Z2647,Z2647⟩,Z3869⟩,⟨⟨Z749,(R Z5964 u74 74),Z749,Z749⟩,⟨Z1818,(R Z6876 u123 123),Z1818,Z1818⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7626 u125 125),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4904⟩,⟨⟨Z1071,Z6276,Z1071,Z1071⟩,⟨(R u48 Z2050 48),(R Z7188 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3395,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5145,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1138 70),Z6330,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z2162 u34 34),(R Z7215 u74 74),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3455⟩,⟨⟨Z336,Z5405,Z336,Z336⟩,⟨(R u96 Z1444 96),(R Z6604 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2390 112),(R Z7370 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3756⟩,⟨⟨(R Z617 u74 74),Z5775,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1630 32),(R Z6791 u123 123),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u49 Z2700 49),Z7533,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z4736⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6110,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7069,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z3127 u57 57),(R (R Z7686 u122 122) u125 125),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4928⟩⟩,⟨⟨⟨Z176,Z5198,Z176,Z176⟩,⟨(R u119 Z1193 119),Z6381,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2240 u123 123),(R Z7257 u74 74),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3522⟩,⟨⟨Z378,Z5541,Z378,Z378⟩,⟨Z1490,(R Z6668 u123 123),Z1490,Z1490⟩,⟨(R u112 Z2436 112),(R Z7420 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3799⟩,⟨⟨Z656,Z5852,Z656,Z656⟩,⟨(R u96 Z1651 96),(R Z6817 u125 125),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2786 u114 114),(R Z7560 u125 125),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4762⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z6166 u125 125),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u70 Z1960 70),(R Z7100 u105 105),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7802 u105 105) u125 125),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩,Z4973⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5265,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1245 96),Z6432,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2295,(R (R Z7286 u74 74) u125 125),Z2295,Z2295⟩,Z3614⟩,⟨⟨(R Z482 u9 9),Z5687,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u96 Z1547 96),(R Z6747 u125 125),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2479 112),Z7463,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3854⟩,⟨⟨(R Z720 u74 74),Z5870,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6856 u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2892,(R Z7604 u125 125),Z2892,Z2892⟩,Z4848⟩,⟨⟨Z1036,Z6234,Z1036,Z1036⟩,⟨(R u119 Z2022 119),(R (R Z7156 u105 105) u123 123),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3335,Z5056⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z5312,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1360,(R Z6488 u123 123),Z1360,Z1360⟩,⟨(R u48 Z2350 48),(R Z7319 u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3665⟩,⟨⟨Z559,Z5738,Z559,Z559⟩,⟨(R u32 Z1580 32),Z6766,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7489,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3874⟩,⟨⟨Z771,Z5980,Z771,Z771⟩,⟨Z1843,(R Z7038 u74 74),Z1843,Z1843⟩,⟨Z3054,Z7654,Z3054,Z3054⟩,Z4908⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R Z6292 u125 125),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u112 Z2065 112),(R Z7194 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3418,Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5110,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1117,Z6301,Z1117,Z1117⟩,⟨(R u112 Z2074 112),(R (R Z7201 u74 74) u125 125),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3434⟩,⟨⟨Z308,Z5362,Z308,Z308⟩,⟨Z1394,(R Z6576 u105 105),Z1394,Z1394⟩,⟨(R u48 Z2361 48),Z7327,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3675⟩,⟨⟨Z569,Z5745,Z569,Z569⟩,⟨(R u96 Z1601 96),Z6773,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2674,(R Z7498 u122 122),Z2674,Z2674⟩,Z3879⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6012,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1848 98),(R Z7045 u74 74),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z3101 u122 122) u123 123),Z7661,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩,Z4914⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5164,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1159,(R Z6346 u125 125),Z1159,Z1159⟩,⟨Z2198,(R (R Z7224 u74 74) u122 122),Z2198,Z2198⟩,Z3500⟩,⟨⟨Z345,Z5415,Z345,Z345⟩,⟨(R u96 Z1452 96),(R Z6625 u125 125),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2409 48),Z7399,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3762⟩,⟨⟨Z634,Z5787,Z634,Z634⟩,⟨(R u32 Z1637 32),Z6798,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2754,(R Z7539 u105 105),Z2754,Z2754⟩,Z4743⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6121,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7081 u125 125),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z3176,(R Z7777 u105 105),Z3176,Z3176⟩,Z4937⟩⟩,⟨⟨⟨Z187,Z5230,Z187,Z187⟩,⟨(R u32 Z1218 32),Z6402,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2260 48),(R (R Z7264 u74 74) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3530⟩,⟨⟨(R u65 Z443 65),Z5603,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1509 89),(R Z6688 u125 125),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2462 48),Z7428,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3823⟩,⟨⟨Z666,Z5859,Z666,Z666⟩,⟨(R u96 Z1656 96),Z6824,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7570,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,Z4771⟩,⟨⟨Z1005,(R Z6182 u74 74),Z1005,Z1005⟩,⟨Z1981,(R Z7115 u122 122),Z1981,Z1981⟩,(R u48 (R u32 Z3284 32) 48),Z5004⟩⟩,⟨⟨⟨(R u70 Z275 70),Z5280,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u121 (R u89 Z1296 89) 121),Z6461,(R u121 (R u89 Z1296 89) 121),(R u121 (R u89 Z1296 89) 121)⟩,⟨Z2314,(R Z7300 u105 105),Z2314,Z2314⟩,Z3620⟩,⟨⟨Z531,Z5697,Z531,Z531⟩,⟨(R u96 Z1558 96),(R Z6752 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2484 112),(R Z7469 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3859⟩,⟨⟨Z739,Z5930,Z739,Z739⟩,⟨Z1800,(R Z6862 u125 125),Z1800,Z1800⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7611 u125 125),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4875⟩,⟨⟨Z1041,Z6260,Z1041,Z1041⟩,⟨(R u48 Z2038 48),(R Z7176 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3384,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5137,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u70 Z1124 70),Z6314,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7207 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3443⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5374,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1411 u123 123),Z6584,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u112 Z2375 112),Z7334,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3699⟩,⟨⟨Z590,Z5749,Z590,Z590⟩,⟨(R u96 Z1605 96),Z6780,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7505 u105 105),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3883⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6026 u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1858 98),(R (R Z7052 u74 74) u125 125),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z3108,(R Z7666 u125 125),Z3108,Z3108⟩,Z4919⟩⟩,⟨⟨⟨Z160,Z5184,Z160,Z160⟩,⟨Z1177,Z6353,Z1177,Z1177⟩,⟨Z2209,(R Z7230 u74 74),Z2209,Z2209⟩,Z3506⟩,⟨⟨Z350,Z5453,Z350,Z350⟩,⟨Z1466,(R Z6633 u105 105),Z1466,Z1466⟩,⟨(R u112 Z2429 112),(R Z7409 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3767⟩,⟨⟨Z645,Z5814,Z645,Z645⟩,⟨(R u96 Z1644 96),(R Z6805 u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2774,(R Z7544 u123 123),Z2774,Z2774⟩,Z4748⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6144 u105 105),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1927,(R Z7088 u105 105),Z1927,Z1927⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7788 u122 122),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩,Z4957⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5257,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1232 96),Z6417,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2273 112),(R (R Z7270 u74 74) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3536⟩,⟨⟨Z471,Z5652,Z471,Z471⟩,⟨(R u32 Z1523 32),(R Z6731 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2471 48),(R Z7454 u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3830⟩,⟨⟨Z670,Z5863,Z670,Z670⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6848,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7575 u122 122),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,Z4777⟩,⟨⟨Z1016,(R Z6202 u74 74),Z1016,Z1016⟩,⟨(R Z2002 u55 55),(R Z7144 u125 125),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u112 (R u96 Z3310 96) 112),Z5011⟩⟩,⟨⟨⟨(R u70 Z282 70),Z5293,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1324,Z6469,Z1324,Z1324⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7306 u125 125),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3649⟩,⟨⟨Z541,Z5706,Z541,Z541⟩,⟨(R u32 Z1573 32),(R Z6758 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2628,(R Z7476 u122 122),Z2628,Z2628⟩,Z3864⟩,⟨⟨Z746,(R Z5951 u125 125),Z746,Z746⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z6867 u105 105) u123 123),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z3006,(R (R Z7616 u105 105) u123 123),Z3006,Z3006⟩,Z4897⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z6269,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2045 48),(R Z7183 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3392,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5141,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1130,(R Z6324 u105 105),Z1130,Z1130⟩,⟨Z2136,(R (R Z7212 u74 74) u122 122),Z2136,Z2136⟩,Z3449⟩,⟨⟨Z332,Z5393,Z332,Z332⟩,⟨(R u32 Z1431 32),(R Z6600 u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2386 112),(R Z7340 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3708⟩,⟨⟨(R Z613 u74 74),Z5760,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1627 32),(R Z6786 u105 105),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u49 Z2688 49),(R Z7511 u125 125),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4733⟩,⟨⟨Z883,(R Z6103 u74 74),Z883,Z883⟩,⟨Z1871,(R Z7061 u105 105),Z1871,Z1871⟩,⟨Z3120,(R (R Z7672 u105 105) u125 125),Z3120,Z3120⟩,Z4923⟩⟩,⟨⟨⟨Z173,Z5192,Z173,Z173⟩,⟨(R u119 Z1187 119),Z6372,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R Z2237 u105 105),(R (R Z7235 u74 74) u122 122),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3515⟩,⟨⟨(R Z374 u6 6),Z5505,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1482,(R (R Z6652 u105 105) u125 125),Z1482,Z1482⟩,⟨(R u112 Z2433 112),Z7415,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3774⟩,⟨⟨Z651,Z5834,Z651,Z651⟩,⟨(R u96 Z1648 96),(R Z6811 u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7550 u105 105) u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4757⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6160 u122 122),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u98 Z1951 98),(R Z7094 u125 125),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3234,(R Z7798 u105 105),Z3234,Z3234⟩,Z4969⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5262,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u96 Z1241 96),(R Z6424 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2281 112),(R (R (R Z7275 u74 74) u105 105) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3591⟩,⟨⟨(R u2 Z477 2),Z5671,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u32 Z1534 32),Z6736,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2476 112),(R Z7460 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3847⟩,⟨⟨(R Z697 u6 6),Z5867,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1765,(R Z6853 u122 122),Z1765,Z1765⟩,⟨(R Z2865 u55 55),Z7600,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4781⟩,⟨⟨Z1024,(R (R Z6228 u74 74) u123 123),Z1024,Z1024⟩,⟨Z2016,(R Z7151 u125 125),Z2016,Z2016⟩,Z3328,Z5049⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5305,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u89 Z1335 89),(R Z6481 u122 122),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7312,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3658⟩,⟨⟨Z550,Z5724,Z550,Z550⟩,⟨(R u32 Z1577 32),(R (R Z6763 u74 74) u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2648,(R (R Z7486 u122 122) u123 123),Z2648,Z2648⟩,Z3870⟩,⟨⟨Z761,Z5970,Z761,Z761⟩,⟨Z1824,(R Z6877 u125 125),Z1824,Z1824⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7631 u122 122) u125 125),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4905⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6284 u122 122),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u112 Z2058 112),(R Z7189 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3397,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z5146,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u70 Z1140 70),Z6332,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R Z7218 u74 74),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3456⟩,⟨⟨Z340,Z5410,Z340,Z340⟩,⟨(R u96 Z1445 96),Z6606,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2402 48),(R Z7375 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3758⟩,⟨⟨Z618,Z5776,Z618,Z618⟩,⟨(R u32 Z1632 32),(R Z6792 u125 125),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2734,Z7534,Z2734,Z2734⟩,Z4737⟩,⟨⟨Z920,Z6113,Z920,Z920⟩,⟨(R (R Z1896 u5 5) u33 33),Z7073,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z3130 u57 57),(R (R Z7687 u123 123) u125 125),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4932⟩⟩,⟨⟨⟨Z177,Z5203,Z177,Z177⟩,⟨Z1195,Z6384,Z1195,Z1195⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z7258 u74 74) u105 105),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3524⟩,⟨⟨(R Z379 u6 6),Z5561,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u89 Z1497 89),(R Z6672 u125 125),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2437 112),(R Z7421 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3810⟩,⟨⟨Z657,Z5854,Z657,Z657⟩,⟨(R u96 Z1652 96),Z6820,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 Z2821 119),(R (R Z7564 u122 122) u123 123),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z4763⟩,⟨⟨Z989,(R Z6168 u125 125),Z989,Z989⟩,⟨(R u98 (R u70 Z1963 70) 98),(R Z7106 u125 125),(R u98 (R u70 Z1963 70) 98),(R u98 (R u70 Z1963 70) 98)⟩,⟨Z3264,(R Z7811 u125 125),Z3264,Z3264⟩,Z4974⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5266,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1247 96),(R Z6444 u123 123),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2310,Z7293,Z2310,Z2310⟩,Z3615⟩,⟨⟨Z512,Z5692,Z512,Z512⟩,⟨(R u96 Z1548 96),(R Z6748 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2480 112),(R Z7465 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3855⟩,⟨⟨Z724,Z5871,Z724,Z724⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6857,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2958,(R Z7605 u105 105),Z2958,Z2958⟩,Z4854⟩,⟨⟨Z1037,Z6240,Z1037,Z1037⟩,⟨(R u119 Z2023 119),(R (R Z7157 u105 105) u125 125),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3337,Z5057⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z5313,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1368,(R Z6492 u125 125),Z1368,Z1368⟩,⟨(R u48 Z2351 48),Z7320,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3666⟩,⟨⟨Z560,Z5741,Z560,Z560⟩,⟨(R u32 Z1581 32),Z6767,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7492,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3875⟩,⟨⟨Z773,Z5981,Z773,Z773⟩,⟨(R Z1844 u34 34),(R Z7039 u74 74),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z3066,(R Z7657 u122 122),Z3066,Z3066⟩,Z4910⟩,⟨⟨Z1095,Z6293,Z1095,Z1095⟩,⟨(R u112 Z2067 112),(R (R Z7195 u74 74) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3422,Z5091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5116,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z1119 u6 6),Z6302,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u112 Z2076 112),(R Z7202 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3436⟩,⟨⟨Z309,Z5368,Z309,Z309⟩,⟨(R u89 Z1397 89),Z6577,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2362 48),(R Z7329 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3677⟩,⟨⟨Z574,Z5746,Z574,Z574⟩,⟨(R u96 Z1602 96),(R Z6777 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7500 u125 125),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3880⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6018 u122 122),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1854,(R (R Z7046 u74 74) u105 105),Z1854,Z1854⟩,⟨(R Z3103 u123 123),Z7662,(R Z3103 u123 123),(R Z3103 u123 123)⟩,Z4915⟩⟩,⟨⟨⟨(R u2 Z153 2),Z5167,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1160,(R Z6348 u125 125),Z1160,Z1160⟩,⟨Z2203,(R (R Z7225 u74 74) u123 123),Z2203,Z2203⟩,Z3501⟩,⟨⟨Z347,Z5416,Z347,Z347⟩,⟨(R u96 Z1456 96),(R Z6628 u125 125),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2410 48),Z7402,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3763⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5788,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1639 32),(R Z6799 u105 105),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2755 u50 50),Z7540,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z4745⟩,⟨⟨Z936,Z6133,Z936,Z936⟩,⟨(R (R Z1922 u97 97) u117 117),Z7083,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z3181,(R (R Z7779 u105 105) u122 122),Z3181,Z3181⟩,Z4941⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5242,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1219 32),Z6404,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2261 48),(R (R Z7265 u74 74) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3531⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5624,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R Z1516 u125 125),(R (R Z6704 u122 122) u123 123),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u48 Z2464 48),(R Z7431 u122 122),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3827⟩,⟨⟨Z667,Z5860,Z667,Z667⟩,⟨(R u96 Z1657 96),(R Z6826 u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7571 u105 105),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z4773⟩,⟨⟨Z1010,(R Z6184 u74 74),Z1010,Z1010⟩,⟨Z1988,(R Z7117 u125 125),Z1988,Z1988⟩,(R u112 (R u96 Z3300 96) 112),Z5006⟩⟩,⟨⟨⟨(R u70 Z276 70),Z5284,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u121 (R u89 Z1299 89) 121),Z6464,(R u121 (R u89 Z1299 89) 121),(R u121 (R u89 Z1299 89) 121)⟩,⟨Z2315,Z7301,Z2315,Z2315⟩,Z3644⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5702,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R Z6755 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2485 112),(R (R Z7471 u105 105) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3860⟩,⟨⟨Z740,Z5934,Z740,Z740⟩,⟨Z1809,(R Z6863 u105 105),Z1809,Z1809⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7612 u105 105),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4878⟩,⟨⟨Z1042,Z6261,Z1042,Z1042⟩,⟨(R u48 Z2039 48),(R Z7179 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3385,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5138,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1126,Z6316,Z1126,Z1126⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7208 u74 74) u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3445⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5376,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),(R Z6592 u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2376 112),Z7335,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3701⟩,⟨⟨Z591,Z5750,Z591,Z591⟩,⟨(R u96 Z1606 96),Z6781,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2680 u114 114),Z7506,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3884⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6028 u125 125),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1859 98),Z7055,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z3109,(R Z7667 u105 105),Z3109,Z3109⟩,Z4920⟩⟩,⟨⟨⟨Z161,Z5185,Z161,Z161⟩,⟨(R u119 Z1181 119),Z6365,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2224,(R (R Z7231 u74 74) u105 105),Z2224,Z2224⟩,Z3508⟩,⟨⟨Z351,Z5459,Z351,Z351⟩,⟨Z1475,(R Z6636 u105 105),Z1475,Z1475⟩,⟨(R u112 Z2430 112),(R Z7410 u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3769⟩,⟨⟨Z647,Z5815,Z647,Z647⟩,⟨(R u96 Z1645 96),Z6806,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2775,(R Z7545 u125 125),Z2775,Z2775⟩,Z4749⟩,⟨⟨Z967,Z6145,Z967,Z967⟩,⟨Z1932,Z7090,Z1932,Z1932⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7789 u123 123),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩,Z4958⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5258,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1235 96),Z6420,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2275 112),(R (R Z7271 u74 74) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3564⟩,⟨⟨Z472,Z5658,Z472,Z472⟩,⟨(R u32 Z1531 32),Z6733,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2472 112),Z7455,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3831⟩,⟨⟨Z671,Z5864,Z671,Z671⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6849 u105 105),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨Z2840,(R Z7577 u125 125),Z2840,Z2840⟩,Z4778⟩,⟨⟨Z1017,(R Z6212 u74 74),Z1017,Z1017⟩,⟨Z2007,(R Z7145 u105 105),Z2007,Z2007⟩,Z3318,Z5028⟩⟩,⟨⟨⟨(R u70 Z283 70),Z5298,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1327,Z6472,Z1327,Z1327⟩,⟨(R Z2343 u105 105),Z7307,(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3651⟩,⟨⟨Z544,Z5707,Z544,Z544⟩,⟨(R u32 Z1574 32),(R Z6759 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2645,(R Z7477 u123 123),Z2645,Z2645⟩,Z3866⟩,⟨⟨Z747,Z5960,Z747,Z747⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z6868 u105 105) u125 125),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z3009,(R (R Z7617 u105 105) u125 125),Z3009,Z3009⟩,Z4900⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z6270,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u48 Z2047 48),(R (R Z7186 u74 74) u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3393,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5143,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1131 70),Z6326,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2146,(R (R Z7213 u74 74) u123 123),Z2146,Z2146⟩,Z3452⟩,⟨⟨Z333,Z5394,Z333,Z333⟩,⟨(R u32 Z1432 32),(R Z6601 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2387 112),(R Z7341 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3726⟩,⟨⟨(R Z614 u74 74),Z5764,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1628 32),Z6787,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u49 Z2698 49),Z7531,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z4734⟩,⟨⟨Z894,(R Z6104 u74 74),Z894,Z894⟩,⟨Z1873,(R Z7067 u125 125),Z1873,Z1873⟩,⟨Z3121,(R Z7681 u125 125),Z3121,Z3121⟩,Z4924⟩⟩,⟨⟨⟨Z174,Z5193,Z174,Z174⟩,⟨(R u119 Z1190 119),(R Z6373 u105 105),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R Z2238 u105 105) u123 123),(R (R Z7236 u74 74) u123 123),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3519⟩,⟨⟨(R Z375 u6 6),Z5537,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1486,Z6656,Z1486,Z1486⟩,⟨(R u112 Z2434 112),(R Z7416 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3793⟩,⟨⟨Z652,Z5837,Z652,Z652⟩,⟨(R u96 Z1649 96),(R Z6815 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7551 u105 105) u125 125),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4758⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z6164 u123 123),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u98 Z1956 98),Z7098,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z3235 u55 55),(R (R Z7800 u105 105) u122 122),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z4970⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5263,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1242 96),Z6428,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z7276 u74 74) u105 105) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3596⟩,⟨⟨Z478,Z5679,Z478,Z478⟩,⟨(R u32 Z1535 32),Z6740,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2477 112),(R Z7461 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3848⟩,⟨⟨(R u70 Z705 70),Z5868,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1770,(R Z6854 u123 123),Z1770,Z1770⟩,⟨Z2866,(R Z7602 u122 122),Z2866,Z2866⟩,Z4784⟩,⟨⟨Z1025,(R (R Z6230 u74 74) u125 125),Z1025,Z1025⟩,⟨Z2018,(R Z7153 u105 105),Z2018,Z2018⟩,Z3331,Z5050⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5306,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u89 Z1338 89),(R Z6484 u122 122),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7313 u105 105),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3660⟩,⟨⟨Z551,Z5727,Z551,Z551⟩,⟨(R u32 Z1578 32),Z6764,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7487 u122 122) u125 125),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3871⟩,⟨⟨Z765,Z5974,Z765,Z765⟩,⟨Z1826,(R (R Z6883 u123 123) u125 125),Z1826,Z1826⟩,⟨(R (R Z3023 u51 51) u57 57),Z7652,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4906⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z6288 u123 123),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u112 Z2061 112),(R Z7190 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3399,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z5147,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1143,(R Z6338 u122 122),Z1143,Z1143⟩,⟨Z2189,(R Z7219 u74 74),Z2189,Z2189⟩,Z3460⟩,⟨⟨Z341,Z5411,Z341,Z341⟩,⟨(R u96 Z1446 96),Z6608,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2403 48),(R Z7376 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3759⟩,⟨⟨Z621,Z5778,Z621,Z621⟩,⟨(R u32 Z1633 32),Z6793,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2748,(R Z7536 u122 122),Z2748,Z2748⟩,Z4738⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6114,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7075 u105 105),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z3163,(R Z7769 u105 105),Z3163,Z3163⟩,Z4933⟩⟩,⟨⟨⟨Z184,Z5211,Z184,Z184⟩,⟨(R u32 Z1209 32),(R Z6398 u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2253 48),(R Z7259 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3525⟩,⟨⟨(R u70 Z380 70),Z5583,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1500,(R Z6680 u122 122),Z1500,Z1500⟩,⟨(R u48 Z2456 48),(R Z7422 u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3813⟩,⟨⟨Z658,Z5855,Z658,Z658⟩,⟨(R u96 Z1653 96),Z6821,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u119 Z2822 119),(R (R Z7565 u122 122) u125 125),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z4768⟩,⟨⟨Z992,(R Z6172 u74 74),Z992,Z992⟩,⟨(R u98 (R u70 Z1968 70) 98),Z7109,(R u98 (R u70 Z1968 70) 98),(R u98 (R u70 Z1968 70) 98)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7816 u122 122) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4980⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5267,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u89 Z1281 89),(R Z6448 u125 125),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2311,Z7294,Z2311,Z2311⟩,Z3617⟩,⟨⟨Z518,Z5694,Z518,Z518⟩,⟨(R u96 Z1549 96),(R Z6749 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2481 112),(R Z7466 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3856⟩,⟨⟨Z735,Z5872,Z735,Z735⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6858,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2959,Z7607,Z2959,Z2959⟩,Z4857⟩,⟨⟨Z1038,Z6245,Z1038,Z1038⟩,⟨Z2025,(R Z7173 u74 74),Z2025,Z2025⟩,Z3339,Z5058⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z5353,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1380,Z6569,Z1380,Z1380⟩,⟨(R u48 Z2352 48),Z7323,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3668⟩,⟨⟨Z562,Z5742,Z562,Z562⟩,⟨(R u32 Z1582 32),Z6770,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2671,(R Z7494 u105 105),Z2671,Z2671⟩,Z3876⟩,⟨⟨Z774,Z5983,Z774,Z774⟩,⟨(R u98 Z1845 98),(R Z7040 u74 74),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3077,(R Z7658 u123 123),Z3077,Z3077⟩,Z4911⟩,⟨⟨Z1102,Z6294,Z1102,Z1102⟩,⟨(R u112 Z2070 112),(R Z7196 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3424,Z5097⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22721 ok22721)
