import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s14966 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 91264028819464) (lf 90117) (lf 90117)) (lf 3959840795) (lf 16174915757) (lf 927828389891956766)) (node (node (lf 1187857) (lf 137448483930126) (lf 1187857) (lf 1187857)) (lf 614467) (lf 69827243729007) (lf 6346391615862070296604)) (node (node (lf 8117414157133615939724) (lf 16509747268) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1522266157846519874) (lf 3178789) (lf 9150566932148176764958)) (node (lf 1433647) (lf 6241820701) (lf 3539297) (lf 88520081833996))) (node (node (node (lf 40133852274697) (lf 78074720927756) (lf 40133852274697) (lf 40133852274697)) (lf 4094124077) (lf 139654084813006) (lf 1116988373153112110)) (node (node (lf 14228553884) (lf 91269800181786) (lf 14228553884) (lf 14228553884)) (lf 12175202411205714526218) (lf 2105593) (lf 7600842270470639566876)) (node (lf 8191210140627843104910) (lf 135804250415315) (lf 3277107) (lf 8043618181331607306286)) (node (lf 7583703057) (lf 8523604055) (lf 3506545) (lf 88521021095962))) (node (node (node (lf 1155085) (lf 97865930522636) (lf 1155085) (lf 1155085)) (lf 8523341879) (lf 2023543) (lf 1117009263874179139)) (node (node (lf 10330573028833030774806) (lf 557092) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 13758980237) (lf 3482023) (lf 8043708243428550230044)) (node (lf 1315079681447600132) (lf 14564384969) (lf 3162443) (lf 9150566947541339553850)) (node (lf 1482805) (lf 778321) (lf 3416479) (lf 11141390374))) (node (node (node (lf 918828892453732493) (lf 7748326143371455447054) (lf 918828892453732493) (lf 918828892453732493)) (lf 1564857) (lf 69827377979483) (lf 9371846788543219826704)) (node (node (lf 10404369013426501148682) (lf 130853024677926) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1712209) (lf 3277079) (lf 7379517371482252951582)) (node (lf 101166882300070) (lf 138003542139035) (lf 3277139) (lf 9372063002007264231514)) (node (lf 135801968418983) (lf 2105561) (lf 927820693310562320) (lf 17248927854)))) (node (node (node (node (lf 872488965) (lf 557064) (lf 872488965) (lf 872488965)) (lf 103916399648923) (lf 16980222125) (lf 1116979577060089886)) (node (node (lf 82209907429036952849055752) (lf 91269531746326) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11953832472922519257092) (lf 140204578889967) (lf 7600770212876601507868)) (node (node (lf 52228882915351) (lf 135253487173706) (lf 52228882915351) (lf 52228882915351)) (lf 14631485651) (lf 3162407) (lf 7379481348182792060968)) (node (lf 4228243471) (lf 14832853205) (lf 3260771) (lf 945844441829752844))) (node (node (node (lf 9740205152083120300036) (lf 693631310845132812) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 4094074909) (lf 139654017433774) (lf 927843783054745658)) (node (node (lf 47830836387863) (lf 1125984577425801242) (lf 47830836387863) (lf 47830836387863)) (lf 119860593524939) (lf 3195139) (lf 7379535384781250838556)) (node (lf 270365) (lf 135804116164759) (lf 3408193) (lf 9371846805035894243374)) (node (lf 11879686289) (lf 8523603999) (lf 3211639) (lf 945844442769276954))) (node (node (node (lf 42334217707533) (lf 111060070252556) (lf 42334217707533) (lf 42334217707533)) (lf 12819325103) (lf 1684412239320891446) (lf 6420169578360718196752)) (node (node (lf 14563877015) (lf 852004) (lf 14563877015) (lf 14563877015)) (lf 1695823) (lf 3211529) (lf 9150566931048665137180)) (node (lf 161631833489447) (lf 16711885013) (lf 3342667) (lf 8855365006862502707272)) (node (lf 103366442524850) (lf 1056849) (lf 3539325) (lf 141298385190950))) (node (node (node (lf 43433863553039) (lf 78073110495246) (lf 43433863553039) (lf 43433863553039)) (lf 1548473) (lf 1702429936701104218) (lf 6862891440528599253016)) (node (node (lf 102265185861787) (lf 945853783786160178) (lf 102265185861787) (lf 102265185861787)) (lf 5436448841) (lf 3490073) (lf 8043618172535514284062)) (node (lf 3959791627) (lf 138003407855819) (lf 3359063) (lf 17247830049)) (node (lf 3825655833) (lf 9445732885817342951584) (lf 783709902542848024) (lf 17247928424)))) (node (node (node (node (lf 4630618117) (lf 14093533192) (lf 4630618117) (lf 4630618117)) (lf 138001528610971) (lf 69826572574767) (lf 1116985074618228776)) (node (node (lf 936845490254913678) (lf 115458787917846) (lf 936845490254913678) (lf 936845490254913678)) (lf 12101532535098593321028) (lf 9445881518900173848766) (lf 9150296715071022415900)) (node (node (lf 86441664369572614550765582) (lf 16509747304) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12544200349672429731908) (lf 3162411) (lf 8043681228427855724584)) (node (lf 1071961176731410598) (lf 14832804045) (lf 3211625) (lf 1125988426924900364))) (node (node (node (lf 106507) (lf 747674506507878412) (lf 106507) (lf 106507)) (lf 12685107381) (lf 16175194289) (lf 927851479636181059)) (node (node (lf 10671562903) (lf 130852219371546) (lf 10671562903) (lf 10671562903)) (lf 1679437) (lf 3260675) (lf 8855274910680699322396)) (node (lf 1319069) (lf 1777753) (lf 3522881) (lf 9371864822732938641460)) (node (lf 32439284441139) (lf 14967070879) (lf 3309943) (lf 10805084196))) (node (node (node (lf 81000834017453136196747268) (lf 135249326424076) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 17114325175) (lf 140204310192311) (lf 6346391609265000529936)) (node (node (lf 50029859676187) (lf 16778215460) (lf 50029859676187) (lf 50029859676187)) (lf 12322920488879339945998) (lf 3211535) (lf 6862945487022662680606)) (node (lf 1384489) (lf 67626206978075) (lf 3539277) (lf 9372062992111659581512)) (node (lf 65424633258023) (lf 1827025) (lf 3473791) (lf 1056836))) (node (node (node (lf 9961593105863934074890) (lf 7453286324582622838798) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 1515697) (lf 140204578660539) (lf 8043492068447412797464)) (node (node (lf 119859250970779) (lf 11946229810) (lf 119859250970779) (lf 119859250970779)) (lf 7583965201) (lf 3293467) (lf 9371783745845017919518)) (node (lf 163830319906826) (lf 9224371956933029675210) (lf 3539291) (lf 10804822024)) (node (lf 16711622839) (lf 62129453998121) (lf 711654507528044572) (lf 945833992576417800)))) (node (node (node (node (lf 1368215) (lf 16509747208) (lf 1368215) (lf 1368215)) (lf 1126004373065261210) (lf 140203907735759) (lf 927837185984978990)) (node (node (lf 14295670941) (lf 135249997512726) (lf 14295670941) (lf 14295670941)) (lf 14497218761) (lf 1056889) (lf 7379454319987958022172)) (node (node (lf 122606218076303) (lf 16778215540) (lf 122606218076303) (lf 122606218076303)) (lf 1761367) (lf 3309867) (lf 9372026945722454507560)) (node (lf 3288702993) (lf 6376087631) (lf 3285391) (lf 909815644944941070))) (node (node (node (lf 5033287691) (lf 747674508521160716) (lf 5033287691) (lf 5033287691)) (lf 12685058205) (lf 66528305913909) (lf 1144026463994478659)) (node (node (lf 14429708439) (lf 91264028819492) (lf 14429708439) (lf 14429708439)) (lf 14027432139) (lf 3326211) (lf 8043681221830785957916)) (node (lf 29140078338053) (lf 5973385241) (lf 3293509) (lf 8043681238323460374586)) (node (lf 102816619602099) (lf 17114587343) (lf 3244411) (lf 2105380))) (node (node (node (lf 94568470151309) (lf 5682272792713718054926) (lf 94568470151309) (lf 94568470151309)) (lf 499761) (lf 66528440393833) (lf 6420241635954756255760)) (node (node (lf 50031738740763) (lf 1071947978161815590) (lf 50031738740763) (lf 50031738740763)) (lf 131405532717199) (lf 3440913) (lf 7379481342685233922078)) (node (lf 57727112224777) (lf 67626072694811) (lf 3490127) (lf 9372062994310682837068)) (node (lf 135802102669491) (lf 1810641) (lf 711647910458277904) (lf 137449758998596))) (node (node (node (lf 13892722831) (lf 115458251046926) (lf 13892722831) (lf 13892722831)) (lf 2105521) (lf 2072701) (lf 9371846792941266337816)) (node (node (lf 10478164998020239958042) (lf 14093533252) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 14027432081) (lf 3490077) (lf 9371846796239801221150)) (node (lf 3020201997) (lf 8389369947) (lf 3440993) (lf 141303216979976)) (node (lf 1531963) (lf 2072817) (lf 783713201077731358) (lf 91262015537160))))) (node (node (node (node (node (lf 548869) (lf 11140382728) (lf 548869) (lf 548869)) (lf 8254873651) (lf 2072781) (lf 954849988058832926)) (node (node (lf 9346855575561) (lf 7748542316153569624078) (lf 9346855575561) (lf 9346855575561)) (lf 680003) (lf 115457138711704186634616894) (lf 6862900449926877265948)) (node (node (lf 1302559) (lf 16778215492) (lf 1302559) (lf 1302559)) (lf 119861130461395) (lf 3227941) (lf 9298140884738121613342)) (node (lf 3288719375) (lf 8389369933) (lf 3162467) (lf 10805673996))) (node (node (node (lf 40134926082057) (lf 7748272099076415275020) (lf 40134926082057) (lf 40134926082057)) (lf 4094124061) (lf 139654084812974) (lf 837769590745808950)) (node (node (lf 116560313417880) (lf 801725400631099418) (lf 116560313417880) (lf 116560313417880)) (lf 12175256454401242972170) (lf 2105585) (lf 8043564128240474112028)) (node (lf 8191210140627843072142) (lf 119311441748119) (lf 3309875) (lf 7600959373956556062766)) (node (lf 11879702701) (lf 6376054815) (lf 3539313) (lf 88521021358106))) (node (node (node (lf 24740152582149) (lf 9395798028) (lf 24740152582149) (lf 24740152582149)) (lf 4228243487) (lf 69827109511255) (lf 1144030862041055299)) (node (node (lf 84628054252200188107210760) (lf 6979878948) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14027432077) (lf 3514795) (lf 8043735265026314502172)) (node (lf 1368103) (lf 16711885015) (lf 3195211) (lf 9298140900131284402234)) (node (lf 64324987412517) (lf 761945) (lf 3441021) (lf 17248337958))) (node (node (node (lf 1171471) (lf 693632415725469710) (lf 1171471) (lf 1171471)) (lf 1564849) (lf 69827377979451) (lf 9371864802941729341456)) (node (node (lf 120407194837147) (lf 11141021734) (lf 120407194837147) (lf 120407194837147)) (lf 5436465225) (lf 3408153) (lf 8043600158137004769310)) (node (lf 12349472937) (lf 122610245066955) (lf 3293523) (lf 9372063014101892137072)) (node (lf 135801968418967) (lf 1777825) (lf 963849490866397200) (lf 2105460)))) (node (node (node (node (lf 2483101701) (lf 115454224400392) (lf 2483101701) (lf 2483101701)) (lf 138001394393243) (lf 138554572898476) (lf 1144001175226966046)) (node (node (lf 97316511015053) (lf 10066886678) (lf 97316511015053) (lf 97316511015053)) (lf 11953868501719538221060) (lf 140204310388927) (lf 7895918118056491204636)) (node (node (lf 52228882915343) (lf 137452510462026) (lf 52228882915343) (lf 52228882915343)) (lf 1744981) (lf 3211559) (lf 8855220874082240544808)) (node (lf 7449468943) (lf 14832853197) (lf 3309923) (lf 1157540562351046668))) (node (node (node (lf 9740205152083657170948) (lf 84671790792716) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 4094009373) (lf 13577380161132323012656) (lf 963872580610580538)) (node (node (lf 47832447000599) (lf 111061009776666) (lf 47832447000599) (lf 47832447000599)) (lf 13826097355) (lf 3219847) (lf 7527109337371195686940)) (node (lf 270361) (lf 999917878962176150) (lf 3440961) (lf 9150666020136072118318)) (node (lf 11879653521) (lf 14967070935) (lf 3228023) (lf 88521021653018))) (node (node (node (lf 42334217805837) (lf 115458116829196) (lf 42334217805837) (lf 42334217805837)) (lf 12819325087) (lf 1684415537855774774) (lf 6862891436130552741904)) (node (node (lf 972878685320454294) (lf 15972810788) (lf 972878685320454294) (lf 972878685320454294)) (lf 61028197556239) (lf 3178765) (lf 9298140883638609985564)) (node (lf 161631833538599) (lf 14564368537) (lf 3391821) (lf 9371873840927309676616)) (node (lf 1499191) (lf 106390194915959185433296928) (lf 3359103) (lf 11946696754))) (node (node (node (lf 43433863667727) (lf 747675608032788494) (lf 43433863667727) (lf 43433863667727)) (lf 1548465) (lf 1702429936701104186) (lf 8043483061248158040088)) (node (node (lf 119857371906203) (lf 1125997771565334578) (lf 119857371906203) (lf 119857371906203)) (lf 5436448785) (lf 3522841) (lf 8855274911780210950174)) (node (lf 3959808011) (lf 120410684874907) (lf 3424599) (lf 17247928353)) (node (lf 8120639513) (lf 2900034) (lf 927825091357073432) (lf 76970377445384)))) (node (node (node (node (lf 4630814725) (lf 851976) (lf 4630814725) (lf 4630814725)) (lf 138001260109979) (lf 62129856700463) (lf 927836086473351212)) (node (node (lf 936845490254913676) (lf 10067181590) (lf 936845490254913676) (lf 936845490254913676)) (lf 12101460473106039078920) (lf 2105473) (lf 9297870667660967264284)) (node (node (lf 87421577519247) (lf 16778215528) (lf 87421577519247) (lf 87421577519247)) (lf 14564368595) (lf 3195179) (lf 8855337967672552390696)) (node (lf 1071961176731410574) (lf 16980353237) (lf 3309929) (lf 725164211931660302))) (node (node (node (lf 5033271307) (lf 76970377641996) (lf 5033271307) (lf 5033271307)) (lf 12685107373) (lf 1153054011731607728) (lf 1080973869248479299)) (node (node (lf 12282175639) (lf 10335715354) (lf 12282175639) (lf 12282175639)) (lf 42336231399437) (lf 3285391) (lf 9150422815860589019164)) (node (lf 1319065) (lf 5973401673) (lf 3547567) (lf 9372062981116543303732)) (node (lf 168228903354419) (lf 14967038159) (lf 3449251) (lf 294945))) (node (node (node (lf 112710479126669) (lf 137448349712396) (lf 112710479126669) (lf 112710479126669)) (lf 12819226783) (lf 139654621749430) (lf 6862900443329807499280)) (node (node (lf 50031738724379) (lf 97867675353126) (lf 50031738724379) (lf 50031738724379)) (lf 131405666967755) (lf 3244303) (lf 7379454321087469649950)) (node (lf 22542605918217) (lf 52232909840411) (lf 3359055) (lf 9371873843126332932172)) (node (lf 65424633258007) (lf 2105567) (lf 3506559) (lf 2105412))) (node (node (node (lf 9961593105864873598986) (lf 9530015758) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1515681) (lf 1144052860663316666) (lf 7379517368183718068248)) (node (node (lf 1286173) (lf 130853829984306) (lf 1286173) (lf 1286173)) (lf 14027448525) (lf 3391773) (lf 7600959365160463040542)) (node (lf 163831125213194) (lf 8191345281055680184474) (lf 3318163) (lf 1318920)) (node (lf 12416622745) (lf 66527500509225) (lf 837755297094647836) (lf 78072305008648)))) (node (node (node (node (lf 11141300366) (lf 16778215432) (lf 11141300366) (lf 11141300366)) (lf 1126003273486450842) (lf 140203907735727) (lf 963865983540813870)) (node (node (lf 12080873624) (lf 137449020801046) (lf 12080873624) (lf 12080873624)) (lf 14497218761) (lf 1056881) (lf 6862963500321660567580)) (node (node (lf 7010483411371519295630) (lf 137455463252086) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 65426781003799) (lf 3326251) (lf 9372062974519473537064)) (node (lf 7583703085) (lf 8523604059) (lf 3408241) (lf 945844441963970574))) (node (node (node (lf 221195) (lf 91268860657676) (lf 221195) (lf 221195)) (lf 4228341791) (lf 68727329169461) (lf 963883575726948419)) (node (node (lf 118209782210711) (lf 11140382756) (lf 118209782210711) (lf 118209782210711)) (lf 114912724082829) (lf 3350935) (lf 9371846795140289593372)) (node (lf 1315079681447624741) (lf 5973286937) (lf 3342661) (lf 8043699252721969889338)) (node (lf 12215287987) (lf 14966972575) (lf 3277179) (lf 10805379108))) (node (node (node (lf 112160656195725) (lf 82472901722126) (lf 112160656195725) (lf 112160656195725)) (lf 466993) (lf 1153058410315055288) (lf 7600833256674315042832)) (node (node (lf 50031738707979) (lf 111061815083046) (lf 50031738707979) (lf 50031738707979)) (lf 999913480378728590) (lf 3457297) (lf 8043564129339985739806)) (node (lf 101166882300070) (lf 67626072629275) (lf 3162451) (lf 9372081008709192351820)) (node (lf 135802102669479) (lf 2105565) (lf 783705504496336912) (lf 13557309514))) (node (node (node (lf 13892837519) (lf 9530310670) (lf 13892837519) (lf 13892837519)) (lf 2105505) (lf 14020102025499227422780) (lf 9371864807339775852568)) (node (node (lf 10478164998020239958028) (lf 852036) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 16174948497) (lf 3522845) (lf 8043699237328807100446)) (node (lf 11879686285) (lf 6241869853) (lf 3473761) (lf 17247928328)) (node (lf 67624059232283) (lf 1974445) (lf 837756396606275614) (lf 4563697672))))) (node (node (node (node (node (lf 548875) (lf 11945787400) (lf 548875) (lf 548875)) (lf 67623924949019) (lf 2072749) (lf 963857187447791646)) (node (node (lf 82209907429036952849072140) (lf 909805197839646734) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 46734412161093) (lf 115457138711704186097745982) (lf 7379409283991684235292)) (node (node (lf 17044242358287) (lf 13556842570) (lf 17044242358287) (lf 17044242358287)) (lf 14363033811) (lf 3309861) (lf 9371927861033094037534)) (node (lf 3154436111) (lf 6241755165) (lf 3195235) (lf 17248124940))) (node (node (node (lf 9740061028098951421956) (lf 5682272791614206427148) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8389107771) (lf 131957436039342) (lf 1144014369366499382)) (node (node (lf 1237015) (lf 97866870046746) (lf 1237015) (lf 1237015)) (lf 12175256455500754599946) (lf 3162371) (lf 6863008536317934354460)) (node (lf 1318945) (lf 135804653068499) (lf 3326259) (lf 8855337970971087274030)) (node (lf 11879702673) (lf 8523604047) (lf 3178869) (lf 141297579491354))) (node (node (node (lf 24740957921293) (lf 945832893065232396) (lf 24740957921293) (lf 24740957921293)) (lf 8523341871) (lf 69827109511223) (lf 1117024657037197379)) (node (node (lf 10330573028833030774792) (lf 13556596772) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 14832738445) (lf 3547567) (lf 8043744272225569259548)) (node (lf 1324087980348211239) (lf 14564384921) (lf 3244363) (lf 9371927876426256826426)) (node (lf 12416622771) (lf 761937) (lf 3473789) (lf 91270270484518))) (node (node (node (lf 25840603766799) (lf 9529753614) (lf 25840603766799) (lf 25840603766799)) (lf 1564833) (lf 68727731871803) (lf 9372062961325334003728)) (node (node (lf 120409073885339) (lf 137450094542886) (lf 120409073885339) (lf 120409073885339)) (lf 7583965263) (lf 3424537) (lf 7527109338470707314718)) (node (lf 3959808045) (lf 122610245066907) (lf 3342675) (lf 9372081028500401651824)) (node (lf 135802505322663) (lf 2105553) (lf 981863889644314640) (lf 16510099574)))) (node (node (node (node (lf 4630585349) (lf 6979878920) (lf 4630585349) (lf 4630585349)) (lf 105015911276699) (lf 1957999) (lf 900812289283219496)) (node (node (lf 114908697059469) (lf 945838390623371286) (lf 114908697059469) (lf 114908697059469)) (lf 11953868503918561476612) (lf 9445881521099734106334) (lf 8043492070646436053020)) (node (node (lf 52231030431771) (lf 137453047332946) (lf 52231030431771) (lf 52231030431771)) (lf 64327135158341) (lf 3309863) (lf 9150368779262130241576)) (node (lf 131403519221927) (lf 16980353243) (lf 3342691) (lf 88520082128908))) (node (node (node (lf 1006739467) (lf 7748326142271943819276) (lf 1006739467) (lf 1006739467)) (lf 8389107757) (lf 13577380161131920359472) (lf 1116994970222878778)) (node (node (lf 47832447049751) (lf 115459056353306) (lf 47832447049751) (lf 47832447049751)) (lf 14631403723) (lf 3227907) (lf 7600896313666168111132)) (node (lf 270353) (lf 9076798002144061571222) (lf 3473729) (lf 8043618184630142189620)) (node (lf 16174686353) (lf 14967070927) (lf 3252619) (lf 1125988427864424474))) (node (node (node (lf 81000833945388945089052676) (lf 9396092940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 17114325179) (lf 140204444672183) (lf 7600761199080276983824)) (node (node (lf 1269787) (lf 950308) (lf 1269787) (lf 1269787)) (lf 12322920488879407095882) (lf 3244301) (lf 9371927859933582409756)) (node (lf 11745435815) (lf 16711884953) (lf 3440973) (lf 9371900862525073948744)) (node (lf 31339772796951) (lf 1827037) (lf 3383707) (lf 557089))) (node (node (node (lf 9961448981879765196810) (lf 91268994875406) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 1548449) (lf 1702428837122097210) (lf 6862900447727854010392)) (node (node (lf 981886983952629915) (lf 111062620389426) (lf 981886983952629915) (lf 981886983952629915)) (lf 7583965257) (lf 3244315) (lf 9150422816960100646942)) (node (lf 1342104577880981514) (lf 138003407855771) (lf 3473751) (lf 88520081375240)) (node (lf 12416639157) (lf 66528037642313) (lf 1116976278525206552) (lf 9395339272)))) (node (node (node (node (lf 1237135) (lf 15972810760) (lf 1237135) (lf 1237135)) (lf 1126004373065261234) (lf 69826438094895) (lf 837765192699297838)) (node (node (lf 12147990681) (lf 130851950936086) (lf 12147990681) (lf 12147990681)) (lf 14497218761) (lf 1056895) (lf 9371657643955939688476)) (node (node (lf 105014032031895) (lf 135255903092846) (lf 105014032031895) (lf 105014032031895)) (lf 14832804051) (lf 3244331) (lf 9371846801737359360040)) (node (lf 3288719405) (lf 14832738461) (lf 3211631) (lf 10805690382))) (node (node (node (lf 1812062219) (lf 9395535884) (lf 1812062219) (lf 1812062219)) (lf 12685107357) (lf 68727597867093) (lf 1117002666804314179)) (node (node (lf 14429659287) (lf 135250265948186) (lf 14429659287) (lf 14429659287)) (lf 12249052440094493458500) (lf 3293443) (lf 9297996768450533867548)) (node (lf 1319057) (lf 5973401625) (lf 3178821) (lf 8043618185729653817398)) (node (lf 168229171789875) (lf 17114587351) (lf 3187075) (lf 1318948))) (node (node (node (lf 112711552868493) (lf 909804097522712588) (lf 112711552868493) (lf 112711552868493)) (lf 17114325151) (lf 136356019486902) (lf 8043492064049366286352)) (node (node (lf 32437673615371) (lf 11140628518) (lf 32437673615371) (lf 32437673615371)) (lf 114912858300559) (lf 3293455) (lf 6862963501421172195358)) (node (lf 57727112241189) (lf 67626072694859) (lf 3440975) (lf 9371900864724097204300)) (node (lf 65424633159703) (lf 1826977) (lf 3539327) (lf 10805477444))) (node (node (node (lf 10671497359) (lf 1071934784022282254) (lf 10671497359) (lf 10671497359)) (lf 2105529) (lf 138555311210682) (lf 8043618169236979400728)) (node (node (lf 33537051025421) (lf 909824988243640370) (lf 33537051025421) (lf 33537051025421)) (lf 14027448465) (lf 3440925) (lf 7896107270340352737310)) (node (lf 163831125229578) (lf 9224371956933029675162) (lf 3375457) (lf 2105352)) (node (lf 16711622837) (lf 1621357445551554600) (lf 927827290380328988) (lf 10066509832)))) (node (node (node (node (lf 13745036271621) (lf 7785480200) (lf 13745036271621) (lf 13745036271621)) (lf 1126004372998078618) (lf 132507191861423) (lf 981880382318731310)) (node (node (lf 14228357272) (lf 84666959036442) (lf 14228357272) (lf 14228357272)) (lf 1663051) (lf 2105599) (lf 8043555121041219354652)) (node (lf 8191075032088930599054) (lf 12617996333166656897046) (lf 3195187) (lf 8043618180232095678508)) (node (lf 3288670225) (lf 6376087583) (lf 3457393) (lf 141296774578190))) (node (node (node (lf 5033385995) (lf 7453232280287582666764) (lf 5033385995) (lf 5033385995)) (lf 8523341883) (lf 1675405039931916340) (lf 1117005965339246659)) (node (node (lf 963870386419859607) (lf 945847186716147748) (lf 963870386419859607) (lf 963870386419859607)) (lf 14832738507) (lf 3416479) (lf 8043699236229295472668)) (node (lf 1315075283132653572) (lf 8120901657) (lf 3424585) (lf 8043708259921224646714)) (node (lf 12483723443) (lf 17114587295) (lf 3342715) (lf 17247928356))) (node (node (node (lf 112161729937549) (lf 693632410356760590) (lf 112161729937549) (lf 112161729937549)) (lf 96718788214909369626001440) (lf 140754200232120) (lf 7379481334988652527632)) (node (node (lf 10404368998033204142090) (lf 115459861659686) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 8781650092566125297806) (lf 3490065) (lf 9371729702649489375262)) (node (lf 11812544678) (lf 104575551798932480008470554) (lf 3195219) (lf 9372062995410194464846)) (node (lf 105015642841255) (lf 1810593) (lf 837748700024881168) (lf 1319016))) (node (node (node (lf 13892968591) (lf 9530408974) (lf 13892968591) (lf 13892968591)) (lf 9445588753034933305504) (lf 1153060609606779068) (lf 9372026936926361485336)) (node (node (lf 10537361549) (lf 15972810820) (lf 10537361549) (lf 10537361549)) (lf 1522263958689046594) (lf 3359007) (lf 8043744273325080887326)) (node (lf 12684992653) (lf 6241820749) (lf 3490145) (lf 725164211797442572)) (node (lf 4228341787) (lf 16980517069) (lf 900806791725080606) (lf 294920))))) (node (node (node (node (node (lf 141841429250052) (lf 97863514603528) (lf 141841429250052) (lf 141841429250052)) (lf 8254873627) (lf 1679533) (lf 1080950779504255006)) (node (node (lf 82209907429036952849072136) (lf 10066624534) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97926090784102505085681668) (lf 115457138711701987074490430) (lf 7526983236581629083676)) (node (node (lf 34636696870935) (lf 13556940874) (lf 34636696870935) (lf 34636696870935)) (lf 14631469267) (lf 3326245) (lf 9372062969021915398174)) (node (lf 7449468967) (lf 8389369885) (lf 3228003) (lf 909815644810723340))) (node (node (node (lf 9740205143287027277828) (lf 82472767504396) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 4094074925) (lf 1144046262788145326) (lf 918836583665786938)) (node (node (lf 30238650343447) (lf 10335322138) (lf 30238650343447) (lf 30238650343447)) (lf 120410416455883) (lf 3187075) (lf 8043600157037493141532)) (node (lf 270367) (lf 122609976631447) (lf 3350935) (lf 9150485876150976970798)) (node (lf 11879686313) (lf 6375989279) (lf 3309941) (lf 10805788698))) (node (node (node (lf 42333143965709) (lf 76972793823244) (lf 42333143965709) (lf 42333143965709)) (lf 8523341855) (lf 69826975031351) (lf 5829873768000938803216)) (node (node (lf 12416393367) (lf 14093533220) (lf 12416393367) (lf 12416393367)) (lf 990906280989769868) (lf 3178761) (lf 8855419025868775440412)) (node (lf 161631296618535) (lf 14564368585) (lf 3293515) (lf 9372062984415078187066)) (node (lf 12685058227) (lf 1056857) (lf 3506557) (lf 1157555957258895398))) (node (node (node (lf 43432789811215) (lf 945833992576598030) (lf 43432789811215) (lf 43432789811215)) (lf 2105535) (lf 69827243499579) (lf 5829873772398985314328)) (node (node (lf 120409073901723) (lf 11945934898) (lf 120409073901723) (lf 120409073901723)) (lf 5436465169) (lf 3473689) (lf 7600896314765679738910)) (node (lf 3154485259) (lf 138003676356763) (lf 3424597) (lf 88520082333708)) (node (lf 9076653869361651925142) (lf 1712289) (lf 711652308504789016) (lf 141303216980072)))) (node (node (node (node (lf 2483134469) (lf 13556596744) (lf 2483134469) (lf 2483134469)) (lf 138001528610995) (lf 69826572574799) (lf 1080956277062393896)) (node (node (lf 7674638256168252850316) (lf 111060741341206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 57729259970569) (lf 9445881521099197104318) (lf 8855148809891132719132)) (node (node (lf 86441664369572614550798350) (lf 950376) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 102762974726248130400632900) (lf 3326247) (lf 8043618178033072422952)) (node (lf 855780697969049742) (lf 14832853149) (lf 3178857) (lf 88520082227212))) (node (node (node (lf 1812045835) (lf 693631315408535564) (lf 1812045835) (lf 1812045835)) (lf 8389107741) (lf 16175194321) (lf 1144016568389754938)) (node (node (lf 1252047979033116695) (lf 10335617050) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 14631420107) (lf 3252619) (lf 8043618171436002656284)) (node (lf 1319071) (lf 1108007568621101206) (lf 3506497) (lf 9371846808334429126708)) (node (lf 1466419) (lf 17114587355) (lf 3277175) (lf 91270269943844))) (node (node (node (lf 81000834017446539126980612) (lf 9396191244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12819292319) (lf 136905775308983) (lf 8043483056850111528976)) (node (node (lf 32437673631771) (lf 16509747236) (lf 32437673631771) (lf 32437673631771)) (lf 12322848423588720623630) (lf 3293453) (lf 9372062967922403770396)) (node (lf 100067236446375) (lf 1794139) (lf 3457357) (lf 9372026963314640552008)) (node (lf 30239992635415) (lf 1827033) (lf 3441023) (lf 1318980))) (node (node (node (lf 9961593097067841052682) (lf 97866064740366) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 2105533) (lf 1702429936633724986) (lf 7379409281792660979736)) (node (node (lf 119859250954395) (lf 115460666966066) (lf 119859250954395) (lf 119859250954395)) (lf 5436416017) (lf 3277083) (lf 9297996769550045495326)) (node (lf 163831125229612) (lf 138003407790235) (lf 3539287) (lf 88521021014024)) (node (lf 12416639129) (lf 66528037642281) (lf 1143997876692082712) (lf 9529573384)))) (node (node (node (node (lf 1368207) (lf 950280) (lf 1368207) (lf 1368207)) (lf 9224227824150620029082) (lf 1648386740299874350) (lf 900815587818102830)) (node (node (lf 14295670937) (lf 10067279894) (lf 14295670937) (lf 14295670937)) (lf 14497218761) (lf 1056893) (lf 6862945485923151052828)) (node (node (lf 122606218076311) (lf 137454926381166) (lf 122606218076311) (lf 122606218076311)) (lf 120960776315090) (lf 3260715) (lf 9371864816135868874792)) (node (lf 3288719377) (lf 6376087639) (lf 3260783) (lf 17248141326))) (node (node (node (lf 122891) (lf 76972793561100) (lf 122891) (lf 122891)) (lf 12685058221) (lf 68727597867061) (lf 1144024264971190339)) (node (node (lf 12282224791) (lf 137449289236506) (lf 12282224791) (lf 12282224791)) (lf 12249052440094493458444) (lf 3318163) (lf 9371783744745506291740)) (node (lf 29140078370853) (lf 5973385289) (lf 3227973) (lf 7896107283534492270646)) (node (lf 168229171806259) (lf 14967038111) (lf 3219847) (lf 1056804))) (node (node (node (lf 112711552966797) (lf 945832894541742092) (lf 112711552966797) (lf 112711552966797)) (lf 499769) (lf 139654554370230) (lf 7379454313390888255504)) (node (node (lf 50029859659787) (lf 91266444984358) (lf 50029859659787) (lf 50029859659787)) (lf 131406606491851) (lf 3375377) (lf 8043555122140730982430)) (node (lf 57727112241161) (lf 50033349713947) (lf 3457359) (lf 9372026965513663807564)) (node (lf 101717107957927) (lf 1810649) (lf 702640711203520528) (lf 17247928388))) (node (node (node (lf 11745239183) (lf 111060204470286) (lf 11745239183) (lf 11745239183)) (lf 1450145) (lf 139654822838458) (lf 7896107267041817853976)) (node (node (lf 51129237069837) (lf 13556596804) (lf 51129237069837) (lf 51129237069837)) (lf 14027432137) (lf 3473693) (lf 8043681222930297585694)) (node (lf 1417261) (lf 6241869901) (lf 3408225) (lf 17247830024)) (node (lf 16711622809) (lf 1621361843598065704) (lf 981870486714081308) (lf 10334978056)))) (node (node (node (node (lf 22541666230281) (lf 639588115316588556) (lf 22541666230281) (lf 22541666230281)) (lf 1548349) (lf 140203773255855) (lf 1080959575597277230)) (node (node (lf 14228553880) (lf 10335059994) (lf 14228553880) (lf 14228553880)) (lf 50033081294923) (lf 2105597) (lf 9297933718055750565916)) (node (lf 8191210140627843104918) (lf 12618104422856248672278) (lf 3227955) (lf 9372062976718496792620)) (node (lf 7583703081) (lf 6376054863) (lf 3482023) (lf 10805755926))) (node (node (node (lf 614411) (lf 7748380185467472363532) (lf 614411) (lf 614411)) (lf 4228309023) (lf 1675407238955171892) (lf 1144027563506122819)) (node (node (lf 1253401) (lf 11945787428) (lf 1253401) (lf 1253401)) (lf 121509793849485) (lf 3449251) (lf 9371864809538799108124)) (node (lf 1315079681179164676) (lf 14564384981) (lf 3457353) (lf 8855419042361449857082)) (node (lf 12483739827) (lf 778333) (lf 3375485) (lf 137449758998564))) (node (node (node (lf 112161730035853) (lf 84671925010446) (lf 112161730035853) (lf 112161730035853)) (lf 1564861) (lf 2056315) (lf 8043618164838932889616)) (node (node (lf 10404369013426366930954) (lf 11140923430) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1071978771065200782) (lf 3522833) (lf 6863008537417445982238)) (node (lf 12349415590) (lf 121510733439179) (lf 3227987) (lf 9372062999808240975958)) (node (lf 100617327796375) (lf 1777873) (lf 900799095143686160) (lf 2105448))) (node (node (node (lf 927837191354318991) (lf 135249460641806) (lf 927837191354318991) (lf 927837191354318991)) (lf 565315) (lf 2089087) (lf 9372062965723380514840)) (node (node (lf 14832345229) (lf 950340) (lf 14832345229) (lf 14832345229)) (lf 1522266157712302146) (lf 3490079) (lf 8855419026968287068190)) (node (lf 103365905588364) (lf 8389369941) (lf 3514795) (lf 88520081571852)) (node (lf 67624193450011) (lf 16980517037) (lf 918821190502998046) (lf 6979616776))))))
set_option maxRecDepth 524288 in
private def p14966 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2632049c4e50b661362011c49d0946127c011876480ef15fc274402387c20f9414b80230946128424e827b04f2015c3a787510e9a038c3b487e9086e1cbc04c80970d7619e40f580e50e2a067c04a866101260244020852900ea01dc37c82430e51039613c827502c5038e1f0849d07ca0a5c02b84a10ea209e413a816301c5015e38b87d28047015c0118435094612741f283e107a609ec13c827504ce0a5c048877b0fd21e743eb828f01c619840b0814d003225fc09186d881c7128c24e80e307da1afa071c4a3093a19f43a7409587de13ca02bc023086a09e413a826f04ce005400b897d07c20f9414b849d04f209d40b086630ef61f243de867b02a61c52011c15b06fe0c2c25184a1093a1d8c2e680950cfe0ce404e82e501c60104160805700a603f438f86650336008c250849d09260f941e9827b13060b6c383875d074e019c1e5808505da15ea071c2e50942127424983e507b609ec13c826f058e04040668023072e023c157875d0cca038c07287070e8e0e9c033823b0796043c27e8574872f127425084a30ec6124c1f283d304f6099c1538761087619940d082df081a10ac2ce84c10af60f2c1cb839d0ebe1c1c05c81228047005c4c7802288770f9413d827908750b9624e84a109461d8c1f2827b04f20b9417887190eba1994160843b80f2023a19bc3cb01f313942d98578812b1734250849d02b60dfc04a86cf045e03e43f142ed8982136a07cc4a1093a1b3c251876309260f941f0827904ea09bc13384c50e0e0a5c4be8751016a0cdc176875f074615f4020843b01f113161f082750e3510ee1f283db058e128424e81030e6203ac153875c81f30f941ed82c7053a128424e843b0e0e1cc43ae82a70ec203441ce87a501f20c3427d835d098a15c2398c4a1093a0f9413d827904ea09bc133809312fa199400a80670f2d10ee1e9827b04ce02c408f40958942127404a873308761f8a2e6c4a1093a04a409586cf0cfe02543b5843b0e6513f62e684fc8e3702c40654719893a1284251876307ca0f4c17282f10eba199403c82da82b71c6c0ad849d07ca0f8413c8275052a1c6421a87d70fd20a141f781630e291c6638c87d28e37056c25184a1093a0f941f08763086a1f5c14282970e9d1c66250849d07ca0f8414282950ea112f606284bd01f516a62db85a8896312c400347178eea0a3c3ef46bf87e61c6233ec3ef0e2919e61f283e10536128c250849d0cfa19fc33c867b87da1f7a011c4a107c20f9414b849d0ea219fc38d80230ee9198e25184a1093a1d8c33e87190e9e0fcc01187768b07261c09f44df898a137a279c01f0eed064613c82670322005c0c944e38b060faa0adc15b093e128c4c8840a897b13cc2e084e282b7128424e8759093e1d6c25187570cc610dc398815b097a0fbc38b46638946128424e87590eae09e413a81630e2e0fbc3f4459b8982167225ec49f0946010424e84a10eb21d6c3ab849307ca09ec13c84350eaa026404b86bf0cf604a41c3822f01f60cf40f584f3097a138c2cd80c502b61c5c0cf801f085a198c172809100f21d4a0adc49d093e1d6c2508759086a1d5413a84a3081602641f2827b04f2056c02d80170121264613c826f02fd14fe2cf853e931f09e413a8160931b022425fc4d9097e1394062498b83420bc421649898a76141c0a0496392c605224c3c5050a7315cc29c4933869e0c6418444eb898a13aa34fc015019514d61f585350b0f16d42c14515842606fa263c21301d112be2da84c6834f145425785871265056e0d3815a845b08b411282210d3d08b634d822d0d69261617b82968afb15f407d497f87a612744bf498384ce0f4c090498182620e3c1d683e892430fac49081708de70a9c16d46d98de601a403386d88de71bcc032872292ff108c16f45cb898a16022bec3cb09e617042bb44c3898615f41e544ed8b9a172a107c5ad09d9077610781dd037d25f609980cb07c209f208dc12f023525ee0f7809a92eb026c4ba80a092f313bc4bbc5990a2d25d61a580cb8266032a4b9c249043125c6097824b0235134626885b70a8514a6117852892df16b42694487892a0e84243496d8912115a1d2c495074a121a4b5c495090d14a624b838704ba03ec29485c109e525a612e859d0b3e14b22dcc5ad0b7115a62e685688aa717342a94939927224ea4b3c50b028d16162c283ea89c3166427044ad895a001a4b2c037030a05d24b1c94d0a1112ee25d851a92c3146425bc007096b12dc25a450f8976143a4afc5b709a112ae255814a8a8b16b42a2495d851a129e29a84a7094b1294003495b80260502283c4bb0a0d2566491816e85ff0a0c17f4957926a156a496c007125a05022b1c5730ac515862cc85608a170fac28585b70b09255617f84b38ac212cc2c449538ac615cc291495182aa05224a7c1d112870fac4a181b68957142c255851d036d16262c483ea929b16d4280494b928e25264a183ea928f070c0da44cb8b6a132a49bc281126d25161f581b5128716244a0c5990a4124fe0038545127b16b4256493b850200fc1514927924e0a9249cc5190a8f15cc2a349378546249e4938544926b16d429a493385020faa498c13f125f001c496c5010b6a1292495c3eb124205d2494c5ad0a29249e25789258b0e0faa491c3eb124314542d68586923f144c48ec5b70a15) (q (ReplayFast.packedGroup 6 0x9441da845109211e1629c85928ef70b641554779861602723bbc0fd01d11dd612a83bd02411dae185809e8eb70c343ad476988a6115c3b2c34308b91d8e1dc848e864b0c94184476186d20c222cbc2cb054915ee2bd85968ebf093c05d83b70245134616582a509a201ca3adc75b05191d7601b80068eb7255c17f4759842a03a23abc131026602723aac33f0ea70ecc13e47518502249a3a7c1f108b91d3619483048e970d3422e474986d20ab23a3c38b07220c1a3a2c05f00b606a4048457d814202740f980ca8047008c2be43e98046260213ec02307d10876011827c8437086c12f821c8e4b1c9438146b581a21ad2399c02d096d169e14685390b4d1cc60bb89588b07004c2c182888517091c14546bd8d7a1bec067873a8daf0db407546d58d021b5c06986d48e5f055c0a3472b840e05d2394c1cf03651c9e35f857e8e4b1d0c06786ca8e47004c280c501027d130601f84c08b9b0ac40304579806e01c2259c31b0965135626a850489e70dac15644bf8b9a01ca24ec4610de10f96101894287a71104241426f807e24da0c8c013051901f60aa8146804709bc01183e507a6064424e807d05b5128e25f81b4893b128c24e8420893f072c0e081ba85bf0b7c215427982ee05ba137c0230302128c24f826f08160b043c284f30f7109be011827904de05fc02b81770af2060426984bb02e200dc03e879689e705e42794715858205fa274c4e902e906460c8802286030d5418042a1807e0a82389c0130279013e016804e8ba30c342c0c28d0a7209fc1f544bf92a60bfa207c5850b020fda1f0c18712410b7e2cd85d080af0b04155402385be0f841f282950e461f8402b84a3093a12fc0118725081e1ca2279c5790e251046018817085bf0f4c1f2872305be13cc208471380622482279c017131d10461f083e5052a0f4c39182df002e015c20887c30e2613cc3ef47138ef21f9c0ab87c688230f841f282950946127438487150e2610443f044f3830e13ca391c4a3093a108a129c25302411c7e1b683068e370c6c17e471986da0c2238bc1d3036d1c363c5878904f91c2e1a7893a8e0f25840b8443f861a10fa37cc1cb02911bce2a282a280a303cc028443b85f210ea36cc00d0ff11ade35b828c8d9f250425846cd83e2116a35fc5b70a091aee0ab81488d6f0c2c183408b811601622bec0fd0b5e03ac04e80a104160844097857c8d2b129c096467f807e0a0427e467d899e014233dc2130b5d19e623f844a8ccb004c331c00b1011198600c888a8b9b135428c45cb803222522e0c1eb0a6115fe0a9857e8b6f002c25b44ff89fe09722dac185029516ce00a888a8b5b004c00588008b4b054c4b3459f830a05c22ccc00d096d164617c80908b1f093c091458b82b215fe005813c899b12b42528929129a05cc0a0849583f21252027c083001212b4266804e8afb07cc13e457388b216142d484488ab303f402f4533842606f224ac1c103790d5e1ab8300892703f40504485825215f2177c2ef092503e609580f887b7125c1ed428d84fe0a32241c49509050a2e24a8484850f09fc143428984fe0a2a096c27f051102260968088810b04b404240c582560312060c12b0181030e09580c288f7125c23d42a185020a82151c28105450a9614082a48857126c21544fb8a6613ea293c57f0ab113fe2bf84fe800f149c00345258a4e1492278c57309e1133e2b984ce8aaf167c2ab454f8b3e153a2b5c5b30ad5159e2d985668a7b16cc29e454b8b82152a277c59909dd13362d684cc8b0316dc2c844c98b6e13222bbc5b50b4915d62da858e87d7162c1f543cb8b020f2a297c577079514b62ba83ca84bb14bc12e44b98a5a0972003c4b9000d12a6254800685fb0a0c17e430185060c02043c12d010d04460938110885b0eb42164437893a10da1c9c49f072510ee09a843a84eb04b413a45bb8936262a250c3471309024609a8090811f04d4047410182620402091c12f0245047e097811e8867128c219445d89421172248c49d0921116e250845a823b04bc08e4121825e0482247c49d091d123624e848c88fb127c23e4435826a10d2298c25d0796172c29845af81fa03ba284c5290a11168612e85330a6116760db81750a4325dc2904595820603c225ec035097913562b984d48b1b072c0fc81be8b0f0dac157457b8b3216ba27cc5990b7513ce25084f309f21c341f687088af309fc3e9452b828214061f585870a0112fe251849d097d14a62da8501027913ce25184a109e5146e0a584b5800e12d428644fd87d6001c25a858a89f30fbc1f8872689e71cac38583f30e49044e08980f089d3146c23785270b7912ce259830089cb142c0a444dd8902105a26dc96102e913662db859489a716341f544c584fe248a260c93902e5008e20a8413004512fe391874b08221d2225ec10500e6001c49e84d2892700840cc8045012910ee0d4808e886f0ebc248443585f606b4048442d85e61bca1c9c39308f90f6e117847a81f704b4023838501f50e5e094822b008a03ea07cc1eb067a0f2c07c80c0867304b40f5833d097e021a172c5a104f715fc26e427583420bc404242678afe13e20cdc19b0d9a1adc06c86948337066c37880d10e89067e4b4842c8337034c067870482b7081c0b9414d825203ea087c12b097903962d984e481c714ac12e40958256) (ReplayFast.packedGroup 6 0x19c36080650d4603b4088819b02c60304357840d083a03e416f86c6822304c409780ed0d96033c1c186bd00ee1a3409a864f07aa09940cb86c102220194351841f0a62123a088c07702621b2c067837f0d8604bc07683830d7a0efc3578225092e0304346823b026619ac09a864f024a04420cbc13100ee1b2c067837f0d8604bc07683830d7a0efc3578225092e0304346823b026619ac09a864f024a019c088c1110d4e113435281eb09720bb4043802109421ae20b1c13100ee1abc10380ec819f04c403b86af0d96089424b80c1025e1a3411d81330cd604d432780ed024a058c231819b019e1b0403383a70222112c353844d0d49033e22f83d504ca04bc09880ed0d9601dc35784630336123c20683e304e6033c22e81fa82c704c403b86af044a125c097868d047604cc33580ed07c609cc092847b0b7e172427685a103d207ac35386a5089a066c1d487c2818304c403b86af025e1a3411d81330cd604d432780ed07c604941e483c505d60bc417386bd0d8e1b0420083fd0d9608b4067847b0b9216840f481eb01821a9a067c0ed07aa04bc098826508be118c04ac19b0832123a03bc0ed012a058c06781fd00ed033e09a812f01da025406786550262126c24b86c70e060ff41ff86fb00c2011c3b34163826a04bc0768095019e19541ea813104ca06640cb81a10daa1b6c36383ff02c6106c111c475091d058e09a812f01da0254067865503421b1c09881990daa100437d83ff0ce21b2c111824707b6171c13380fa80ef04bc0768095019e13fc098807703d207ac37186a5089a066c0a686cb0ce21d941ed85bf09da058c1d086fd089e1eaa0b1c48308821eaa0a6c26d07ba03d623b847c80ef04d409780ed012a033c32a822309fe0f8c09283e704ba01dc14d86f6812b04cc33a83e3012a07a40f585c101831d3c3524095826a197c060871d03320254099867501da049407a83c707860cf41cb86a504ce08fc12e40f5826a197c060871d026619d41f183e705de0a6c39c40e387c609cc22e40c1812a04d432f81330cea04bc37480ed07c609cc07a86cb092e0e1c071825b03421cfc22e84010d4a1cec19e82eb008e053424284f50212039406040e381ea1b2c1c381350cbe04bc37483d507ce038c39f84010e760bac023816305da153c04282b700c60194033829d0e421cf420e82dc82c704d432f80f50d96038c39f84010e76025427b80fa81c7125c09a865f026619d409786e901da0f8c139812501c6117435240f5812a04d432f83ff08121cfc39d8047070a03d427b814c81eb04d432f82f103420f541f382ed0a9e166c13a82b70856018c165829d081a0b7439e409581da095c12c822b01ea08a4117871d0e5a1d0c1ff873f02c604d432f82f1026619d41f18095067a1ea43524163826a197c099867504e609dc00f81630e1d067e0d082f1033d1b1e09781310d8e033c37f46a581da1a943a046cb81da04bc09887248d4b04bc09887008b8303b409781310e6a1b7c06886a48a63100c23a449d85b20aba232c1a10855112e19e85c088231204225439385820ab219dc393060d03b6097813101da1e9a145c9610821091e123846508c61c12123c49d0dd1043600e84fc818b13ac06240f987520a2a071c1a1067a07ac11780f9021a042407140f9845e0e1c17881a1067a07ac298810701f108fe09786e90262091c11f819b089a1cd203bc07706761b2a3e1c4830882116a3d5c3e304e6116a226c3e304e6113422d46cb80420312364c1bf08a20c2235ac12f0262036406984650d251ace09781310dda0344359466d825e04c435a4669826a04bc32982f105ce1bac20c86e683ff04bc09881330cd2034433641fb826a049409881330d5e1b2c364864f0cd61b1c0fd81ff092e07ac0d082f10b42168c21547018d92033c3804671819e0e1c38144ff825e04c40998671019e19aa088c0a703d213fc0884765825e04c423384630e491bbe097813108c21ad635a86ee8b3f07840dd81e10912114c0fa81e10912114c3b2896c841308240de413d82f204f2107c0370b3d037610780dc871f0e3c08040bb81760edc08f47a983ea11723d2c34b062d1e6e01a80068f1b00ec00344bf897e05d23aac2ad05e60aba2afc2b909e5147e28f855f036a0bfc0e0830b01411cc6179874706121d54183430386260c8c181427985062552096c7a5025a0a9c3dc8278825b1cc4096870d80761e9a13cc0310f0504b63e7879b05560ac43868001069e1e24096853712521d6c13c80310f1d09e609a812f026203a40fc807f030209e43de4731826a04bc3cd807f030204c4002803b00621eac3c680e90f7a07e4398479b806e1e523adc0010eb51d66098812f04da09943ac470d8f4a04bc098803b00621c343de81770f861ea407481f90f351f0e01d836b0f4d1c36139826d04ee0994386836b0ef91ef609a813100b11e6601f80370f311ee609a813100b51e1e01f80310f0d1e9601f87da8f3709cc136827704ca00c401b836b0e1a1e6c3d2818102de12ec00284d28f4b04d4097813100fe0a9c02d479d84e609dc0b140e38182039407147978d9e06da3c4c28f0ee51e16147845905121e141fb409383d60cf40618093010d1d7e1de8122864f09fc14088f682431d7c0df89710496048419387888ebf093c3af878b82421e261d8830884a3))) (q (ReplayFast.packedGroup 6 0x65e1c483910559057e0cb88850926057c43141978616004c13f830d1106124c0af886082c7217c0afc03d09f9057601e8006829b0c8c1898304827b070c437412585a60aec155411186d21d2439882ae821f21f443d815509a6141c287813f038621bc37c81ba821b0d3c184410b83861ca2083c13f08720fda07cc01304fe00fc27e40f585621562076c03b04021b3c4a340e5869e0e4a071c2bf04f9036e1ba801c803f0ab4155801f00c1035e01d84fc818709e406180d5869e0ac415640d38c22103a067c00d0f09031601b84be8187004c2c0408583420212060c00f027902ee0af827102b9025612780ba812709543af408983ee1d2a043c00d051e0a22042c2f1010a0b94232407783c606ea022c38d08f9010e0d1818e803f0bd4047842d00bd00761ea812f02620994076801d003e034c06c80430336021c02283bf07820e6434480770d26089423d85c50b36088c0988135025e191c206841908ca1a3a03bc12f026203b400e801f01b2034c043804506a60f041df80770266199c0f581350c8e126409284030d0e101436a8049056e15440fe8092810f09b41ee845f08fa1ad2022c0ed003e07f4097813101da01dc00e801f01a604cc06c866703d60cf409a864709320f8c09283e70112025436a8221008a0de41bb86930d0e0ff4043868e808b1724097812502620f2c23d80450d2502560988135025e191c092809507960bac178868708021a3a04ac12f02620252044c07701da007400f80d3025e04cc09880d90cce07ac09a86470932049404986d5011202561bc83770d261024343408981da04c4097801d003e036409280770932034c09a86470266199c0f580930daa02242028692812708840cc85a0811301dc076801d003e034c09781330262036433381eb067a04d43238499024a089423d85a10b8e06840cc84c30d1e1b5417584010d0d010e03b80ed003a007c069812f026604c406c866703d60cf409a864709320494233839b047a010c3498379044a11ec2e385c90986168417582f103321a1c34784010da9010e00f823d003a01dc07680d3025e04cc09880d90cce07ac09a864709320f8c09283e700860ddc34383fd08121a3c36a8221010f067c1f6829b0d09010e076801d003e034c06c8045047a0e6c233847f00ee04bc09981310cce07ac19e80db09320494136852d079613b427584830882110c3458043025e04cc09886670be204d432383e307aa0cb40528092808b04c409a812f0c8e0bac178868707fa1a3a021c4770675007e03b80ed003a07fc0f5833d093204d40928131008a0e74068864b003e1ac40d082f100861a6c044808706f20ddc33684090d550226098801d01da011406881350c9617cc06b810d03fd010e00e80ed008a03440ff809501da007402280d1026204d4325801f0d620bc40d085f301ae01dc0ff81eb067a030408280c309ce0bb4044804309f9030609a81310c960bc40d08338812b04d4098864b07c60f9c04a401f82620074076804501a2007c3ce8696812b008414d86a8803f03b400e80d1019e04d4098864b073a01dc0ff81eb067a12641ea812f024a099406082eb05ce1aac35683fd0cda007c22f84610129007e0688131026a192c09281ff073a033c06082eb0d560ff43368401045a007c0ce80c508f6041c2e180e50185033e098837906ee19b41fe86aa8183007c0ce808781820f2c26f8086818b04d4098864b024a0f1417586ab08020ff4116866d0b42172423d404580ee03b400e81ff03d60cf409a812f0262194c341837b0f3a1b4400f80c501aa0bac17886e50dd6100436a822b008a043a062c12f0f3a1b4409a865300ee007407683d504ca031417582f10cd21b94375848f07fa11d2062c1ff025e04d4329801f02621a0c1bd81eb067a126409280c50b460f2c1cc86e701c6033c37540e387de16ea06ac0ed003a04bc098819b01aa0e6c341837b00ee07fc19e8499024a09b41ee84c30b8e0f6c07a866c81ab09b41ee845f08fa1bba067c3e704ee1064219407781da007403b80d3025e034407186ec80ef007407683e304e6117409781310d660364348401d81da04d409880770d5e193c00e819903421a741fd86c6818304140858337018500760988077019e0074031812f0d1a04d432780650d46019c360814d04ee099420f819281270434061401d819e09b41ee801d08be11f200ec133026201dc33581350c9e024c35780ed025e1a3406a85f7003a12dc09880770bee0faa049c3e304e6024c0cb8131026a01dc32780c1010e09ec06786af025e1a3411d81330cd6049424c81eb02c5024e098813500ee193c060808709ae13b413d86af025e1a3411d81330cd603b422080f90d4a024c05380a902121a9c362848308a2066a07cc0cf026201dc357812f0d1a08ec09280f90222058e12e8221080a1a72088c13100ee1abc076849b07f21b1a07cc133026201dc33581e90d4e11340a640cf818204c403b86af01da04bc34680d5047604d432786cb019e0efc1c181630222066c23980f90452021c26b81fb09da0f4a114c133026219ac09a864f0bee008400e86950fb107ee09880770d5e1b2c1128497025e1a3411d81330cd60f8c139812504f609740f5819788b61a9207cc12f026201dc34681350c9e09dc132806300ca1a8c0c98077026204bc34681350c9e) (q (ReplayFast.packedGroup 6 0x1eb205ec12f026202f4075416186d6103a0a3c0470f3d03460aa813a809712d40a3404787c60f9c00a804704ca04bc09880eb053209cc00c827702c2063c20e877301a2012c20287c481a304bc09886d30d321c440d080d10f25068609a812f0e121b4c03286568097054c0ab87ba808f005400c87c10ee6006402383e304ee09940c7804b0f2a04d41f38783030a020c20e82970cb9012e09883e70e8a10243de404780960f54097813107ba011c1b984c706e1011e3ed8015009605fc00c83e704ee09940d0818f0f2a1f041a78135026206cc49d82b1008e01843c141b38a86152448e84bb02e316d42c6896481b710644b240bd86d60dbc06d404b80961f2a02ec7bd02e21ee2025c0190f82012c00a879500ba0e7428e405d8f8206cc025c05d025e04cc0e581d1009602f20d9c1fd036510b600581531261102e4a3800b0d9d01761f183dd00b9036e3ac83d501b5012e19487e4809306144b34047826a04bc20580470092012c328806b0cb1012609a812f026219240358646808f04bc098804900ce011c340440b885a011c205442d826a04c432d804b0c9902b60978133085a19cc33780ad0ced10b6216873701521b82216c0ab014e1bd2215c37101d5107e165818b09b9107615087ce88370ac42604419923e16d2207c12f026203aa205c12f02621a84032868880fb061403e417f881609dc13687b902fd102e20187ce881309b413b871483fb07040fe440582b2055c3d7440382e209b413b817e850f129c14342a18f121f720b8c17105821f6a0b8c177056205c414e8799098a05cc0fc801d069e24da0b8c27f02ee04d409782a100fe06042018771007e05c40068960880709fc009803f0e0d0a863da82c904fe0ac4009803f127e0a82200c24d04310e56125839487ff0d2c05e419d83c206740cc43fd875e0c22188c56706210ed62488437076a0c221f4c34506960c121e4c45307d20d0c3d44101834a109a029c05302010bee17d83c887f706e4183809901dd03fe3de827d01c603fa1fcc283096d07660ec81c503750fde1c483af04f90cde01a8336878f065c1e340778e9a0ca40f18077012e02f21f4c1e108ad0f6e2a183d389b213721e5c0e9072b093c0df4101872a04021e4c1ad011d01e602d82f500f21d121e3c33f044100ce01982b305450f1610a824b01d50e161df800d039e035c052827f02860e1400d82d90fee0f94123881a870b0efc00681cf01ae0f141e3829b030e12ac3fb881b03f20e121e3c00d10290f161df83c3802200343f642b7861a0ada03dc07b01e10f0607e8044877f09fc0b542dd80720b721d9c28109a50576140815c875707e407843a989520e7648e85b4873707cc0e4407380e60d3c1cbc1f90b290bbe0c2803705dd0e3607e809a870b0dbc2d740d781ae0dee0098379801a1ff21bbc92f0afd0ade2b2853b056d05ae0e7858509fa250c48e816b02950d6619f845486a70e4c428402f84fe0044017415b8076056a19ec48108d10cee1da848c84b309fc12c42e780760804173433984fe166219bc10501c10cb60c5817485d70acc0bc84c08537073c101829a81af09fc06b4217840600dc17540db84ca0f74136821701b50bfe01d872a815f00d408280af09610bc61ac8205057700d408282bb096109660088258815f1384057419b801a066a177c1cf0a350bb616582e485d725844b242e7839e1e5a161c18b0189058e161816285cb062c25e428d86de0e4a12bc257036d06460c8828c85bf142c2da42dd85961d4216dc36f0559083e01b84b7041d076e00981da858b062c38342bf840606da15dc4ef01c10ade14680d505fd0a6e0c384aa847b004c13f823c84f70f3c091422d840208b4290894684eb080c0ba422d807608b2133c16903690976007825b806205e4496407d82aa142403e402f805e001a12cc02f096d01be4af806e84af03842788522848f0dbc157423f92c604fa11ec03709f9083e28c820e847725bc039423991520804475422d840205ca112c03509f9041e0ac81068337129c04341918de614da0b1c2c504f904f613f8224811305540a987f280bf03f404e405d862e1d5a022c0590b22017a00fc089027a007c0cd819106160c1413f801910ca08a4009809d01fa058c43b401f833606441858307038209fc160801f06d2011402e817710ca004c295405d881610d402e422983e60d140654223851e088a112c535010d088e0ac8582803f0b04135823902fa007a0cec231037d066e1118191838209fc432887d10f6138c009819a82bf07840a7413d8112070413f8865002621b443d81550a01043e4c481908113043c044819c81ff03fc02f40898616124c04f8089060a0c1c1d58019068a0cbc0cc813c811302240af41db84fe13f2044c30b013e02240508057072600641d68223060a0d1419781db07d1088e43e830d10f1038e15d80e2827b219413f8589128221bc42f813d040206d209ec13d10f9076e02b8369024a032c13081db0ec6114a110c2af0eaa1d4a0ffc3b102390636218818d084907f60998131013507ee0d2809083d306040a741a3864209f20d0c2db075a0ecc184419f82fa05ec10e419d84fe0fac43d8539010e1fba0cdc94d126a15dc09f828907e610f20ccc1e10375057e185827f0332004c0af419990d20c34433410f90ca21b4009827f021d) (ReplayFast.packedGroup 6 0xcc41e7831911fa0cec240863f0c8618dc2f782e3059e182c04a811f0c4a0e540e988e6859f0a041d380a7059e10442a985ab0a5a16e41bf833c85b30c9c14282af07ee09fc14188f9064607fc453888b10e604141a1860906420f6c480428584fe0fdc453828311f20c84480832311160c9c19f834306820cc414083e707f60c4416c88fb03fe21cc08286030bfe18242fe837d050a11642a68567061d0c4613f8327050623e419f874912060c84480834106620a0447e833b090218e43218637050a0df4188854c87f70c9c1f382ac87ef09fc14188f9003a0c9a1f3c2a7067e09fc141830711f10f6e47d83a988b223fa179c28100720ea214bc2f3052e0f6c0ac88d682cf259c27181670a510f8e0df823103750d7e1b1835e847308e4103820311450f7601b803b10b90f6e0a9829686ef002c1bb43d592b6043c282830b0a8e1c2c1834347867e0ffa09cc1391289065e0cb834701fd0f4e0578933057505a60e0843c820f05a441a40cf8aea25341478159020e033a024c155009105a642683d507b60f4c0b4884110a2212c0f0884f108606ec18681c104461fb21eac3db07a605a4420884b0032213c421882708b20c3418d871b0aba156c2d4894d0892072c1ea43db9086076c07c839d003a21221eac1bb03820b143f643d3907621341e98951108609fc28543d3909a20ec0b4884303960f4c0dd884087a709fc0aa81c10e4505a60b488350797002c00987ea82d305a442143c7850200e425b416982d2213a1dec28f005505a60b48835077a05643f643bd906a09fc0e185008413071c104416982d2211c13f894882d305a4423827f106e004c28284b70a0e243c076803f105e215400e82b710ad05a64878837038606d4423801304fe256c0b484fc84cf004c13f85070a4a001c133895a86ef05e41bb405580aa10ea13ec39f066609f21dbc2c10ef5012e01b818500950ece02c805b02ee106a1d6c207058d0e7601d80311055028e05183b286731afc16240a181420ce443540a1830a062c46c409d813a02821afc35f01fd0e061a3813286eb208c0bc8866825304a41c0852c858b0564005813e83a300c40e840dd806a0372037c03705890026004806e86e700e42684161807605820b1c03902c506ce14081b286b307841e442f185060bc20cdc27f03350a661cf8298869b08341e54277871609da110c3470441043e009810e820f002c08342ed85020bb219cc18710e90cd616c8246865b004c0b5432b85060fe41f542f7850612ca179c297101a055440042e986ca03fa16ac4890801027604e8304859b0da415441a58c3a179417c81a4858f09b40c583d30a2509d601b818b04e9087607e805880570034257894d126a00ac05f821c8543119c20b428586fa0a12120c4470481023e160808e85330b8c166428585d20a1415a41e382b2078a14bc7fb1186055c45c42418482121a11fc155047d0a5614184e28517078428a428984c209a40e28214850f0b541554235876e08d20dec0790555036e0dd81bd03f2072c06d41e5891607943b441d783ae25d20dcc0390b2d01be016808300de12a2095c12b037109f62968569063909de1d682f301fd09ce1a4835884db00dc1964265860e0c141af832101fd09761dd858684b715ac2e7425981d608d40774255869e1ada114c26b04e2072200ec36b003a0c2204ec229013900761b5801c80f303f403c424b8612007600e830680c30ab43a38060808f011c0908076845b095411641ad816e163a0c9c25f04d6064a0d2c1a5011d04060d6810083ef07dc1a680ca846b092c091422d877a047a110c39105ee03fa10ec13f051207043b541fd88de05d423f81810851078e0aa880283a305e4007828a810b06140c3808483730cd429740e786da14541fd8532808f01dc194804701ce0c220d1c1790281067e07582350429063e01f8031107905fe1d883b70611058e16583db0549058610384e8828f20743ff81c3100d007600e83c6826b00741104133803a0fda098c01d02c5044600e811081c70074071412f803a067a096c01d0e6103fe00e827c817b007410e40ad8eb60c340c840a38072001a030c01d055e1d5418482d70345017628a8213039619e423b404783c606fa00ec06100ba1f3c20183e307aa0f9c07f817f07ce0f8c14a804707aa017409a8161065601840978131017a03ac09684c7003a1f3c13f82b1028e04cc15080ad0372028c1858286817b017405e81358e1a04d20bfc17f0f9d04d602e806105821f3c09a817f802200343b641358f9e09fc03082b103a1017603087cf07ba0f9c02e82c680c31f3c030801100261ee43bf4061831e018416d80d70f4d018613f8135026205fc030878709f9074609881330ef225720d9c35b0575063e3e7818f04fe06cc0188011096e14640b981790f6906ce02e87828343062c26d418f831e07e40de81c1025e04c407487b9034206cc13f801303a2096c3be41d1840e09743c841b38f46081c3ec41a18f7e081c3d040dd820a0374256401d803a0f54097813107ba03a41ba418f84da099410a812f026203a43e5826d04ca08540c787b90f1e1e043c88203003a068429189470efd063e3e5818f0faa1e8c3d881790459063e1368265042a0074096818f03661dbc19c852303fa06d20d9c27f04b20faa0d0c12d06721db20c7c2010406)))) (q (q (ReplayFast.packedGroup 6 0x7ae00182e480df000c03741e7800624b2076c00301d9074e001878c836f000c3cd41ab80061d720d2c0030b6d068600184cc833f000c2544197800612920cac003095905d600184b082d7000c2714169800624920b0c00307d504fe0018584826b000c25b40078006001a027c003009d04ae001894e8253000c27e4127800610b208fc00309a6141c0a9800b0152127c09f411d82ee256a08dc003129504260e0823e81f7000c1018037081503de001816a81c3000c26940df84d225d206dc00309c902a6001815309c90256001832c811f000c1f2407d80060f8203bc0030b1101ae0bc800f00f901960cf80f080c7098c135821480ab000c4b3405380060682013c00305bd008601f817480070a0413f88f700060252002c26506c60c1a001c27f00d6240c02984f3114e081c032862700c618ac010805505fe145c27c851909e2144c26487d10f9a0a04002800306260c241af834f05c2058406f846d07420e1c11782b50aa2152c27d812b0a5e202407d8333004d019613f88ff00d6014c27980550616240c01088a705fe14442bb851909e2144c48e820700c6001410d8309069e0584070810306260d7c14388730212222c00c807711aa24042da80db088a05a202ac0630609008602a802104fe062c4394055804209fc0c381a480430a0413f88f704fe23f413f80530ef621cc0c08063011e0194010818511a9008613f828311f20c241b1805309e61dec0908809114e21cc00c888b020a015409485d905a6065c1af85fd069600842f3405580a61dec21a842508460b4c1c0813301220d240d5805480cb018c141827f00a623e4279806b047202a446a801904fe0a0c473805311f213cc453806b0ef621cc445810500ca0aa410d82d7023a17ea032c27f10e6229c4458105000a0d3c0ff806504ae181448081cb015611540fb85e6815309fc029877b030a21ca047c06304fe0a0c18288f880d7014c3a4406985560ab4169835e80cb001408281d304ad014e193806304a20254047830906c60c14029858701ee019417c806786260d7a032c07f002a0e5408f405584fe04d2029c27f10e6019c047806304a202542c3812106120d8c1828221050601a431d86010c620e8c093824300ca0ccc2f082f900aa0d7c30983e9069206542f5863d015212640f5831d0ade168410f822b00a617d2034c067011e018c12880950b0e04841848363060a0884034806b05f218142fe835f0692182408d860700ae0bea08dc2e306660a0413f841307da0a64149829080cf023c0318251012a161c090830906c60c1411080f704fe0a0c30c861b0bf2185c1d1833305c6046c03385db05f20d7c1f483490bd21884054831d0ada14fc14883ed086a187a08dc27f10e5023e07b825100c602543b0858704fe06dc04782390436046a034c06b00d2176208dc27f0bf61854314806b10e5023e0db80f704a2018c04a87610b0e09fc047821b047202943ba811b0c46093c3c5411b850618bc30a86290c561054223839f0482096c18f408f836e018c12880950b0e03dc3b0827f023a046c4b881e707a2098c11c86150c5201a404785dc836f094403180950ec2161c13f8015002e229c481880911ce222c46a8205039e06dc28e891d0d7623ea0f3c28104fe08b410d82390c2a18bc314862b048a10541cf82d10a4e174c4b582410882110c311862d049e07c40f340f781ee09fc1288063012a1d844818587114e07ec12981cb030209fc17f8513123a052c0d24253837e0f8c4b941fb84fe240c45388e7040a0a9c00b88d5039e16ca0d2c01711a903de031809501ee128418240f780c6025407b8363061103de0fd827f10e620240318251012a161c1298285034a038c42180f701060ccc2ef41a584a202542c38253034a07ee17c81fa834b0944198805701ef018c128827f10e60a1440480950ec2240c2c388a70fa21f340c082810506210c04185df0bc21764171839f020a0c7413e856d06a203dc2ab81a50bae0a641c7840d03250a9e0c080050b390a4e29e8554850b178c31d80670c090946153806304fe0a0c18488f8826b23ec09a86450c6a0fc43084135826a18341f6860e826b0fcc1f786328253041430085d900d217e2084c20705fe25e419b406380c60256141827f11f1018e13f8327012a0ae4143887304fe0c9c04a855f114e0ae4031888b021207e410382011206239c1b482cd08ee06fc169825082130c9c13f8329120202543aa832704fe02542af88a7069e0da4481810905920b4c1d688fc821309fc02b88430212145c27c846f08fe120447e842f0841042613f815b02f22302031c27f064e02542af88a705720f4403180a5020a0cbc08482ab04fe0b2416980c5031623f2084c27f03f2081c100890311ce0da43648476812b0c9c031835f012a0af409a4095864e018c1af82ac80c70d1419f834306820cc41e7827f05060c6419388f906460c84445890107ee0a14157834f06d20b6403182ab012a103447d82cf061e04241d48634821309fc453810905620c9c02b88430fa20a040028003062211642f686410c7a029c16882e3089215542a985b10a7a04a4267829300420132188c27f11fd0c3e13f83a90c110b3e13f88a711160014081811f002e0e5446a88e70472075412b409584fe240c14188f906422404191888b0fa21f341a2833f0682) (q (ReplayFast.packedGroup 6 0x38446680bb110e07540178221106a0c64092830900ce0c1205dc8cf1192233422c88c1029a07d446488bb0ffa02ec0ab828f01a5021645d8085119100f601e83f882e325d40b6c271078103d60bb80f480e700fc0dc82cb031601cc1364163830a094a0acc17902e5055600980111061052e01f803b11550526103826c828b0cec1fe848c827305641de413781c212ec13a4127840600dc135871680a7080c02941139172003c41c410d8b5a1b6445c4109840604aa068c18b06e5013e027818b063204340b1407b80020422035c07b00d5015613081e4809f0b2c027858d058d013e208857b083d012e10381b28053055c14780290e5d00ae46380278056044c013402b804e01540154027804e00b4025867f01a1012e07b802b809e012c0278127005a23b440288e7007e0554015404f824e1994027412791e2047c409405582aa000402a410982aa000a027c02d009e00ec0844113802623ea084c2830a66042428a410f82f20acc08741038eee036e03a821c81a30054447409580620892044c34d025e022c05e4051869e133c02880ee804f009c04a80010016040c3f9808900ab04e402a816b01b606c40b2894d01a1040e0548095805a025433f8876812b00b4013809501f2061401b83c703f6086c2868103101200dc09340b981fa0db438c86d70b5e02e411a4103826e06c40a240278206009c025c01311cd009e081802d00960a0c01385150426044c0078820822719ec3bb83670359040e081811310dd04b624987a50719044e08182a711e1040e081802d00960a0c28a81cb0a66070411f887b005a012c141851503960bca081c02d020621c415388f4820700b402582830a2a072c29981c1047e2412013c04b005a0a0c28a81cb004d012e025802d020621dc01e825082071fbc025c04b0153004c0a182970225012e054804b02062012054c0350151044e0c2805481b3086c06c8244820700d40b840f1802621ca060c00b101d013e09a850d009d02a610081850435013e0aa804e812b0a9c482404f8292127c117402d8222013c01688c6809f00b402780f101820dbc16d8015048e04b404a888d0152202a04ac095112103c6027802d01820dbc12382db025a01ec47740c182220aec01688ac809f044401682bb009e0a34456404f805a03c412382db06de04b4027882300620af2027c02d018203c41b7824705b604b4422802d018203c4027836f048e0b6c096806b11d1013e007804e818300b407882db06de091c0968879048e0dbc1648013006e0302078c2bb005a044443081d1105901f60a9800b000604a2016c02d051a03c4016807d05561fdc11683b7116101f615582810556096c42f402d80fa00b4081833506de01ec41a88c1117e232c0188011070a061c44382990225040e01680f18556227a03ec02d00fa091c1b782c901e2207c419803707860302078c02d00fa21940788031048e0b241b780c081e3004446040c1830a086c1cb823a80fb00b4155889d10520f74008832a805b0b3c016807d1086004c03d8841077e0054413407d805a0b3c19a81790062090403e881480f70dbc123821300f502de018827e80d70dbc12380b70181013e0188179042e06142868519029605b40d881e6805b013c035802d108621cc445800f040900b6016806b009e004c1df8013048e0b241b7885b01e2209a016c2ab114e01ac02782ab00260efc42c8825005a04a2035c04f00d6091c1b781030182239a081c24705920dbc00980c110de2104078c17901e1030610980c1077211da078c031042e061411d851902060eac0b640c18a2a084c2c780f080d70aac45382ab00260ae4452404f855601ac453884305b605e41588873009e2022035c0c100d6004c0d787ed104200dc15a884e80d705e401882410fde01ac409423b806e061411d8194859f0aac415839d044a1fda060c2ab059e091c05b82c9100a21bc42081530106061406084d50af10b3e415885f00d622ba05bc36f0a2a084c05b80f0857320ac42f839d0571014e01b805285570aec06b88c0810b232c3fe8157055500a61fa808500510b3609a85048213072c0844171826a143428c8170857b0dd412087f08577199415442b982f2085c0c281e70a3212540b642b5824e001c0e182b711cd0abe00382b6855b06ac15b42ab830e01520e8c18503a100ae147802b032d012e0a9804a855300ec094422d830e08b2153c1550095087e0fc821e854304d428c429983f2086a149c17903410a4601c825083eb116c36681f503750a1e101813882bf05440af428586360c02141c8ab113e00fc094828180161fda13fc00f025104e60708129097604e40b9427d928e09ae09a852284d30dec094426581c212ec09f84d9031609b416e82cb0541096e0d580e084af00e40ed42538406087a0d3c03f056605e40d38173092a0f52128c00b0251093e28380e0848b0a942a28194848712ec07040a9839e02a20b3c1c3061a128a001c00302cd012600180488483000c3934139800604e211cc00307a5012e001804a845f000c498422d80061692115c0030671089600183768147000c0514221800615ca004c0030011087e001892a83a3000c0e8421b8006136a06ec00301b9085e0018732841f000c15d420580060bba0ffc00305cd07ee001820e83ef000c10b40af800602ba0f8c0030449) (ReplayFast.packedGroup 6 0xfc027405791ce230408f880880ab01d402d40538b02035413c404f80622122025c0fd078a16ba019c011056609540194029801a00a2023c2b3020d00e61a38316806b00dc0548128805f00540d84025802a2202010c015110d007e0aa8112803b22f4001c017001100060008002800b06bc0024019806e058a004c00910ca06b4004c00910e605ac3f7813910f50026004801f005e00640108025033206740f0859f003a029c0df888b00aa0d640d38219012600d441340258042006444c888b112e224c0b580cf0fe9003e00780868043002400f80250072004c01b8077004100d60cc835903c206fc106819d0032076407e80bd025e0274075818d00b209cc17a8132803b07840df819d0332007416a83c88043004c00c8035053a069c428891100420a0c40c80fd013a0c2c11181c103ae06ea01ac037121200d400e88b5040e083c149834f06a500e63328009007200dc03b4039804a240201ac9090222246a012c0250072076c33180a3004b08f400f8025003a23da012c009003e009447b88a70cca240c103820f069e092a012c0e702220a0c01a80470cca008601a81350526068428c81070096072c0dd81bf038207e411780250041012e0bb8035032a25bc0db8549020a02bc11c831902ca0c24036834f0102037415180f30b99011e08888f70182065c4828907019e203a017c04704ae00ba023c02f003e0024029804b009e015c1328895008e245202bc91b008e226a027c04b0b96012c029802f0012007c00c804f1135012e47e802f053a014c025828300ba0994017404b80c2245c02b804a80c30414176800b10360d6c068405d80d2206a029c01f005e002402e80530136011c44540538012007c017805d0b96002400f802f00ba00e40c58053001601840334053805e007c14e800901ce11040ee83b500a60a0a030c1df0fe9014e0c582cb00720364029405d853a039c14181dd020a017403081e1037e07e447e82cb0585018648a83b500a5017614e80e7050604140ee803908820ed4029812900af002c40a40538596062c06880c5069e07e423b402f847a1984004801f005e015c47b80a5003e0174332805280bb00241b5830712020664192809904b1015e004801f005e015c060825a80af007422081450242014c00587f7020a240c10388fd0316120436e86f1032625ca029c8a7006e04d428c805302f201bc0ad891680a723f401b81350a3207ac0a482c900ae214a017c0e702220564141401f810600bc00f8883007e027a017c02f010606e2017c08300c2007c0098009005e21fc00f808300a621dc02e8880805f07840dd81bf038207e443b803f005d014e030801f0012014c145814b0155014e041801f10ee21fc041800902c2158c02940ab802601de0f081bb00ee06fa053c019111d027e0ed8060803f020c43c80610106004c43e82b7000e00c400f88208137006444c4083847a018203bc1c103f200ba030c66504b621ca02ec0770ac20a140dc4053827e16a418d82f706ae0d3c02e885e809b0ec4091402f843608bc0c0815e804b05440f4400981ae1ff407880d7117e00644438061019a0614468820310ca00dc3fe8053043605d401788cb030225040bb82bf036a072c0e0814f02a2002407e81708013080c01b821b03121edc0ba8941057e07343d98183005e06d411385a10ae217540e081951252065c265819f0992049c0d585bd0aca014c41a8083004a02fc05580a7013e026c004830b01e60b241d282fd009a07f42358383053e0e641ae406181ae06143fe8865113e0064443806101e300344604061917e234410180530096049c178820f1196231446788c7069e018206bc0d7036503b602f839b0925039616081bc81af05340c2888101ae1fbc00580f101c6208400c80e510be0dac0b340e581da21f206bc14d10f20614440820301ca21dc1aa803f01ae075407a882083ab0bac43940d78506035c43941b98032216a072c14d030a220443c80e3104221cc10180e510f901a6005806881eb03f428f89290a8a05cc07a893a829b07540c2814d037200e414341d5830a05340dc8291103506e60dc890a83a30dac039816781fa03ac12e8258829b06140a6816703a20b0402b81d500f203ec3fb41d580f222ca0b3c14d040200d43328393069e083c13e816683a324640e888b703aa24341b5839283ab00dc4818013055d074601b8201128e148c0d2881a829b06140a6891301c621320a6c14d037300dc143414d824a00dc429881b02f205320c2c185117e06140d9c86f02c2201401b81a4830b06140d8c865035b00dc13488c0830b06b40c280f190ee00fc078812882b3056440741ad835a219443e81c3022221e43f7800b10e6099c15b41ad830a233408888c711820dec156418789260d2c1c641678032225a072c0e502cd061601b86650251056600581f082af0dbc12380eb077609620a6c2cd0b15049600783ca81c7080c06fc2430175034e10a823101bd02ee0188158810f00c4149402b805622f2042c3d7079e0dc2039c36b01fa0c0c075825d01c613ca034c03f078e001c0cf85190a92257c0394067843e06fa017c2a102e5001604288c5117e001446388c911820a5449a802f061a2332017c0870ff9001600e889f1182019c070802f106a04941608005062601a2033c8c91176007444f88c1119e))) (q (ReplayFast.packedGroup 6 0x152429d8523057e014408588c5106a00cc46040519232009c466404b86f604944604017912e1fd40288895002e22241168886802f014444a804b111e044400b889b026e216a028c05100062222028c7f50096223c01688871136025407d8827076e216a026c11111c9012e445837b0cfd011e0048282808b03dc000401980320002021c1ff000100ee0fb800080730a6c000402b917600ec011401d9006002c00482a911410016001845f000a00b4013806900b1001600e88d31176235400288dd02221c7c46d830b005600de0e188e2800b235401b88db000a030a01bc8e311aa070c186802b821e002441d402384a2200a00fc003117500760d780010006002429981c1003e007445c8839049e068a00ec01d000601ac46d8009008d0076073821300060024471806b031e236c29981c1003a000c00f88b91072068c0bc802b00a2141200ec003003e01ac0c788db0a660704109802b069e11d4011847901e600dc00e883f02f219f40304037861a169c21f402b8006007c1518541129a00ac0d1883f015a20e2015c003003a02b445c4023842603ba00dc00111a5002601b8023043a01c4015800900360e34021877700c6024401c82610d3d00e600d8023043a03f40218071006e00ac3bb806301220054069401b805600dc00d802300e200242ac838b01fe0ec43bb828904620722004c1870012006e015803700350026004802300561564160808480570024011855900720dbc1a782b1008a0c2c001802b004e01e2022c037004601c42ac803907160d9c07f8045030e021c07640458046156401c807107160d9c07f8187006e08a41e0403981fa03ac01c8043804601c42ac821d09260e340c3839101fe046408b809104e2032a01cc0390b5e082c01b81c9004605b201cc0fd01d6036c011c0370046097c01c85af0422012a01cc03907ae0f641c4838b01fa15f400a87448073008c130825f001200dc0e4812c804700dc07e804500720134119821502ae00e407e8045006e00240018177009a07e4119821500ce010c15888db09820d3c12c83cf079a05ec18b80228087010c02280fd0e89010e00480fd00720f6402d4039808a06c40bb8003010600e4058838c8073000c022804302ee00dc07e877701d607e41198215069e0dbc238836106ce019c46d803f0072061c03280fe807303f407580370eee08cc10a83610012015406381ed0072017a02ac045000600dc3bb8233042a019c07e80eb06de236c1a781f9017a06a41d94045802a03f402a80eb006e1ddc069836f03f2000c02281c102ee017401385ad0282236c039850280b70f7c02d405d81fa015407580370eee034c1a78009008a08dc076830b0055016e18b857c80ab03f420380548057000c13c802a808b005400480fd00b60114096405b81fa016c2498009030e0c5c1c4807501d501161eb83910af9002607e8045062a0c4c004805d00b601bc08c813080f309bc46d406f81fa011418a83130012017402d8015006e1ddc36b80eb04ee01fc12480d2803716bc118804a8013002400d804480cb01bc436401b803602e4189803701fa01940bb817d0362012c1b2813100b601e421a8089022a1ddc0fc824d084205a407089290a0e0204045871303c6051c0a988de811702840b74089836205ec0be8177017a031c1c6808383820384283808192b60a5c09d4065817200dc2ac83c10262098c1b2811700c901c610e82f90ab10116249805f03e600dc03880450eee08c40764073925200fc0b94071806e124c11b80ec80df0ecc0b9843505ea1464213854700de0a9201bc0e5006d011605880fd043a01d402280cb04c609ea01bc037000601b446d403780e200dc1c680fd037608241a681ef017901c601b81bb04e20e3407e80b312e900de07e81c5038e0d3405e808d04c60224041829d01fa00dc1e780c900e2048c0bd808a80e30f3c1eb84c7085500de0418097006e03f407580b101fa15f201bc2b1069e09dc09883b1075e1ddc0fc8083012e000c03680fd0afa005443680370546150c4af83b310da0a7401b8081020201bc03980708113020c04b80fd060a02d404e4083838e071407e805f01060c4c1a680bd011a04c40bf836501d5020e02f8083038a03f41c88559069a04ba041c1c7038a03f4044805f062e000c03681b110da00dc0e080fd07be1d1408682b10106200411588d68107017c036800310da00dc18580410322020c46e408d81fa016c0d48558810f08c4081407781c2057403b4083869e20ec33d839311ca0d5446d40778222236a026c0ef009a03a2039c18b11c101be46d82cb11c101b60d7800080cf009c0d840599182009c48140579192009c489405390da00dc0cd8802809301ec1438000800b0c3447140018002001402488f3045a2012024c00500da000402b805310de01244784057816e0012029c3b710810006002805700da00040098053061a076c02c88168003015c002801300da0384283806f03b6074c00081530fee20440e8807300cd01be002811f016e1fb2036c057000a076c07c800102a6203a034c0691189001602b88bf00d2050c002406986f219fa014c03f026a065c2868593095e00a4464406781fa08241a68067038a25ec0dd406792ea02f40e0811d0115018628c850502f202ec24a895a80bb01d404682e901d501660a98000809f) (q (ReplayFast.packedGroup 4 0x2c001802a8017000446280c10552011a004c83b001200044244009906a049433f40018012002c000802d11a2023c0e78020801701f401680011036080c08d8816801300b4004881b00321fba004c1b1005a000400582a9006a220442f820301be0024410400d82c223143fe800d001200f444f400781c60002002c00500da000c45d8005001e007441d400580060014003890311f6230402488d4800f000c00d800506f6001c009801511ca080c08d88e2802b00540198056802b080c024812b1221001e1bd80030036005c3a6830b000e232409e87fc800f000c00d80170e9a0c2c00a88df000e014a00ac0050006006c00b801504b6009200ac0030036005c01d8049002a21ea009c8bb11a2042446740078052006a002c007004e000c00288d4800f001400181b1117200a40004005800600140098007000222ea009c02f000b000c0138013000a01dc0888282806701ec0944029802a005e0018007802e001c01480330cca0112019c02d0362234401c88cb093a0dac44f8033008500a6014802b801200ac4504029800e20ec45d80df04060132003c0071176001c401800711b600fc0d28505006e0b1446f4007802e001c01486650086011a014c02900670dec4604029800e1ff4462804100522302003c017039e013c0258007026a) (ReplayFast.packedGroup 2 0x300160024000801f0062008a000c0071182000c0058009002200140038001118e000c0058009056617444664001800e000446240078006002c0048031000e076c02c40078006002c003800880170014005829d001e231c00688c0801f002c01f800f04a22022007c0f90017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14966 : (runProg 6 (evenMask 217) (s14966,get4 s14966 0) p14966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h114 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s14966 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6808 u68 68) u98 98),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u21 Z1483 21),(R u118 Z2776 118),Z4223⟩,⟨⟨Z353,(R (R Z7144 u35 35) u99 99),Z353,Z353⟩,(R u49 (R u1 Z1678 1) 49),Z3222,Z5058⟩,⟨⟨Z721,(R (R (R Z7739 u35 35) u98 98) u99 99),Z721,Z721⟩,(R (R Z2109 u9 9) u57 57),Z3488,Z5304⟩,⟨Z1148,(R u48 Z2361 48),Z3764,(R Z6062 u98 98)⟩⟩,⟨⟨⟨Z159,(R (R Z6892 u35 35) u99 99),Z159,Z159⟩,(R u32 Z1521 32),(R (R Z2834 u115 115) u117 117),Z4411⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z7414 u35 35) u99 99),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R Z1894 u53 53),(R u112 (R u96 Z3309 96) 112),Z5107⟩,⟨Z774,Z2218,Z3559,Z5537⟩,⟨(R u32 Z1221 32),(R u48 Z2407 48),Z3831,(R Z6294 u82 82)⟩⟩,⟨⟨⟨Z247,(R (R Z6983 u35 35) u99 99),Z247,Z247⟩,(R u32 Z1579 32),Z2999,Z4663⟩,⟨⟨(R Z588 u10 10),(R (R (R (R Z7522 u35 35) u82 82) u98 98) u99 99),(R Z588 u10 10),(R Z588 u10 10)⟩,(R u118 Z1960 118),Z3335,Z5167⟩,⟨(R (R Z908 u17 17) u50 50),(R u112 Z2273 112),Z3661,Z5744⟩,⟨Z1307,(R u48 Z2458 48),Z3875,(R (R Z6414 u35 35) u99 99)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z7075,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1644 96),Z3108,Z4867⟩,⟨⟨(R Z644 u9 9),(R (R Z7601 u35 35) u99 99),(R Z644 u9 9),(R Z644 u9 9)⟩,Z2030,Z3427,Z5248⟩,⟨(R (R Z1040 u68 68) u116 116),Z2331,Z3703,Z5867⟩,⟨Z1401,(R u112 Z2482 112),Z4019,(R (R Z6588 u35 35) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z6839 u35 35) u68 68) u98 98) u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1498,(R u118 Z2780 118),Z4243⟩,⟨⟨Z379,(R (R Z7323 u35 35) u99 99),Z379,Z379⟩,(R Z1735 u50 50),Z3248,Z5065⟩,⟨⟨Z737,(R (R Z7774 u35 35) u99 99),Z737,Z737⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3498,Z5330⟩,⟨(R u21 Z1162 21),(R u112 Z2375 112),Z3771,Z6074⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z6932 u82 82),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u32 Z1531 32),(R (R Z2839 u115 115) u117 117),Z4523⟩,⟨⟨Z519,(R Z7452 u98 98),Z519,Z519⟩,(R (R Z1918 u97 97) u117 117),Z3319,Z5138⟩,⟨(R u48 (R u32 Z793 32) 48),Z2231,Z3615,Z5550⟩,⟨(R u96 Z1241 96),(R u48 Z2411 48),Z3852,Z6322⟩⟩,⟨⟨⟨Z263,(R (R Z7001 u35 35) u99 99),Z263,Z263⟩,(R u96 Z1600 96),(R (R Z3023 u51 51) u57 57),Z4754⟩,⟨⟨(R u74 Z595 74),(R (R (R (R Z7533 u35 35) u82 82) u99 99) u116 116),(R u74 Z595 74),(R u74 Z595 74)⟩,Z1977,Z3352,Z5184⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2280 112),Z3670,Z5764⟩,⟨(R (R Z1355 u82 82) u122 122),(R u48 Z2468 48),Z3879,(R Z6440 u122 122)⟩⟩,⟨⟨⟨Z310,(R (R Z7092 u82 82) u122 122),Z310,Z310⟩,(R u96 Z1648 96),(R (R Z3126 u53 53) u57 57),Z4910⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7690 u98 98),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u48 Z2041 48),Z3437,Z5263⟩,⟨(R u21 Z1050 21),Z2338,Z3716,(R Z5930 u116 116)⟩,⟨(R u32 Z1419 32),(R u112 Z2487 112),Z4067,(R (R Z6664 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z6849 u35 35) u68 68) u99 99),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1508,Z2796,Z4303⟩,⟨⟨(R Z404 u68 68),(R (R Z7363 u35 35) u99 99),(R Z404 u68 68),(R Z404 u68 68)⟩,(R Z1839 u35 35),Z3262,Z5070⟩,⟨⟨Z749,(R (R (R Z7785 u35 35) u99 99) u116 116),Z749,Z749⟩,(R Z2158 u10 10),Z3517,Z5377⟩,⟨(R Z1196 u85 85),(R u112 Z2385 112),Z3794,Z6098⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6946 u82 82),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u96 Z1546 96),(R u118 Z2870 118),Z4559⟩,⟨⟨(R u67 Z543 67),(R (R Z7457 u35 35) u99 99),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1924,Z3323,Z5144⟩,⟨(R u112 (R u96 Z819 96) 112),Z2242,Z3619,Z5624⟩,⟨Z1255,(R u112 Z2431 112),Z3856,(R (R Z6362 u82 82) u98 98)⟩⟩,⟨⟨⟨Z272,(R (R Z7007 u35 35) u99 99),Z272,Z272⟩,(R u96 Z1605 96),Z3044,Z4769⟩,⟨⟨Z622,(R (R (R Z7538 u35 35) u82 82) u99 99),Z622,Z622⟩,(R Z2003 u35 35),Z3384,Z5197⟩,⟨Z989,Z2305,Z3679,Z5787⟩,⟨Z1375,(R u112 Z2474 112),Z3884,(R (R (R Z6535 u35 35) u98 98) u99 99)⟩⟩,⟨⟨⟨(R Z323 u3 3),Z7120,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u96 Z1652 96),Z3147,Z4932⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z7699 u35 35) u99 99) u116 116),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u48 Z2050 48),Z3447,Z5267⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z2342,Z3741,(R (R Z5974 u68 68) u82 82)⟩,⟨(R u96 Z1446 96),Z2647,Z4123,(R Z6741 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R (R Z6854 u35 35) u68 68) u99 99),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R Z1516 u85 85),Z2821,Z4391⟩,⟨⟨(R u74 Z504 74),(R (R Z7368 u35 35) u99 99),(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R (R Z1869 u68 68) u99 99) u116 116),(R u48 (R u32 Z3283 32) 48),Z5078⟩,⟨⟨Z765,(R (R (R Z7795 u35 35) u99 99) u122 122),Z765,Z765⟩,Z2189,Z3524,Z5414⟩,⟨(R u32 Z1215 32),(R u48 Z2403 48),Z3823,Z6138⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6961 u98 98),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1557 96),Z2962,Z4619⟩,⟨⟨(R u67 Z556 67),(R (R Z7491 u82 82) u98 98),(R u67 Z556 67),(R u67 Z556 67)⟩,(R u118 Z1953 118),Z3327,Z5152⟩,⟨Z900,(R u48 Z2255 48),Z3639,Z5712⟩,⟨Z1281,(R u112 Z2435 112),Z3869,(R (R (R Z6368 u35 35) u82 82) u99 99)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z7053,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1633 32),Z3054,Z4799⟩,⟨⟨Z634,(R Z7593 u98 98),Z634,Z634⟩,Z2019,Z3394,Z5225⟩,⟨Z1005,Z2314,Z3686,Z5815⟩,⟨Z1390,(R u112 Z2478 112),Z3983,(R Z6566 u98 98)⟩⟩,⟨⟨⟨(R u67 Z333 67),(R (R Z7138 u35 35) u99 99),(R u67 Z333 67),(R u67 Z333 67)⟩,(R u96 Z1656 96),Z3158,Z5020⟩,⟨⟨(R Z694 u10 10),(R (R (R Z7734 u35 35) u98 98) u99 99),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u112 Z2071 112),Z3456,Z5276⟩,⟨(R u21 Z1101 21),(R u48 Z2351 48),Z3760,(R Z6016 u68 68)⟩,⟨Z1466,(R u118 (R u114 Z2771 114) 118),Z4199,(R (R Z6793 u68 68) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z6809 u35 35) u68 68) u99 99),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1484 21),(R u118 (R u114 Z2777 114) 118),Z4227⟩,⟨⟨Z354,Z7145,Z354,Z354⟩,(R u49 (R u1 Z1679 1) 49),Z3234,Z5062⟩,⟨⟨Z724,(R (R (R Z7740 u35 35) u98 98) u99 99),Z724,Z724⟩,(R (R Z2131 u73 73) u97 97),Z3491,Z5305⟩,⟨(R u21 Z1151 21),(R u48 Z2362 48),Z3765,(R (R Z6066 u35 35) u99 99)⟩⟩,⟨⟨⟨Z161,Z6894,Z161,Z161⟩,(R u32 Z1522 32),(R (R Z2835 u115 115) u117 117),Z4471⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z7434 u98 98),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,(R Z1896 u53 53),(R u112 (R u96 Z3310 96) 112),Z5110⟩,⟨Z775,Z2219,Z3560,Z5543⟩,⟨(R u96 Z1229 96),(R u48 Z2408 48),Z3832,(R Z6310 u98 98)⟩⟩,⟨⟨⟨Z259,(R (R (R Z6992 u35 35) u98 98) u99 99),Z259,Z259⟩,(R u32 Z1580 32),Z3005,Z4671⟩,⟨⟨Z590,(R (R (R Z7525 u82 82) u98 98) u116 116),Z590,Z590⟩,(R u118 Z1966 118),Z3337,Z5173⟩,⟨Z936,(R u112 Z2274 112),Z3663,Z5745⟩,⟨Z1316,(R u48 Z2461 48),Z3876,(R (R Z6416 u35 35) u99 99)⟩⟩,⟨⟨⟨Z300,(R Z7079 u122 122),Z300,Z300⟩,(R u96 Z1645 96),Z3109,Z4875⟩,⟨⟨Z648,(R (R (R Z7602 u35 35) u99 99) u122 122),Z648,Z648⟩,(R u48 Z2035 48),Z3433,Z5253⟩,⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z2332,Z3704,Z5870⟩,⟨Z1402,(R u112 Z2483 112),Z4027,(R (R (R Z6592 u35 35) u99 99) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6841 u68 68) u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1502,(R u118 (R Z2784 u117 117) 118),Z4251⟩,⟨⟨Z382,(R (R (R Z7353 u35 35) u98 98) u99 99),Z382,Z382⟩,(R Z1736 u50 50),Z3255,Z5067⟩,⟨⟨Z739,(R (R Z7775 u35 35) u99 99),Z739,Z739⟩,Z2136,Z3500,Z5336⟩,⟨(R u21 Z1164 21),(R u112 Z2376 112),Z3773,Z6076⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z6937 u35 35) u99 99),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u32 Z1533 32),(R Z2864 u54 54),Z4531⟩,⟨⟨Z522,(R (R Z7453 u35 35) u99 99),Z522,Z522⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3320,Z5139⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z2237 u99 99),Z3616,Z5581⟩,⟨(R u96 Z1244 96),(R u112 Z2428 112),Z3853,(R Z6326 u116 116)⟩⟩,⟨⟨⟨Z267,(R (R Z7002 u35 35) u99 99),Z267,Z267⟩,(R u96 Z1601 96),(R (R Z3025 u51 51) u57 57),Z4757⟩,⟨⟨(R Z616 u68 68),(R (R (R Z7535 u35 35) u82 82) u99 99),(R Z616 u68 68),(R Z616 u68 68)⟩,Z1993,Z3372,Z5185⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2281 112),Z3672,Z5767⟩,⟨Z1360,(R u48 Z2471 48),Z3880,(R (R Z6498 u35 35) u99 99)⟩⟩,⟨⟨⟨Z320,(R Z7097 u98 98),Z320,Z320⟩,(R u96 Z1649 96),(R (R Z3127 u53 53) u57 57),Z4916⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7696 u98 98),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u48 Z2045 48),Z3439,Z5264⟩,⟨(R u21 Z1056 21),Z2339,Z3719,(R Z5942 u122 122)⟩,⟨(R u32 Z1432 32),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z4091,(R (R Z6721 u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z6850 u35 35) u68 68) u99 99) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1511,Z2797,Z4339⟩,⟨⟨(R Z405 u68 68),(R (R (R Z7364 u35 35) u99 99) u116 116),(R Z405 u68 68),(R Z405 u68 68)⟩,(R Z1840 u35 35),Z3264,Z5071⟩,⟨⟨Z761,(R (R (R Z7786 u35 35) u99 99) u116 116),Z761,Z761⟩,(R u74 Z2166 74),Z3519,Z5378⟩,⟨(R Z1198 u85 85),(R u112 Z2386 112),Z3799,Z6110⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6949 u82 82) u98 98),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1547 96),(R Z2891 u116 116),Z4575⟩,⟨⟨(R u67 Z546 67),(R (R (R Z7458 u35 35) u99 99) u122 122),(R u67 Z546 67),(R u67 Z546 67)⟩,Z1931,Z3324,Z5145⟩,⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2247 48),Z3620,Z5651⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2432 112),Z3861,(R (R (R Z6365 u35 35) u82 82) u99 99)⟩⟩,⟨⟨⟨Z288,(R (R Z7008 u35 35) u99 99),Z288,Z288⟩,(R u96 Z1606 96),(R (R Z3047 u115 115) u121 121),Z4773⟩,⟨⟨Z628,(R (R Z7579 u35 35) u99 99),Z628,Z628⟩,Z2006,Z3385,Z5198⟩,⟨Z992,Z2310,Z3680,Z5795⟩,⟨Z1376,(R u112 Z2475 112),Z3885,(R (R (R Z6536 u35 35) u98 98) u99 99)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R (R Z7128 u35 35) u98 98) u99 99),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1653 96),(R Z3155 u117 117),Z4992⟩,⟨⟨Z671,(R (R Z7701 u35 35) u99 99),Z671,Z671⟩,(R u112 Z2058 112),Z3452,Z5269⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z2343,Z3756,(R (R (R Z5994 u35 35) u68 68) u99 99)⟩,⟨(R u96 Z1451 96),Z2648,Z4147,(R (R Z6742 u68 68) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),(R (R (R Z6855 u35 35) u68 68) u99 99),(R (R (R u67 Z139 67) u68 68) u99 99),(R (R (R u67 Z139 67) u68 68) u99 99)⟩,(R Z1517 u85 85),Z2822,Z4399⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z7369 u35 35) u99 99),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R (R (R Z1870 u68 68) u98 98) u116 116),(R u48 (R u32 Z3284 32) 48),Z5091⟩,⟨⟨Z771,(R (R Z7796 u35 35) u99 99),Z771,Z771⟩,Z2205,Z3525,Z5416⟩,⟨(R u32 Z1216 32),(R u48 Z2404 48),Z3827,Z6142⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R Z6962 u35 35) u99 99),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R u32 Z1575 32),Z2965,Z4627⟩,⟨⟨Z557,(R (R (R Z7492 u35 35) u82 82) u99 99),Z557,Z557⟩,Z1954,Z3328,Z5156⟩,⟨(R (R Z905 u17 17) u50 50),(R u48 Z2260 48),Z3641,Z5720⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R u112 Z2436 112),Z3870,(R (R Z6378 u82 82) u116 116)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z7059 u35 35) u99 99),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1636 32),(R Z3101 u122 122),Z4805⟩,⟨⟨Z638,(R (R Z7597 u35 35) u99 99),Z638,Z638⟩,(R Z2025 u99 99),Z3395,Z5230⟩,⟨(R (R Z1036 u68 68) u82 82),Z2315,Z3697,Z5816⟩,⟨Z1395,(R u112 Z2479 112),Z3995,(R (R Z6570 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u67 Z344 67),(R (R (R Z7139 u35 35) u99 99) u116 116),(R u67 Z344 67),(R u67 Z344 67)⟩,(R u96 Z1657 96),(R Z3182 u54 54),Z5028⟩,⟨⟨(R Z697 u10 10),(R (R (R (R Z7735 u35 35) u98 98) u99 99) u116 116),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u112 Z2076 112),Z3458,Z5280⟩,⟨(R u118 Z1137 118),(R u48 Z2352 48),Z3761,(R (R Z6020 u68 68) u122 122)⟩,⟨Z1476,(R u118 (R u114 Z2773 114) 118),Z4211,(R (R (R Z6796 u68 68) u82 82) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z6830 u35 35) u68 68) u99 99),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1485,(R u118 (R u114 Z2778 114) 118),Z4231⟩,⟨⟨Z377,(R Z7149 u122 122),Z377,Z377⟩,Z1723,Z3235,Z5063⟩,⟨⟨Z735,(R (R (R Z7770 u35 35) u99 99) u116 116),Z735,Z735⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3495,Z5306⟩,⟨(R u21 Z1160 21),(R u48 Z2363 48),Z3767,(R (R Z6068 u35 35) u99 99)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z6917,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u32 Z1523 32),(R (R Z2836 u115 115) u117 117),Z4511⟩,⟨⟨Z512,(R (R Z7435 u35 35) u99 99),Z512,Z512⟩,(R Z1897 u53 53),Z3317,Z5127⟩,⟨Z777,Z2227,Z3561,Z5547⟩,⟨(R u96 Z1235 96),(R u48 Z2409 48),Z3842,(R Z6312 u98 98)⟩⟩,⟨⟨⟨Z261,(R Z6994 u98 98),Z261,Z261⟩,(R u32 Z1581 32),Z3006,Z4711⟩,⟨⟨(R Z591 u10 10),(R (R (R Z7531 u35 35) u82 82) u99 99),(R Z591 u10 10),(R Z591 u10 10)⟩,(R u118 Z1970 118),Z3339,Z5178⟩,⟨(R (R Z958 u17 17) u51 51),(R u112 Z2275 112),Z3665,Z5746⟩,⟨(R u74 Z1336 74),(R u48 Z2462 48),Z3877,(R Z6426 u116 116)⟩⟩,⟨⟨⟨Z308,(R (R (R Z7086 u35 35) u82 82) u99 99),Z308,Z308⟩,(R u96 Z1646 96),Z3115,Z4902⟩,⟨⟨Z654,(R (R Z7604 u35 35) u99 99),Z654,Z654⟩,(R u48 Z2038 48),Z3434,Z5259⟩,⟨(R u21 Z1044 21),Z2334,Z3706,Z5871⟩,⟨Z1404,(R u112 Z2484 112),Z4031,(R (R Z6594 u35 35) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z6842 u68 68) u98 98) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1504,Z2787,Z4275⟩,⟨⟨Z383,(R Z7355 u98 98),Z383,Z383⟩,(R Z1737 u50 50),Z3258,Z5068⟩,⟨⟨Z740,(R (R Z7781 u35 35) u99 99),Z740,Z740⟩,Z2144,Z3505,Z5337⟩,⟨Z1181,(R u112 Z2377 112),Z3774,(R Z6078 u116 116)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6939,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u32 Z1534 32),(R Z2866 u54 54),Z4543⟩,⟨⟨Z531,(R (R Z7454 u35 35) u99 99),Z531,Z531⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3321,Z5140⟩,⟨(R u48 (R u32 Z797 32) 48),Z2238,Z3617,Z5603⟩,⟨(R u96 Z1247 96),(R u112 Z2429 112),Z3854,Z6346⟩⟩,⟨⟨⟨Z269,(R (R (R Z7003 u35 35) u99 99) u116 116),Z269,Z269⟩,(R u96 Z1602 96),Z3032,Z4760⟩,⟨⟨Z618,(R (R (R (R Z7536 u35 35) u82 82) u99 99) u122 122),Z618,Z618⟩,(R Z1998 u35 35),Z3375,Z5186⟩,⟨(R u67 Z968 67),(R u112 Z2287 112),Z3674,Z5773⟩,⟨Z1363,(R u112 Z2472 112),Z3881,(R (R (R Z6533 u35 35) u98 98) u99 99)⟩⟩,⟨⟨⟨(R Z321 u3 3),(R (R Z7098 u35 35) u99 99),(R Z321 u3 3),(R Z321 u3 3)⟩,(R u96 Z1650 96),(R (R Z3130 u53 53) u57 57),Z4926⟩,⟨⟨(R Z668 u69 69),(R (R Z7697 u35 35) u99 99),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u48 Z2047 48),Z3445,Z5265⟩,⟨(R u21 (R Z1063 u17 17) 21),Z2340,Z3721,(R Z5954 u68 68)⟩,⟨(R u96 Z1440 96),Z2645,Z4111,(R (R (R Z6722 u35 35) u68 68) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R (R Z6852 u35 35) u68 68) u99 99),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R Z1514 u85 85),Z2807,Z4379⟩,⟨⟨(R u74 Z497 74),(R (R Z7366 u35 35) u99 99),(R u74 Z497 74),(R u74 Z497 74)⟩,(R (R (R Z1865 u98 98) u99 99) u116 116),(R u48 (R u32 Z3274 32) 48),Z5072⟩,⟨⟨Z762,(R (R Z7792 u35 35) u99 99),Z762,Z762⟩,(R u74 Z2169 74),Z3521,Z5381⟩,⟨(R u32 Z1203 32),(R u112 Z2389 112),Z3820,(R (R Z6134 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R (R Z6950 u35 35) u82 82) u99 99),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1548 96),Z2958,Z4579⟩,⟨⟨(R u67 Z547 67),(R (R Z7459 u35 35) u99 99),(R u67 Z547 67),(R u67 Z547 67)⟩,(R Z1945 u54 54),Z3325,Z5146⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2249 48),Z3632,Z5658⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2433 112),Z3866,(R (R (R Z6366 u35 35) u82 82) u99 99)⟩⟩,⟨⟨⟨Z289,(R Z7010 u116 116),Z289,Z289⟩,(R u96 Z1608 96),(R (R Z3049 u115 115) u121 121),Z4779⟩,⟨⟨Z632,(R (R (R Z7588 u35 35) u98 98) u99 99),Z632,Z632⟩,Z2007,Z3388,Z5211⟩,⟨Z993,Z2312,Z3683,Z5801⟩,⟨Z1380,(R u112 Z2476 112),Z3886,(R (R Z6558 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z7133 u98 98),(R u67 Z331 67),(R u67 Z331 67)⟩,(R u96 Z1654 96),(R (R Z3156 u117 117) u121 121),Z5007⟩,⟨⟨Z679,(R Z7706 u116 116),Z679,Z679⟩,(R u112 Z2065 112),Z3454,Z5271⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z2344,Z3758,(R (R (R Z5996 u35 35) u68 68) u99 99)⟩,⟨(R u96 Z1452 96),(R (R Z2651 u50 50) u51 51),Z4159,(R (R (R Z6770 u35 35) u68 68) u99 99)⟩⟩⟩,⟨⟨⟨⟨Z152,(R (R (R Z6871 u68 68) u116 116) u122 122),Z152,Z152⟩,(R Z1518 u85 85),Z2823,Z4403⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z7401 u82 82) u98 98),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,Z1871,(R u112 (R u96 Z3300 96) 112),Z5097⟩,⟨Z772,(R Z2211 u35 35),Z3555,Z5459⟩,⟨(R u32 Z1218 32),(R u48 Z2405 48),Z3829,(R Z6160 u122 122)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6963,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1576 32),(R (R Z2970 u50 50) u57 57),Z4639⟩,⟨⟨(R Z561 u73 73),(R Z7494 u82 82),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u118 Z1958 118),Z3331,Z5160⟩,⟨(R (R Z906 u17 17) u50 50),(R u48 Z2261 48),Z3654,Z5727⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R u112 Z2437 112),Z3872,(R (R Z6392 u82 82) u122 122)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7068 u82 82),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1642 32),(R (R Z3104 u116 116) u122 122),Z4816⟩,⟨⟨(R Z640 u9 9),(R (R Z7598 u35 35) u99 99),(R Z640 u9 9),(R Z640 u9 9)⟩,Z2027,Z3397,Z5234⟩,⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z2317,Z3699,Z5836⟩,⟨Z1397,(R u112 Z2480 112),Z4007,(R (R (R Z6578 u35 35) u99 99) u116 116)⟩⟩,⟨⟨⟨(R u67 Z345 67),(R (R (R Z7142 u35 35) u99 99) u122 122),(R u67 Z345 67),(R u67 Z345 67)⟩,(R u96 Z1658 96),(R Z3207 u122 122),Z5053⟩,⟨⟨(R u74 Z702 74),(R (R (R Z7737 u35 35) u98 98) u99 99),(R u74 Z702 74),(R u74 Z702 74)⟩,(R (R Z2107 u9 9) u57 57),Z3460,Z5298⟩,⟨(R u118 Z1141 118),(R u48 Z2359 48),Z3762,Z6042⟩,⟨(R u21 Z1480 21),(R u118 Z2774 118),Z4215,(R (R (R (R Z6797 u35 35) u68 68) u82 82) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R Z6833 u68 68) u116 116),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,(R u21 Z1486 21),(R u118 (R u114 Z2779 114) 118),Z4239⟩,⟨⟨Z378,(R (R (R Z7311 u35 35) u82 82) u99 99),Z378,Z378⟩,Z1734,Z3236,Z5064⟩,⟨⟨Z736,(R (R (R Z7773 u35 35) u99 99) u122 122),Z736,Z736⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3496,Z5311⟩,⟨(R u21 Z1161 21),(R u48 Z2364 48),Z3769,Z6070⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z6923 u35 35) u99 99),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u32 Z1530 32),(R Z2838 u115 115),Z4519⟩,⟨⟨Z518,(R (R (R Z7444 u35 35) u98 98) u99 99),Z518,Z518⟩,Z1899,Z3318,Z5133⟩,⟨(R u48 (R u32 Z787 32) 48),Z2228,Z3613,Z5548⟩,⟨(R u96 Z1238 96),(R u48 Z2410 48),Z3848,(R (R Z6314 u35 35) u99 99)⟩⟩,⟨⟨⟨Z262,(R (R Z6995 u98 98) u116 116),Z262,Z262⟩,(R u32 Z1582 32),Z3018,Z4751⟩,⟨⟨(R u74 Z594 74),(R (R (R Z7532 u35 35) u82 82) u99 99),(R u74 Z594 74),(R u74 Z594 74)⟩,(R Z1972 u98 98),Z3351,Z5183⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2279 112),Z3668,Z5751⟩,⟨(R u74 Z1339 74),(R u48 Z2466 48),Z3878,Z6436⟩⟩,⟨⟨⟨Z309,(R Z7088 u82 82),Z309,Z309⟩,(R u96 Z1647 96),Z3121,Z4904⟩,⟨⟨Z660,(R (R (R Z7688 u35 35) u98 98) u99 99),Z660,Z660⟩,(R u48 Z2039 48),Z3436,Z5260⟩,⟨(R u21 Z1045 21),Z2337,Z3710,Z5879⟩,⟨Z1409,(R u112 Z2485 112),Z4055,(R Z6660 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z6848 u35 35) u68 68) u99 99),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1505,Z2795,Z4299⟩,⟨⟨Z403,(R (R Z7362 u35 35) u99 99),Z403,Z403⟩,Z1834,Z3261,Z5069⟩,⟨⟨Z748,(R (R (R (R Z7784 u35 35) u99 99) u116 116) u122 122),Z748,Z748⟩,Z2157,Z3506,Z5368⟩,⟨(R Z1195 u85 85),(R u112 Z2378 112),Z3793,(R Z6090 u122 122)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6940 u116 116),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1535 32),(R u118 Z2869 118),Z4551⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z7455 u35 35) u99 99) u116 116),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3322,Z5143⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z2240 u99 99),Z3618,Z5616⟩,⟨Z1254,(R u112 Z2430 112),Z3855,(R Z6350 u82 82)⟩⟩,⟨⟨⟨Z270,(R (R (R Z7006 u35 35) u99 99) u122 122),Z270,Z270⟩,(R u96 Z1604 96),Z3035,Z4763⟩,⟨⟨Z621,(R (R (R Z7537 u35 35) u82 82) u99 99),Z621,Z621⟩,(R Z1999 u35 35),Z3378,Z5191⟩,⟨(R (R Z984 u81 81) u115 115),Z2295,Z3675,Z5785⟩,⟨Z1374,(R u112 Z2473 112),Z3883,(R (R (R Z6534 u35 35) u98 98) u99 99)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z7119 u35 35) u99 99),(R Z322 u3 3),(R Z322 u3 3)⟩,(R u96 Z1651 96),(R (R Z3131 u53 53) u57 57),Z4927⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7698 u35 35) u99 99),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u48 Z2048 48),Z3446,Z5266⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z2341,Z3724,(R Z5970 u68 68)⟩,⟨(R u96 Z1445 96),Z2646,Z4119,(R (R (R Z6739 u35 35) u68 68) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R (R (R Z6853 u35 35) u68 68) u99 99) u122 122),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1515,(R (R Z2813 u51 51) u53 53),Z4383⟩,⟨⟨(R u74 Z501 74),(R (R (R Z7367 u35 35) u99 99) u122 122),(R u74 Z501 74),(R u74 Z501 74)⟩,(R (R (R Z1866 u68 68) u98 98) u99 99),(R u48 (R u32 Z3280 32) 48),Z5077⟩,⟨⟨Z763,(R (R Z7793 u35 35) u99 99),Z763,Z763⟩,(R (R Z2183 u98 98) u122 122),Z3522,Z5389⟩,⟨(R u32 Z1209 32),(R u48 Z2402 48),Z3822,(R (R Z6136 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z6953 u82 82) u116 116),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u96 Z1556 96),Z2959,Z4587⟩,⟨⟨(R u67 Z555 67),(R (R Z7460 u35 35) u99 99),(R u67 Z555 67),(R u67 Z555 67)⟩,(R Z1948 u54 54),Z3326,Z5147⟩,⟨Z894,(R u48 Z2253 48),Z3635,Z5666⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2434 112),Z3868,(R (R (R Z6367 u35 35) u82 82) u99 99)⟩⟩,⟨⟨⟨Z293,(R Z7016 u116 116),Z293,Z293⟩,(R u32 Z1632 32),(R (R Z3051 u115 115) u121 121),Z4789⟩,⟨⟨Z633,(R (R Z7591 u98 98) u116 116),Z633,Z633⟩,Z2017,Z3392,Z5217⟩,⟨Z999,Z2313,Z3684,Z5813⟩,⟨Z1388,(R u112 Z2477 112),Z3979,(R (R Z6560 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u67 Z332 67),(R (R Z7137 u35 35) u99 99),(R u67 Z332 67),(R u67 Z332 67)⟩,(R u96 Z1655 96),(R (R Z3157 u117 117) u121 121),Z5015⟩,⟨⟨Z680,(R (R (R Z7733 u35 35) u98 98) u99 99),Z680,Z680⟩,(R u112 Z2067 112),Z3455,Z5272⟩,⟨Z1095,(R u48 Z2350 48),Z3759,(R (R Z6008 u68 68) u116 116)⟩,⟨(R u96 Z1458 96),(R (R Z2652 u50 50) u51 51),Z4171,(R (R (R Z6784 u35 35) u68 68) u99 99)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6887 u82 82),Z158,Z158⟩,Z1519,Z2833,Z4407⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R (R Z7402 u35 35) u82 82) u99 99),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,Z1873,(R u112 (R u96 Z3306 96) 112),Z5100⟩,⟨Z773,(R Z2215 u35 35),Z3557,Z5507⟩,⟨(R u32 Z1219 32),(R u48 Z2406 48),Z3830,(R (R Z6258 u35 35) u99 99)⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z6964,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,(R u32 Z1578 32),(R (R Z2971 u50 50) u57 57),Z4647⟩,⟨⟨Z565,(R (R (R Z7513 u35 35) u82 82) u99 99),Z565,Z565⟩,Z1959,Z3333,Z5164⟩,⟨(R (R Z907 u17 17) u50 50),(R u112 Z2269 112),Z3656,Z5743⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R u48 Z2456 48),Z3873,(R Z6398 u82 82)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z7073 u35 35) u99 99),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1643 96),Z3105,Z4854⟩,⟨⟨(R Z643 u9 9),(R (R (R Z7599 u35 35) u99 99) u116 116),(R Z643 u9 9),(R Z643 u9 9)⟩,(R Z2028 u99 99),Z3399,Z5247⟩,⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z2326,Z3701,Z5861⟩,⟨Z1400,(R u112 Z2481 112),Z4011,(R (R (R Z6580 u35 35) u99 99) u116 116)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z7143 u35 35) u99 99),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u49 (R u1 Z1669 1) 49),Z3211,Z5055⟩,⟨⟨(R u74 Z715 74),(R (R (R (R Z7738 u35 35) u98 98) u99 99) u122 122),(R u74 Z715 74),(R u74 Z715 74)⟩,(R (R Z2108 u9 9) u57 57),Z3465,Z5303⟩,⟨(R (R Z1142 u82 82) u85 85),(R u48 Z2360 48),Z3763,(R Z6046 u82 82)⟩,⟨Z1482,(R u118 Z2775 118),Z4219,(R (R (R Z6800 u68 68) u82 82) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14966 ok14966)
