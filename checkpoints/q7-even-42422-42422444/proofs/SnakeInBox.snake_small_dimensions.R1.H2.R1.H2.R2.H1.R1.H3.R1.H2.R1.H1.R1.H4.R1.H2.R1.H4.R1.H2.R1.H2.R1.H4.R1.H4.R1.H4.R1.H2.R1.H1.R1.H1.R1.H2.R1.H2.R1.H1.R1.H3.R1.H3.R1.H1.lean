import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s40354 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375385) (lf 129751499767816) (lf 548869)) (node (lf 163831125229612) (lf 1144014369366499382) (lf 9076870032243798425638) (lf 163831125229612)) (node (lf 119310502125705) (lf 8043537107742221467678) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827037) (lf 9371927891819419615318) (lf 1827037) (lf 1827037))) (node (node (lf 927837191354318991) (lf 3342663) (lf 7748524301755060109326) (lf 927837191354318991)) (node (lf 837769598330101906) (lf 9371648630159615164432) (lf 137455463252086) (lf 837769598330101906)) (node (lf 8781650092566125265038) (lf 7822203205952626606120) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 10067386390) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268893321) (lf 3211631) (lf 6125057707475405668378) (lf 10268893321)) (node (lf 12416639129) (lf 6862900447727854010392) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415315) (lf 7527109347266800336942) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 1157560355305472038) (lf 16712130775) (lf 16712130775))) (node (node (lf 8191210140627843072142) (lf 927825091357073432) (lf 7748380198661611896868) (lf 8191210140627843072142)) (node (lf 8523341855) (lf 9297933718055750565916) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066907) (lf 9150666024534118629430) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872510601273245884) (lf 1157555959674814538) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 40134926082057) (lf 3408159) (lf 6051207674188580175886) (lf 40134926082057)) (node (lf 129754989985965) (lf 1117002666804314179) (lf 9076689894855773044786) (lf 129754989985965)) (node (lf 113813212455051) (lf 8043591150937750011934) (lf 113813212455051) (lf 113813212455051)) (node (lf 1958121) (lf 725164211529007112) (lf 1958121) (lf 1958121))) (node (node (lf 7674638256168252850312) (lf 3359055) (lf 9224480000436622770190) (lf 7674638256168252850312)) (node (lf 16443154611) (lf 6420241635954756255760) (lf 8781596046065551425610) (lf 16443154611)) (node (lf 14027448465) (lf 7600959370658021179432) (lf 14027448465) (lf 14027448465)) (node (lf 16040714415) (lf 1157562553255018518) (lf 16040714415) (lf 16040714415))) (node (node (lf 87421711769739) (lf 3252619) (lf 8560036932408750424090) (lf 87421711769739)) (node (lf 3959840795) (lf 7896026202248525037592) (lf 3959840795) (lf 3959840795)) (node (lf 9076770979996205891734) (lf 7896134300734210031662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775554793) (lf 1157559256599134258) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99517413531813) (lf 837756396606275614) (lf 129753378816036) (lf 99517413531813)) (node (lf 499769) (lf 7896026204447548293148) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 8855401027962940342330) (lf 6241869853) (lf 6241869853)) (node (lf 140204310388927) (lf 1157555961956515948) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 3020038149) (lf 3457321) (lf 6125057700878335901710) (lf 3020038149)) (node (lf 1071953480082833550) (lf 1080981565829988419) (lf 127556637229126) (lf 1071953480082833550)) (node (lf 129756332400842) (lf 9371783745845017919518) (lf 129756332400842) (lf 129756332400842)) (node (lf 1621361844068098120) (lf 1157507577135939598) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 12147990681) (lf 3539285) (lf 8560027923010472411158) (lf 12147990681)) (node (lf 93694038668630720082395158) (lf 7896026197850478526480) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410953375891) (lf 9371909852132142661672) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445818464107210014896) (lf 1071945232335880218) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8043618172539877081226) (lf 3342715) (lf 129752707727386) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 9298239960631389061144) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885015) (lf 9150666020136072118318) (lf 16711885015) (lf 16711885015)) (node (lf 1702429936633724986) (lf 17248878696) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 100067236446375) (lf 1116985074618228776) (lf 9224281854147646013476) (lf 100067236446375)) (node (lf 2105533) (lf 7896107269240841109532) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 8855365006862502707272) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 82472499068936) (lf 3195139) (lf 3195139)))) (node (node (node (lf 43433863667727) (lf 3391797) (lf 9224119712466432475150) (lf 43433863667727)) (node (lf 11879702697) (lf 7822104113566684741648) (lf 134154512400466) (lf 11879702697)) (node (lf 100949364644899552838074382) (lf 8855392005370522796062) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722466349) (lf 1044923633766301710) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1252047979033116695) (lf 3539297) (lf 127553416003606) (lf 1252047979033116695)) (node (lf 9076653869361651925142) (lf 9298086833846011674640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416787) (lf 7600977387255553949740) (lf 16443416787) (lf 16443416787)) (node (lf 138555110105268) (lf 11140382753) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 86441664234464075638292494) (lf 702640711203520528) (lf 9076743924857162055706) (lf 86441664234464075638292494)) (node (lf 12685058205) (lf 9150296715071022415900) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 9371783759039157452854) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 1157540566243360838) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101716168335497) (lf 918829986596020270) (lf 115459861659686) (lf 101716168335497)) (node (lf 1468220762757849154) (lf 8855401011470265925660) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114587351) (lf 9372062994310682837068) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 91268592222216) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 73733) (lf 3490073) (lf 137448081276936) (lf 73733)) (node (lf 1417261) (lf 954865381221621818) (lf 115460666966066) (lf 1417261)) (node (lf 1044953874766045382) (lf 6862963501421172195358) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1826977) (lf 9372081014206750490710) (lf 1826977) (lf 1826977))) (node (node (lf 5435957263) (lf 3490121) (lf 9076689875064563744782) (lf 5435957263)) (node (lf 1482805) (lf 6715326490739862650896) (lf 9076707920249398837318) (lf 1482805)) (node (lf 5436465225) (lf 9297942731852075089960) (lf 5436465225) (lf 5436465225)) (node (lf 1648386740367253582) (lf 1157536164975558678) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 12416393353) (lf 3342703) (lf 7453223280784909303834) (lf 12416393353)) (node (lf 16711622837) (lf 8043492068447412797464) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 8855274920576303972398) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783927) (lf 11946696754) (lf 17114783927) (lf 17114783927))) (node (node (lf 270361) (lf 774704902311346204) (lf 97867541135396) (lf 270361)) (node (lf 17114325179) (lf 7600842270470639566876) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855819) (lf 9372080996614564446262) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243663455) (lf 1157552661676752978) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 110512261177481) (lf 3178789) (lf 7305586271203111387150) (lf 110512261177481)) (node (lf 3288719399) (lf 1080976068271767619) (lf 8781560004074392862770) (lf 3288719399)) (node (lf 981897982156300426) (lf 7600878300367170224158) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023663) (lf 10805641224) (lf 2023663) (lf 2023663))) (node (node (lf 1466515) (lf 3490127) (lf 84672461881366) (lf 1466515)) (node (lf 16443154597) (lf 9371720687753653223440) (lf 8781695125257353756746) (lf 16443154597)) (node (lf 16174948553) (lf 9371864816135868874792) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 1157522971104264218) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120409073885339) (lf 3375481) (lf 9224119719063502241818) (lf 120409073885339)) (node (lf 103916399648923) (lf 8855274908481676066840) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401685) (lf 9298086850338686091310) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 13288128545) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12080971941) (lf 954849988058832926) (lf 137449960325156) (lf 12080971941)) (node (lf 1056825) (lf 9371765730346996776988) (lf 1056825) (lf 1056825)) (node (lf 8389369933) (lf 8855419042361449857082) (lf 8389369933) (lf 8389369933)) (node (lf 9445881518900173848766) (lf 1157562559026380908) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 5167751185) (lf 3195179) (lf 7453223274187839537166) (lf 5167751185)) (node (lf 1450033) (lf 1144034160575987779) (lf 135253218738246) (lf 1450033)) (node (lf 1695823) (lf 8043681222930297585694) (lf 1695823) (lf 1695823)) (node (lf 16175145129) (lf 747686058359308302) (lf 16175145129) (lf 16175145129))) (node (node (lf 98966516727954) (lf 3539287) (lf 6567788570245471715350) (lf 98966516727954)) (node (lf 101717107957911) (lf 7896044212248988041232) (lf 101717107957911) (lf 101717107957911)) (node (lf 119860996235410) (lf 6862972516317008347180) (lf 119860996235410) (lf 119860996235410)) (node (lf 2007157) (lf 1125988427864424474) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020239958042) (lf 3441021) (lf 137449289236506) (lf 10478164998020239958042)) (node (lf 4094124061) (lf 6346391615862070296604) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 9372080992216517935150) (lf 14564368537) (lf 14564368537)) (node (lf 139654890217690) (lf 15973228654) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 57727112241189) (lf 837764093187670060) (lf 9224317882944665042980) (lf 57727112241189)) (node (lf 1450145) (lf 8043699236229295472668) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 8855392028460266979400) (lf 6376087583) (lf 6376087583)) (node (lf 3260675) (lf 9224047651573859532808) (lf 3260675) (lf 3260675)))) (node (node (node (lf 87420906365067) (lf 3350935) (lf 8781451897892126474254) (lf 87420906365067)) (node (lf 11879686289) (lf 6198808649475800924176) (lf 130857453863016) (lf 11879686289)) (node (lf 114912858267791) (lf 9298122870339612098590) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639371844329504812) (lf 1157555955648282638) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 118209782161559) (lf 3260771) (lf 135249997512726) (lf 118209782161559)) (node (lf 3825655861) (lf 9298239956233342550032) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587207) (lf 9371873825534146887724) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 891803996489564198) (lf 2023543) (lf 2023543))) (node (node (lf 87421577519247) (lf 810727102260609040) (lf 9003056027753991962650) (lf 87421577519247)) (node (lf 16980091037) (lf 6862945485923151052828) (lf 16980091037) (lf 16980091037)) (node (lf 104575551798932480008470554) (lf 9298059833138968330294) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672121417788) (lf 1071965573770756166) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716168319113) (lf 981880382318731310) (lf 134151559610406) (lf 101716168319113)) (node (lf 14430101703) (lf 9150566931048665137180) (lf 14430101703) (lf 14430101703)) (node (lf 17114587295) (lf 9150548944137946316878) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 8781397851398063046664) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 13745036271621) (lf 3277083) (lf 8781541966586139164680) (lf 13745036271621)) (node (lf 499757) (lf 1116994970222878778) (lf 134152364916786) (lf 499757)) (node (lf 8560262142083443769480) (lf 6862972508620426952734) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1810593) (lf 9372081032898448162936) (lf 1810593) (lf 1810593))) (node (node (lf 82209907429036952849072136) (lf 3244363) (lf 9076707889463073259534) (lf 82209907429036952849072136)) (node (lf 11363716799950966136882) (lf 8043492064049366286352) (lf 8781695123058330501190) (lf 11363716799950966136882)) (node (lf 7583965261) (lf 7822239234749645635624) (lf 7583965261) (lf 7583965261)) (node (lf 17114734831) (lf 1062938032812687382) (lf 17114734831) (lf 17114734831))) (node (node (lf 32437673631771) (lf 3457393) (lf 8781388854094412939290) (lf 32437673631771)) (node (lf 1531963) (lf 7379454317788934766616) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 7600959373956556062766) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 909824992068845618) (lf 2039929) (lf 2039929))) (node (node (lf 1319065) (lf 927827290380328988) (lf 8560090981101837107236) (lf 1319065)) (node (lf 12819226783) (lf 8855220867485170778140) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 8043699252721969889338) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186097745982) (lf 1126015366369067090) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 109962438246537) (lf 3326245) (lf 6051225688587089690638) (lf 109962438246537)) (node (lf 7449468943) (lf 981897974504865859) (lf 8781596032871411892274) (lf 7449468943)) (node (lf 1679437) (lf 7379535385880762466334) (lf 1679437) (lf 1679437)) (node (lf 2023591) (lf 1157552656710696968) (lf 2023591) (lf 2023591))) (node (node (lf 14161207443) (lf 3277139) (lf 8781343815899115896854) (lf 14161207443)) (node (lf 65424767508531) (lf 7600842263873569800208) (lf 9224480033421971603530) (lf 65424767508531)) (node (lf 50033618231379) (lf 9298086847040151207976) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 891801247240732698) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120409073901723) (lf 3473785) (lf 8560090975604278968346) (lf 120409073901723)) (node (lf 138001528610995) (lf 8855337958876459368472) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 9298113871936450363438) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 13556596769) (lf 2056315) (lf 2056315))) (node (node (lf 1324087980348211239) (lf 1116979577060089886) (lf 8707755005684329529380) (lf 1324087980348211239)) (node (lf 1564861) (lf 7896044218846057807900) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 9150666026733141884986) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 1126030759531855982) (lf 1056889) (lf 1056889)))) (node (node (node (lf 5167751197) (lf 3326251) (lf 9076536752677232869390) (lf 5167751197)) (node (lf 7583703087) (lf 1144050653250650179) (lf 129755928952906) (lf 7583703087)) (node (lf 43435743043599) (lf 8043699237328807100446) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803273) (lf 10805690382) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 116560313417880) (lf 3539291) (lf 9076545764274534137878) (lf 116560313417880)) (node (lf 135802505322675) (lf 7896107262643771342864) (lf 135802505322675) (lf 135802505322675)) (node (lf 12544308438262711230546) (lf 8855220876281263800364) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727329169461) (lf 11006148641) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 3359103) (lf 8781541976481743814682) (lf 1302559)) (node (lf 4094009373) (lf 6862900449926877265948) (lf 4094009373) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 9372026952319524274228) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139654822838458) (lf 16510099574) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 89464347826477860678582280) (lf 981879282807103532) (lf 9224443983734231646244) (lf 89464347826477860678582280)) (node (lf 581699) (lf 8043708243428550230044) (lf 581699) (lf 581699)) (node (lf 8523604047) (lf 9298239987019668127816) (lf 8523604047) (lf 8523604047)) (node (lf 3326211) (lf 84671522357256) (lf 3326211) (lf 3326211)))) (node (node (node (lf 113811198713999) (lf 3473729) (lf 115458251046926) (lf 113811198713999)) (node (lf 16174686353) (lf 7379400270195359711248) (lf 130857722298476) (lf 16174686353)) (node (lf 131406606491851) (lf 9298140884738121613342) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507057627309) (lf 1157562552718147598) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963857191877664914) (lf 3211625) (lf 8781541974282720559126) (lf 963857191877664914)) (node (lf 3825639465) (lf 6346382606463792283672) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 9372080991117006307372) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 945847192018108454) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 122608365592731) (lf 963849490866397200) (lf 9224434971037418749978) (lf 122608365592731)) (node (lf 4228341807) (lf 7895963154052764991516) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439179) (lf 9298086854736732602422) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 1126008769299300422) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6789194545579406164104) (lf 1144009971319988270) (lf 8781541983078813581350) (lf 6789194545579406164104)) (node (lf 57730333745223) (lf 9372026939125384740892) (lf 57730333745223) (lf 57730333745223)) (node (lf 778273) (lf 9372062995410194464846) (lf 778273) (lf 778273)) (node (lf 3440913) (lf 7453286321284087955464) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 40134925950981) (lf 3391773) (lf 8781596009781667708936) (lf 40134925950981)) (node (lf 130304812884133) (lf 954873077803057219) (lf 7748524321546269409330) (lf 130304812884133)) (node (lf 1486230763086635074) (lf 8043564129339985739806) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 2105553) (lf 134151224172660) (lf 2105553) (lf 2105553))) (node (node (lf 114910844559497) (lf 3391821) (lf 9224317870850037137422) (lf 114910844559497)) (node (lf 103915996995749) (lf 7600815242275805528080) (lf 9076870049835984470086) (lf 103915996995749)) (node (lf 7583965201) (lf 9297978760649094119464) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735727) (lf 1157559254720086038) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1270046982769180699) (lf 3178869) (lf 6567788572444494970906) (lf 1270046982769180699)) (node (lf 67624059232283) (lf 7527046284777389129752) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116066455) (lf 9150485876150976970798) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 1157552659529269298) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29139809902597) (lf 756691603313459230) (lf 108862657576996) (lf 29139809902597)) (node (lf 516153) (lf 8043591149838238384156) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 9298086856935755857978) (lf 1810525) (lf 1810525)) (node (lf 140204578889919) (lf 1157559260223012968) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13624270987) (lf 3260711) (lf 7305604285601620901902) (lf 13624270987)) (node (lf 105015105872015) (lf 1144027563506122819) (lf 9076861031641613434930) (lf 105015105872015)) (node (lf 12249124504285802504266) (lf 8043618172535514284062) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 66528037642313) (lf 1107974028146950152) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12147957907) (lf 3391829) (lf 6567779563046216957974) (lf 12147957907)) (node (lf 65424633258007) (lf 9297942718657935556624) (lf 9224480053213180903534) (lf 65424633258007)) (node (lf 1522266157712302146) (lf 9298113868637915480104) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 132507192107185) (lf 1157540563290570778) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8043492070650799079562) (lf 3219847) (lf 108861986488346) (lf 8043492070650799079562)) (node (lf 1126004373065261234) (lf 7896161310237346398232) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973286937) (lf 9298122879135705120814) (lf 5973286937) (lf 5973286937)) (node (lf 69827243499579) (lf 14094180434) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100617059377319) (lf 837761894164414504) (lf 9224263839749136498724) (lf 100617059377319)) (node (lf 2105535) (lf 9297996768450533867548) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 9372080998813587701818) (lf 14832803997) (lf 14832803997)) (node (lf 2105593) (lf 1157562559697469558) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1171471) (lf 3227955) (lf 7305658328797149446158) (lf 1171471)) (node (lf 3288670225) (lf 6715299469142098378768) (lf 137452510462026) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 9298086841542593069086) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1117024664621220008) (lf 909815644944941070) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 47832447000599) (lf 3440993) (lf 9076599807470062682134) (lf 47832447000599)) (node (lf 135802505322647) (lf 7600977371862391160848) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771155) (lf 9371765739143089799212) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028021) (lf 1157559255659610148) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 34636696870927) (lf 3473791) (lf 8560235090792355086362) (lf 34636696870927)) (node (lf 12685107373) (lf 7822131141761518780444) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 8043618185729653817398) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732019293) (lf 16778272890) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 92919941079177) (lf 1144008871808360492) (lf 7453286337776762372134) (lf 92919941079177)) (node (lf 47834058006599) (lf 8043735265026314502172) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070927) (lf 9298086866831360507980) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 90169080578056) (lf 3482023) (lf 3482023)))) (node (node (node (lf 113811198828687) (lf 3211591) (lf 134149948997646) (lf 113811198828687)) (node (lf 168229171789875) (lf 8043483056850111528976) (lf 134156391448686) (lf 168229171789875)) (node (lf 8781650092566125297862) (lf 9372080983420424912926) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957301805228) (lf 1157516373765963798) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1253401) (lf 3195245) (lf 9076707893861119770646) (lf 1253401)) (node (lf 8120639529) (lf 7822122132363240767512) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151126) (lf 8855256906177794457646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1684415537855774774) (lf 1071947981584711718) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7010483411371519295630) (lf 1143993478645571600) (lf 6567788577942053109796) (lf 7010483411371519295630)) (node (lf 4228309023) (lf 6420241642551826022428) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 8855401025763917086774) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527037) (lf 1044946175029739594) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8560118009301034123400) (lf 954863182198366262) (lf 9076707902657212792870) (lf 8560118009301034123400)) (node (lf 12101532530700077023240) (lf 7379454321087469649950) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1056857) (lf 9371909876321398472788) (lf 1056857) (lf 1056857)) (node (lf 3211543) (lf 108860778528776) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 17314627588) (lf 3408153) (lf 130851011411976) (lf 17314627588)) (node (lf 19998818348) (lf 900822184887869498) (lf 9224443984833743274022) (lf 19998818348)) (node (lf 128106595147913) (lf 8855193846986918133790) (lf 128106595147913) (lf 128106595147913)) (node (lf 1827033) (lf 9150666042126304673878) (lf 1827033) (lf 1827033))) (node (node (lf 927837191354310794) (lf 3375433) (lf 8560181040999756775438) (lf 927837191354310794)) (node (lf 100067639189650) (lf 6198817656675055681552) (lf 7748542346939895201862) (lf 100067639189650)) (node (lf 8781650092016033906830) (lf 7895990182247599030312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574767) (lf 891801246972297238) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12416393367) (lf 3244399) (lf 6567779565245240213530) (lf 12416393367)) (node (lf 16711622839) (lf 7379409281792660979736) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 7600896323561772761134) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 1125991177113255974) (lf 16712130743) (lf 16712130743))) (node (node (lf 1318945) (lf 1116976278525206552) (lf 8781397866791225835556) (lf 1318945)) (node (lf 12819325111) (lf 9371720694350722990108) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356811) (lf 9298239977124063477814) (lf 138003676356811) (lf 138003676356811)) (node (lf 2089087) (lf 1107996569813041226) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205143287027277828) (lf 3440927) (lf 6124994650483552600078) (lf 9740205143287027277828)) (node (lf 129754989961380) (lf 1135017065582231619) (lf 9224263847445717893170) (lf 129754989961380)) (node (lf 120410282221707) (lf 6863008537417445982238) (lf 120410282221707) (lf 120410282221707)) (node (lf 2023657) (lf 747686057956655112) (lf 2023657) (lf 2023657))) (node (node (lf 936845490254913672) (lf 3408207) (lf 6051225692985136201750) (lf 936845490254913672)) (node (lf 12416622757) (lf 6862963493724590800912) (lf 9002956974950468698186) (lf 12416622757)) (node (lf 14027432137) (lf 7896107275837910876200) (lf 14027432137) (lf 14027432137)) (node (lf 140203773255855) (lf 1157515274522755098) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 102814874558611) (lf 3277175) (lf 8707610884998695272474) (lf 102814874558611)) (node (lf 8254873651) (lf 9297978751853001097240) (lf 8254873651) (lf 8254873651)) (node (lf 9076798002144061472918) (lf 8043708253324154880046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554777) (lf 1107983375673507890) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 98967590600869) (lf 900806791725080606) (lf 130852890460196) (lf 98967590600869)) (node (lf 499761) (lf 8043600157037493141532) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 9150548933142830039098) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 1157559260491448428) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 5167521797) (lf 3506473) (lf 6567779558648170446862) (lf 5167521797)) (node (lf 1071961176731410574) (lf 1144031961552699459) (lf 129755660517446) (lf 1071961176731410574)) (node (lf 1062970472298815690) (lf 7600959365160463040542) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1621361844068098088) (lf 725164211931660302) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 14295474329) (lf 3359063) (lf 8781388851895389683734) (lf 14295474329)) (node (lf 93696104730989123407855638) (lf 9297978747454954586128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119861130461395) (lf 9298239969427482083368) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818464107209818288) (lf 1157555956453589018) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1286173) (lf 3375485) (lf 130852219371546) (lf 1286173)) (node (lf 1548349) (lf 9372026936926361485336) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 9298239972726016966702) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140443) (lf 15838576673) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1384489) (lf 1134999473396146216) (lf 8560235096289913225252) (lf 1384489)) (node (lf 1515697) (lf 8043681221830785957916) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 9298086864632337252424) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 7305586267904576503816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1216014782356914191) (lf 3424565) (lf 97866064740366) (lf 1216014782356914191)) (node (lf 11879702673) (lf 7895891089861657165840) (lf 135254024044626) (lf 11879702673)) (node (lf 114912858300615) (lf 9298113863140357341214) (lf 114912858300615) (lf 114912858300615)) (node (lf 68726792233005) (lf 1157552657113350158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615582834835) (lf 3162467) (lf 129752439291926) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 8855391997673941401616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443449557) (lf 8043699245025388494892) (lf 16443449557) (lf 16443449557)) (node (lf 136355885252788) (lf 11141390374) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 86441664369572614550798358) (lf 711647910458277904) (lf 9224317877447106904090) (lf 86441664369572614550798358)) (node (lf 16980091061) (lf 9297870667660967264284) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 7896107283534492270646) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419804) (lf 1157552660871446598) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 128104447402121) (lf 927837185984978990) (lf 127554489745446) (lf 128104447402121)) (node (lf 118211393167559) (lf 9298122869240100470812) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038111) (lf 9372081008709192351820) (lf 14967038111) (lf 14967038111)) (node (lf 3244301) (lf 7305658325498614562824) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 2483101701) (lf 3522841) (lf 7453376393276635529224) (lf 2483101701)) (node (lf 401453) (lf 963872580610580538) (lf 127555295051826) (lf 401453)) (node (lf 972891882211819656) (lf 7527046288075924013086) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810649) (lf 9372026973210245202010) (lf 1810649) (lf 1810649))) (node (node (lf 3288473609) (lf 3539273) (lf 9224263827654508593166) (lf 3288473609)) (node (lf 64325255864371) (lf 6862900443329807499280) (lf 8560235114981610897478) (lf 64325255864371)) (node (lf 7583965263) (lf 9371729708147047514152) (lf 7583965263) (lf 7583965263)) (node (lf 1648386740367253550) (lf 1157540563022135318) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14563877001) (lf 3375473) (lf 7748371185964799000602) (lf 14563877001)) (node (lf 12416524441) (lf 9297870665461944008728) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068499) (lf 9150422825756193669166) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310192311) (lf 11946434610) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270353) (lf 783712101566103580) (lf 7305712384087305895972) (lf 270353)) (node (lf 12819292335) (lf 7822203199355556839452) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 7600959380553625829434) (lf 120410684874907) (lf 120410684874907)) (node (lf 69826975227999) (lf 1157554860700041298) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 110512261243017) (lf 3195173) (lf 7453160223793056235534) (lf 110512261243017)) (node (lf 61026184060967) (lf 1135019264605519939) (lf 9076707909254282559538) (lf 61026184060967)) (node (lf 113263389532298) (lf 7896026205547059920926) (lf 113263389532298) (lf 113263389532298)) (node (lf 1958087) (lf 9127862280) (lf 1958087) (lf 1958087))) (node (node (lf 1728659) (lf 3539279) (lf 7305604289999667413014) (lf 1728659)) (node (lf 9002857885867424759972) (lf 6862972500923845558288) (lf 9076843030437243453514) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 7822347321140702724136) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946257) (lf 10335035418) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120407194820755) (lf 3408249) (lf 97866870046746) (lf 120407194820755)) (node (lf 138001394393267) (lf 7600959361861928157208) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401673) (lf 9371873826633658515502) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 13288874054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12081004709) (lf 963857187447791646) (lf 7453376408669798318116) (lf 12081004709)) (node (lf 401441) (lf 7379535384781250838556) (lf 401441) (lf 401441)) (node (lf 8389369885) (lf 9150566947541339553850) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 1157559260625666158) (lf 2105473) (lf 2105473)))) (node (node (node (lf 3020136453) (lf 3244331) (lf 7748371179367729233934) (lf 3020136453)) (node (lf 3288719405) (lf 1117024657037197379) (lf 137452242026566) (lf 3288719405)) (node (lf 44535523106831) (lf 8855337962174994251806) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712016073) (lf 1157516373229092878) (lf 16712016073) (lf 16712016073))) (node (node (lf 116558702772370) (lf 3359067) (lf 91269531746326) (lf 116558702772370)) (node (lf 101717107859607) (lf 8043618164838932889616) (lf 101717107859607) (lf 101717107859607)) (node (lf 119861130453138) (lf 7527055302971760164908) (lf 119861130453138) (lf 119861130453138)) (node (lf 68727597867093) (lf 1157562553523453978) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12684861595) (lf 3473789) (lf 7748524308352129875994) (lf 12684861595)) (node (lf 8389107771) (lf 6420178592157042720796) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 9371765743541136310324) (lf 16711885001) (lf 16711885001)) (node (lf 139654890217658) (lf 17248927854) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 57727649128487) (lf 900814488306475052) (lf 8781695104366632828964) (lf 57727649128487)) (node (lf 2105521) (lf 9371864809538799108124) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 9298113886230101524552) (lf 6376054863) (lf 6376054863)) (node (lf 3285391) (lf 6051225685288554807304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 96216999387275) (lf 3375425) (lf 9076599803072016171022) (lf 96216999387275)) (node (lf 16174686381) (lf 6420169578360718196752) (lf 134155988795496) (lf 16174686381)) (node (lf 122609439695047) (lf 9371909846634584522782) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639378441399271468) (lf 1157559254183215118) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 118209782145171) (lf 3309923) (lf 137449020801046) (lf 118209782145171)) (node (lf 3825655849) (lf 9372026932528314974224) (lf 3825655849) (lf 3825655849)) (node (lf 52232641470535) (lf 7896161321232462676012) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827109511255) (lf 1157533967026012198) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 105014032031895) (lf 837748700024881168) (lf 9076843004048964386842) (lf 105014032031895)) (node (lf 9298010295745849426076) (lf 7379454319987958022172) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 104576584825608357357961242) (lf 9371846809433940754486) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 1157555959406379078) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 128105521160357) (lf 1080959575597277230) (lf 135251071254566) (lf 128105521160357)) (node (lf 117661570236615) (lf 9298140883638609985564) (lf 117661570236615) (lf 117661570236615)) (node (lf 778333) (lf 9371909873022863589454) (lf 778333) (lf 778333)) (node (lf 3293455) (lf 9076545756577952743432) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 22541129293829) (lf 3293467) (lf 9076689871766028861448) (lf 22541129293829)) (node (lf 892973) (lf 1135009369000796218) (lf 135251876560946) (lf 892973)) (node (lf 1044953874766045320) (lf 7379481342685233922078) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1777873) (lf 88520216551438) (lf 1777873) (lf 1777873))) (node (node (lf 97316511015049) (lf 3260747) (lf 9224281842053018107918) (lf 97316511015049)) (node (lf 11363716799950966136868) (lf 9297870661063897497616) (lf 8781713137456840015942) (lf 11363716799950966136868)) (node (lf 5436448785) (lf 7896026211044618059816) (lf 5436448785) (lf 5436448785)) (node (lf 16175194319) (lf 1071945232067444758) (lf 16175194319) (lf 16175194319))) (node (node (lf 50029859676187) (lf 3482023) (lf 9002749782979330211866) (lf 50029859676187)) (node (lf 4094124083) (lf 8855193843688383250456) (lf 4094124083) (lf 4094124083)) (node (lf 135804116164759) (lf 7822320302841473335342) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393833) (lf 1157536166854606898) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319057) (lf 981870486714081308) (lf 8781451909986754379812) (lf 1319057)) (node (lf 17114325167) (lf 9297942725255005323292) (lf 17114325167) (lf 17114325167)) (node (lf 8191345281055680184474) (lf 9298077849736501100602) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711701987074490430) (lf 1157562557281550418) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 109962438312073) (lf 3162407) (lf 6125012664882062114830) (lf 109962438312073)) (node (lf 61026049777679) (lf 1080977167783411779) (lf 9224317890641246437426) (lf 61026049777679)) (node (lf 5436448843) (lf 7527109338470707314718) (lf 5436448843) (lf 5436448843)) (node (lf 1630375) (lf 1071945231127920648) (lf 1630375) (lf 1630375))) (node (node (lf 12013756563) (lf 3293523) (lf 9076491721079005593622) (lf 12013756563)) (node (lf 34638307680295) (lf 7895990169053459496976) (lf 8781695129655400267858) (lf 34638307680295)) (node (lf 12470404365078758056002) (lf 9371873823335123632168) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 111225898279994892218925104) (lf 1157533966220705818) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120409073868947) (lf 3506553) (lf 8707664928194223816730) (lf 120409073868947)) (node (lf 138001528610971) (lf 9298059816646293913624) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 9371900848231422787630) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979483) (lf 13557309514) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 161631296618535) (lf 1144001175226966046) (lf 8781541981979301953572) (lf 161631296618535)) (node (lf 1564857) (lf 8043618171436002656284) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 9298239979323086733370) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 1157562559160598638) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1206988891270283268) (lf 3359023) (lf 9224110705267177717774) (lf 1206988891270283268)) (node (lf 3288703017) (lf 1144052852273938499) (lf 130855440597066) (lf 3288703017)) (node (lf 61028197556239) (lf 7896134291938117009438) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905372803241) (lf 17248141326) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237015) (lf 3318163) (lf 97866601611286) (lf 1237015)) (node (lf 100617327796375) (lf 8043681215233716191248) (lf 100617327796375) (lf 100617327796375)) (node (lf 1531274456747122770) (lf 9297942734051098345516) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1675407239156768820) (lf 11007172644) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 17044242358287) (lf 3383707) (lf 9002902905366661087258) (lf 17044242358287)) (node (lf 8389107757) (lf 7379409283991684235292) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 7379535399074901999670) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 17248993398) (lf 2072701) (lf 2072701))) (node (node (lf 89464347826477860678565896) (lf 1080958476085649452) (lf 9224480012531250675748) (lf 89464347826477860678565896)) (node (lf 614467) (lf 8855364982673246896156) (lf 614467) (lf 614467)) (node (lf 6375989279) (lf 9372081006510169096264) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 7305604282303086018568) (lf 3350935) (lf 3350935)))) (node (node (node (lf 96217938911371) (lf 3506497) (lf 127552879132686) (lf 96217938911371)) (node (lf 1466419) (lf 7600761199080276983824) (lf 134156257230956) (lf 1466419)) (node (lf 122609439694991) (lf 9371927861033094037534) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127393965) (lf 725164212468531222) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386017198226) (lf 3309929) (lf 9076689879462610255894) (lf 963870386017198226)) (node (lf 3825639449) (lf 6715317487938654404632) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 6863008546213539004462) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684415537923154006) (lf 1157540564095877158) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 105014031999119) (lf 981863889644314640) (lf 9076870025646728658970) (lf 105014031999119)) (node (lf 4228341791) (lf 8043537106642709839900) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139091) (lf 8855392018564662329398) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 1157562556476244038) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8560118009301034123428) (lf 819754092724666420) (lf 9224263840848648126502) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 9372080982320913285148) (lf 57729259986953) (lf 57729259986953)) (node (lf 761945) (lf 9372081009808703979598) (lf 761945) (lf 761945)) (node (lf 3457297) (lf 7748434226463977652232) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 22541666230281) (lf 3440925) (lf 9076743914961557405704) (lf 22541666230281)) (node (lf 103365905588388) (lf 963880277192015939) (lf 8560181060790966075442) (lf 103365905588388)) (node (lf 1486237360156401730) (lf 8855220868584682405918) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1712289) (lf 137449759055994) (lf 1712289) (lf 1712289))) (node (node (lf 792721505079378056) (lf 3440973) (lf 8781695092272004923406) (lf 792721505079378056)) (node (lf 12685058227) (lf 7895963147455695224848) (lf 9224444002425929318470) (lf 12685058227)) (node (lf 14027448525) (lf 9371765736944066543656) (lf 14027448525) (lf 14027448525)) (node (lf 132507191861423) (lf 1107974029086474262) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1270064574955225115) (lf 3277173) (lf 91269800181786) (lf 1270064574955225115)) (node (lf 4228341811) (lf 7600842268271616311320) (lf 4228341811) (lf 4228341811)) (node (lf 9076798002144061571270) (lf 9298059828740921819182) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 1157554858552557618) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29140078338053) (lf 774706001822973982) (lf 111061680865316) (lf 29140078338053)) (node (lf 516145) (lf 6863008536317934354460) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 9371873833230728282170) (lf 6241869909) (lf 6241869909)) (node (lf 140204578824415) (lf 1157560359734657128) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13624369291) (lf 3309863) (lf 8781343811501069385742) (lf 13624369291)) (node (lf 131403384938639) (lf 1080980466318344259) (lf 9076870038840868192306) (lf 131403384938639)) (node (lf 130306155323595) (lf 8855274911780210950174) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642281) (lf 1157560353292206088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14295441555) (lf 3424597) (lf 90170020102166) (lf 14295441555)) (node (lf 65425170161703) (lf 9371729694952907980816) (lf 65425170161703) (lf 65425170161703)) (node (lf 1522266157846519874) (lf 9371900844932887904296) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 132507057856689) (lf 1044919782924886042) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8043618172539944263826) (lf 3244411) (lf 111061009776666) (lf 8043618172539944263826)) (node (lf 9224227824150620029082) (lf 8855392002071987912728) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 9371909855430677545006) (lf 8120901657) (lf 8120901657)) (node (lf 1702429936701104218) (lf 14093918290) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 11745435815) (lf 900812289283219496) (lf 7748542328248197529636) (lf 11745435815)) (node (lf 1548473) (lf 9371783744745506291740) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 9371864833728054919240) (lf 16980353229) (lf 16980353229)) (node (lf 2105585) (lf 78074452492296) (lf 2105585) (lf 2105585)))) (node (node (node (lf 25840603766799) (lf 3277107) (lf 7453232281387094294542) (lf 25840603766799)) (node (lf 7583703081) (lf 7379382255796850196496) (lf 127557442535506) (lf 7583703081)) (node (lf 100949364581849158054887438) (lf 9371873817837565493278) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941613) (lf 1157536164438687758) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 3473761) (lf 108861718052886) (lf 47832447049751)) (node (lf 135801968320663) (lf 8043699229632225706000) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368595) (lf 7527109346167288709164) (lf 14564368595) (lf 14564368595)) (node (lf 136905641074869) (lf 1107975676944629796) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 52228882915343) (lf 3506559) (lf 8707809043382299934746) (lf 52228882915343)) (node (lf 12685107357) (lf 7895918118056491204636) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 8855274924974350483510) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732019261) (lf 909835987185123398) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 128104447402149) (lf 819750794189783086) (lf 7748434242956652068902) (lf 128104447402149)) (node (lf 12027664488512367419458) (lf 8855392004271011168284) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587355) (lf 9371900864724097204300) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 7305649318299359805448) (lf 3514795) (lf 3514795)))) (node (node (node (lf 783713206245908618) (lf 3227975) (lf 135249460641806) (lf 783713206245908618)) (node (lf 168229171806259) (lf 8855139796094808195088) (lf 135255903092846) (lf 168229171806259)) (node (lf 8191291231262545068174) (lf 6715398561528040243240) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554371571884) (lf 801729254424723478) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 10330573028833030774806) (lf 3244397) (lf 8560235088593331830806) (lf 10330573028833030774806)) (node (lf 8120639513) (lf 8043483061248158040088) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215052822) (lf 9150404811357684154414) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114800375) (lf 1157555957258895398) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191075032088930599054) (lf 711652308504789016) (lf 91270471270436) (lf 8191075032088930599054)) (node (lf 8523341879) (lf 6862963500321660567580) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139035) (lf 9150548930943806783542) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513900345131196) (lf 1157552661139882058) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8560118009301034107016) (lf 1080963973643788342) (lf 9224281855247157641254) (lf 8560118009301034107016)) (node (lf 99135754527527676485877768) (lf 7600815249972386922526) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1056849) (lf 9298239993616737894484) (lf 1056849) (lf 1056849)) (node (lf 3277079) (lf 111059801817096) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 1204363) (lf 3424537) (lf 134149546344456) (lf 1204363)) (node (lf 19998916652) (lf 918836583665786938) (lf 108863597101106) (lf 19998916652)) (node (lf 128107132035209) (lf 9297915704756752678942) (lf 128107132035209) (lf 128107132035209)) (node (lf 1827025) (lf 9298239994716249522262) (lf 1827025) (lf 1827025))) (node (node (lf 1187857) (lf 3424585) (lf 8707754993589701623822) (lf 1187857)) (node (lf 102266662445202) (lf 6346391609265000529936) (lf 8560199086184591867974) (lf 102266662445202)) (node (lf 1712209) (lf 8855220874082240544808) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 1157533965952270358) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14563877015) (lf 3285391) (lf 90170288537626) (lf 14563877015)) (node (lf 12416622761) (lf 7600770210677578252312) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 7896044228741662457902) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775308983) (lf 1157562554328760358) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270367) (lf 1143997876692082712) (lf 9076545771971115532324) (lf 270367)) (node (lf 12819325103) (lf 6862972507520915324956) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 9372026953419035902006) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243729007) (lf 1157560357721391178) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 92919001391241) (lf 3490079) (lf 6567716508253387145230) (lf 92919001391241)) (node (lf 1062952877965025444) (lf 1144024264971190339) (lf 7748542335944778924082) (lf 1062952877965025444)) (node (lf 120410416439435) (lf 7379517371482252951582) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908935) (lf 801729253485199368) (lf 1908935) (lf 1908935))) (node (node (lf 1237139) (lf 3440975) (lf 6125012669280108625942) (lf 1237139)) (node (lf 12685058213) (lf 7527046280379342618640) (lf 9076743951245441122378) (lf 12685058213)) (node (lf 16174948557) (lf 8855337967672552390696) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788145326) (lf 747686059164614682) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 102814874558603) (lf 3309943) (lf 8781397861293667696666) (lf 102814874558603)) (node (lf 67623924949019) (lf 9371765728147973521432) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798001593970114710) (lf 8855364992568851546158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238745) (lf 1157560356110778418) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 98967590600869) (lf 918821190502998046) (lf 134151425392676) (lf 98967590600869)) (node (lf 1056829) (lf 8855256896282189807644) (lf 1056829) (lf 1056829)) (node (lf 8389369941) (lf 9298122885732774887482) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 1157560360003092588) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 3020136465) (lf 3522857) (lf 90169483231246) (lf 3020136465)) (node (lf 8781505959783715618958) (lf 1080983764853276739) (lf 130855172161606) (lf 8781505959783715618958)) (node (lf 129757137707210) (lf 7822320294045380313118) (lf 129757137707210) (lf 129757137707210)) (node (lf 1621361843598065704) (lf 1157509776159227918) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 14295670937) (lf 3424599) (lf 9076536757075279380502) (lf 14295670937)) (node (lf 93696104730989123407757334) (lf 9371765723749927010320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 981902380739747986) (lf 9372026945722454507560) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9445818464106941382832) (lf 1157559254988521498) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 4093878299) (lf 3391869) (lf 134150754304026) (lf 4093878299)) (node (lf 4094124085) (lf 9372080980121890029592) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 9372026949020989390894) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 15839010924) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 26940786663461) (lf 1144006672785104936) (lf 8781596025174830497828) (lf 26940786663461)) (node (lf 1515681) (lf 8855337961075482624028) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 9371873840927309676616) (lf 6376087631) (lf 6376087631)) (node (lf 3227907) (lf 7748308125674411048968) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1216014783430656015) (lf 3359031) (lf 7305712371992677990414) (lf 1216014783430656015)) (node (lf 16174686383) (lf 9297843639466133225488) (lf 137453047332946) (lf 16174686383)) (node (lf 131405666967755) (lf 8043744273325080887326) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639378441600868428) (lf 1157554856136638478) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 100615985504407) (lf 3195235) (lf 130851950936086) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 9298113855443775946768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854716114) (lf 9371864818334892130348) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138554908508340) (lf 11141128230) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 86441664369572614550798350) (lf 774698305241579536) (lf 8707908122574102265882) (lf 86441664369572614550798350)) (node (lf 12684992669) (lf 9371657643955939688476) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 8855337975369133785142) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 1062958374515998790) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318121808009) (lf 954858784151855150) (lf 129753513033766) (lf 97318121808009)) (node (lf 13893181639) (lf 9371909845535072895004) (lf 13893181639) (lf 13893181639)) (node (lf 17114587343) (lf 8855392031758801862734) (lf 17114587343) (lf 17114587343)) (node (lf 3293453) (lf 7748380183268449107976) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 303109) (lf 3195163) (lf 7748524298456525225992) (lf 303109)) (node (lf 368677) (lf 981886979388497978) (lf 129754318340146) (lf 368677)) (node (lf 1044949476249747592) (lf 8043555122140730982430) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1810641) (lf 9372063014101892137072) (lf 1810641) (lf 1810641))) (node (node (lf 5435957257) (lf 3162443) (lf 8560199055398266290190) (lf 5435957257)) (node (lf 64325524299827) (lf 7379409277394614468624) (lf 8781596043866528170054) (lf 64325524299827)) (node (lf 5436465169) (lf 6863008542915004121128) (lf 5436465169) (lf 5436465169)) (node (lf 1648379043718479918) (lf 1044923634303172630) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7969822190145161576584) (lf 3408241) (lf 8560027925209495666714) (lf 7969822190145161576584)) (node (lf 16711622825) (lf 9371657641756916432920) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631447) (lf 9297996778346138517550) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 891810593559330866) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319071) (lf 837755297094647836) (lf 7453286336677250744356) (lf 1319071)) (node (lf 12819292319) (lf 7895990175650529263644) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855771) (lf 8043681238323460374586) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634747966) (lf 1157555960211685458) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 92369178460297) (lf 3227941) (lf 9076473702282449567758) (lf 92369178460297)) (node (lf 3154436111) (lf 1144026463994478659) (lf 9224281861844227407922) (lf 3154436111)) (node (lf 119860459298954) (lf 8043600158137004769310) (lf 119860459298954) (lf 119860459298954)) (node (lf 1958055) (lf 891801246032773128) (lf 1958055) (lf 1958055))) (node (node (lf 10403111059) (lf 3195219) (lf 7748326147769501958166) (lf 10403111059)) (node (lf 1499191) (lf 7379481334988652527632) (lf 9076870052035007725642) (lf 1499191)) (node (lf 16174948497) (lf 7896134297435675148328) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913489) (lf 10805788698) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 102815008776331) (lf 3424633) (lf 7305712378589747757082) (lf 102815008776331)) (node (lf 138001394393243) (lf 7822320290746845429784) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 7896161322331974303790) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 13288611910) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1368103) (lf 981871586225709086) (lf 7748524313849688014884) (lf 1368103)) (node (lf 1056817) (lf 7527109337371195686940) (lf 1056817) (lf 1056817)) (node (lf 14832853205) (lf 9298140900131284402234) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 1108016361022341230) (lf 1056895) (lf 1056895)))) (node (node (node (lf 5167620101) (lf 3260715) (lf 8560027918612425900046) (lf 5167620101)) (node (lf 3288719401) (lf 1135039055815114819) (lf 115462277578826) (lf 3288719401)) (node (lf 52232104534087) (lf 9298059819944828796958) (lf 52232104534087) (lf 52232104534087)) (node (lf 16712016041) (lf 801729253887852558) (lf 16712016041) (lf 16712016041))) (node (node (lf 116560313385106) (lf 3391835) (lf 7748380190965030502422) (lf 116560313385106)) (node (lf 105015642841255) (lf 7600959357463881646096) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 7600842279266732589100) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 1157516374705487908) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14832345243) (lf 3506557) (lf 8560181047596826542106) (lf 14832345243)) (node (lf 4094074909) (lf 6641539521041959993372) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 8043618184630142189620) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663316666) (lf 16375881844) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 57727112241161) (lf 918828887084392492) (lf 9076843009546522525732) (lf 57727112241161)) (node (lf 2105505) (lf 7822347314543632957468) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 8855401035659521736776) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 6125012661583527231496) (lf 3293443) (lf 3293443)))) (node (node (node (lf 113809185431691) (lf 3408193) (lf 108861181181966) (lf 113809185431691)) (node (lf 11879653521) (lf 6715317483540607893520) (lf 135255500439656) (lf 11879653521)) (node (lf 131405532717255) (lf 8855419026968287068190) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091597) (lf 1107974028549603342) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782210711) (lf 3342691) (lf 7453376400973216923670) (lf 118209782210711)) (node (lf 3825655833) (lf 9372080975723843518480) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 9298140892434703007788) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 909818394999078950) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 105014032031887) (lf 900799095143686160) (lf 9224416956638909235226) (lf 105014032031887)) (node (lf 1564735) (lf 7600815248872875294748) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 9371864823832450269238) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 1107994370789785670) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128104447385737) (lf 1116988373153112110) (lf 137450094542886) (lf 128104447385737)) (node (lf 1646665) (lf 9371927859933582409756) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 9298239990318203011150) (lf 778329) (lf 778329)) (node (lf 3326223) (lf 97865662087176) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 40133315338245) (lf 3326235) (lf 7748542312855034740744) (lf 40133315338245)) (node (lf 7315234853) (lf 1144016568389754938) (lf 137450899849266) (lf 7315234853)) (node (lf 1663051) (lf 7600842271570151194654) (lf 1663051) (lf 1663051)) (node (lf 2105561) (lf 1319041) (lf 2105561) (lf 2105561))) (node (node (lf 114908697059465) (lf 3293515) (lf 8560235084195285319694) (lf 114908697059465)) (node (lf 101716973740197) (lf 6715371526736136437776) (lf 9224434995226674561094) (lf 101716973740197)) (node (lf 7583965257) (lf 8855256902879259574312) (lf 7583965257) (lf 7583965257)) (node (lf 16175194287) (lf 1157555956185153558) (lf 16175194287) (lf 16175194287))) (node (node (lf 50031738724379) (lf 3506545) (lf 9076536759274302636058) (lf 50031738724379)) (node (lf 33539064487963) (lf 9297915701458217795608) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804653068487) (lf 7896107279136445759534) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440295481) (lf 1157540564901183538) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351717) (lf 1080949679992627228) (lf 9076599815166644076580) (lf 1351717)) (node (lf 17114325151) (lf 9371729701549977747484) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675162) (lf 8043708259921224646714) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578889967) (lf 1157554862176436328) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 900812294652559497) (lf 3211559) (lf 6567734522651896659982) (lf 900812294652559497)) (node (lf 91277957943850287122137102) (lf 1117005965339246659) (lf 8781695112063214223410) (lf 91277957943850287122137102)) (node (lf 6241755211) (lf 7600896314765679738910) (lf 6241755211) (lf 6241755211)) (node (lf 1108016365787725990) (lf 1098966828892192776) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 14161240211) (lf 3342675) (lf 9224065673668950442006) (lf 14161240211)) (node (lf 30239992635415) (lf 8043564121643404345360) (lf 9076843034835289964626) (lf 30239992635415)) (node (lf 12470404365078758056002) (lf 7896161319033439420456) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 132507192107241) (lf 909815645750247450) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120409073868939) (lf 3539321) (lf 8781451904489196240922) (lf 120409073868939)) (node (lf 138001260109979) (lf 7822347312344609701912) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973385241) (lf 8855401021365870575662) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979451) (lf 13557047370) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 161631833489447) (lf 774711499381112872) (lf 9002902910864219226148) (lf 161631833489447)) (node (lf 1564849) (lf 8855274910680699322396) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 9372026955618059157562) (lf 14832804045) (lf 14832804045)) (node (lf 2105599) (lf 1157562559563251828) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1207006483456327684) (lf 3162419) (lf 6567788565847425204238) (lf 1207006483456327684)) (node (lf 3288702993) (lf 5756068777307456864272) (lf 134153975529546) (lf 3288702993)) (node (lf 61028197523471) (lf 8043708244528061857822) (lf 61028197523471) (lf 61028197523471)) (node (lf 132506789159081) (lf 891801246435426318) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 30238650343447) (lf 3375457) (lf 7305712376390724501526) (lf 30238650343447)) (node (lf 135801968418967) (lf 8855337954478412857360) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262711230546) (lf 9371729710346070769708) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1675405039931916340) (lf 945846092506480676) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 34636696870935) (lf 3408255) (lf 9076689881661633511450) (lf 34636696870935)) (node (lf 8389107741) (lf 7526983236581629083676) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278171) (lf 7600896327959819272246) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084845) (lf 16778215457) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 97318121824421) (lf 1116987273641484332) (lf 97867675353126) (lf 97318121824421)) (node (lf 680003) (lf 9298086840443081441308) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 8043708269816829296716) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 8559982879317617229832) (lf 3416479) (lf 3416479)))) (node (node (node (lf 113810124955787) (lf 3522881) (lf 129751902421006) (lf 113810124955787)) (node (lf 32439284441139) (lf 7822122127965194256400) (lf 135255768875116) (lf 32439284441139)) (node (lf 131405532717199) (lf 9298239963929923944478) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554573168844) (lf 738678859641421846) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 963870386419859607) (lf 3342697) (lf 9224263832052555104278) (lf 963870386419859607)) (node (lf 8120639541) (lf 6862891440528599253016) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151174) (lf 7600878309163263246382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1684415537923153974) (lf 1157552658723962918) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 122606218043535) (lf 1080943082922860560) (lf 9224443978236673507354) (lf 122606218043535)) (node (lf 8523341883) (lf 9297915703657241051164) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439131) (lf 9298113876334496874550) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180221) (lf 945866983227408458) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8560081976655523119240) (lf 837769590745808950) (lf 7748542329347709157414) (lf 8560081976655523119240)) (node (lf 12101532535098593321030) (lf 6420223629252828135454) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 761937) (lf 8855401042256591503444) (lf 761937) (lf 761937)) (node (lf 3490065) (lf 8560090965708674318344) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 40133852274697) (lf 3490077) (lf 8781695088973470040072) (lf 40133852274697)) (node (lf 1062952877965025444) (lf 981894675969933379) (lf 8707755013380910923826) (lf 1062952877965025444)) (node (lf 1486237360290619458) (lf 9297942726354516951070) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 9445732885817342951584) (lf 725157614459142152) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 936836693155233928) (lf 3457357) (lf 9076870019049658892302) (lf 936836693155233928)) (node (lf 12148170917) (lf 8855193839290336739344) (lf 8560235117180634153034) (lf 12148170917)) (node (lf 14027448521) (lf 8043618178033072422952) (lf 14027448521) (lf 14027448521)) (node (lf 17114718415) (lf 1157560354231730198) (lf 17114718415) (lf 17114718415))) (node (node (lf 1270064576834273307) (lf 3211639) (lf 7305658335394219212826) (lf 1270064576834273307)) (node (lf 4228341787) (lf 7379517368183718068248) (lf 4228341787) (lf 4228341787)) (node (lf 8191327264458147414166) (lf 9298077843139431333934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 1071954578654478386) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1315075283132653572) (lf 783713201077731358) (lf 115459727441956) (lf 1315075283132653572)) (node (lf 516129) (lf 7600878299267658596380) (lf 516129) (lf 516129)) (node (lf 6241869901) (lf 8043735281518988918842) (lf 6241869901) (lf 6241869901)) (node (lf 140204578824383) (lf 1126027460996972648) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 111061010333835) (lf 3326247) (lf 9076491716680959082510) (lf 111061010333835)) (node (lf 855780697969049742) (lf 1117009263874179139) (lf 111063962566726) (lf 855780697969049742)) (node (lf 130306960629963) (lf 9150422816960100646942) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129453998121) (lf 1125988426656464904) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12147990675) (lf 3473749) (lf 7305649325995941199894) (lf 12147990675)) (node (lf 65425170161687) (lf 7379517363785671557136) (lf 65425170161687) (lf 65425170161687)) (node (lf 120410953392339) (lf 8855401018067335692328) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507057660081) (lf 1157552657918656538) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8043618172539944263818) (lf 3277179) (lf 115459056353306) (lf 8043618172539944263818)) (node (lf 1126004373065261210) (lf 9298113859841822457880) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 8855419035764380090414) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936701104186) (lf 17248698450) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 12282306727) (lf 981877083783847976) (lf 8781559996377811468324) (lf 12282306727)) (node (lf 1548465) (lf 7600959364060951412764) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 7822347338732888768584) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 7305550239107557474312) (lf 3162371) (lf 3162371)))) (node (node (node (lf 43432789811215) (lf 3309875) (lf 8781397854696597929998) (lf 43432789811215)) (node (lf 7583703057) (lf 7526956208386795044880) (lf 129756465823826) (lf 7583703057)) (node (lf 100949364644900102929465358) (lf 7896161313535881281566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 945844441963970574) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1252047977422454807) (lf 3490145) (lf 111060741341206) (lf 1252047977422454807)) (node (lf 7010591510958326464662) (lf 9371864802941729341456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206611) (lf 8043618180232095678508) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664330421) (lf 801732003941990438) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 52231030431771) (lf 3539327) (lf 8781596019677272358938) (lf 52231030431771)) (node (lf 16980091067) (lf 8043492070646436053020) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 9150422830154240180278) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727731888189) (lf 1157536168196784198) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 97318121824393) (lf 837765192699297838) (lf 108862791794726) (lf 97318121824393)) (node (lf 1468216364308684866) (lf 9371900838335818137628) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14967070879) (lf 8855419052257054507084) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 7748371176069194350600) (lf 3547567) (lf 3547567)))) (node (node (node (lf 927828394321764490) (lf 3260743) (lf 137448483930126) (lf 927828394321764490)) (node (lf 102816619602099) (lf 9150287701274697891856) (lf 137454926381166) (lf 102816619602099)) (node (lf 8781587041621250719886) (lf 7379481348182792060968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1135039063399170220) (lf 1157522970835828758) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 84628054252200188107210760) (lf 3342701) (lf 8781596017478249103382) (lf 84628054252200188107210760)) (node (lf 12416639157) (lf 8855139800492854706200) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038389123694614) (lf 9297978763947629002798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204444672215) (lf 1157559255793827878) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140627843104918) (lf 783709902542848024) (lf 7305658340891777351716) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 7527046286976412385308) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066955) (lf 9298122883533751631926) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345000124) (lf 1157554860163170378) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959808045) (lf 1116992771199623222) (lf 9076743931454231822374) (lf 3959808045)) (node (lf 12101532535098593320968) (lf 7822176178857304195102) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 663585) (lf 9372026969911710318676) (lf 663585) (lf 663585)) (node (lf 3293463) (lf 115457848393736) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 1196170) (lf 3473689) (lf 135249057988616) (lf 1196170)) (node (lf 19998916654) (lf 927843783054745658) (lf 111062620389426) (lf 19998916654)) (node (lf 128107668906121) (lf 6420241643651337650206) (lf 128107668906121) (lf 128107668906121)) (node (lf 2105567) (lf 9372026971011221946454) (lf 2105567) (lf 2105567))) (node (node (lf 1140973577) (lf 3457353) (lf 8781541969884674048014) (lf 1140973577)) (node (lf 102266796662930) (lf 6420178585559972954128) (lf 8781560015069509140550) (lf 102266796662930)) (node (lf 5436465229) (lf 9150368779262130241576) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 909815645481811990) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119307280507017) (lf 3309935) (lf 7305649328194964455450) (lf 119307280507017)) (node (lf 12416622745) (lf 7822131139562495524888) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 8043618181331607306286) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 11945787425) (lf 17114783959) (lf 17114783959))) (node (node (lf 270365) (lf 711654507528044572) (lf 9224119724561060380708) (lf 270365)) (node (lf 12819325087) (lf 7527055294175667142684) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356763) (lf 9372062982216054931510) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827243728991) (lf 1157562556744679498) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 110511187435657) (lf 3522847) (lf 82472901722126) (lf 110511187435657)) (node (lf 1433647) (lf 981896874993221699) (lf 8560199075189475590194) (lf 1433647)) (node (lf 119860593524939) (lf 7527091324072197799966) (lf 119860593524939) (lf 119860593524939)) (node (lf 1908903) (lf 9127075848) (lf 1908903) (lf 1908903))) (node (node (lf 1269907) (lf 3457359) (lf 6567734527049943171094) (lf 1269907)) (node (lf 16443220149) (lf 7600833256674315042832) (lf 9224317903835385970762) (lf 16443220149)) (node (lf 14027432081) (lf 9298059825442386935848) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 1157516374034399258) (lf 1974385) (lf 1974385))) (node (node (lf 120407060603019) (lf 3342711) (lf 9076545766473557393434) (lf 120407060603019)) (node (lf 8254873627) (lf 8043618169236979400728) (lf 8254873627) (lf 8254873627)) (node (lf 1777753) (lf 9150512897748741242926) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 1157562555134066738) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11544101029) (lf 927828389891956766) (lf 135250937036836) (lf 11544101029)) (node (lf 466993) (lf 9297978754052024352796) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 9371909862027747311674) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099197104318) (lf 1126029660020228204) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 5167620113) (lf 3162411) (lf 7305649321597894688782) (lf 5167620113)) (node (lf 1071961176664227982) (lf 1117012562409111619) (lf 134153707094086) (lf 1071961176664227982)) (node (lf 129757137731789) (lf 7896107270340352737310) (lf 129757137731789) (lf 129757137731789)) (node (lf 16712081641) (lf 1157515273717448718) (lf 16712081641) (lf 16712081641))) (node (node (lf 14295670941) (lf 3473751) (lf 9224110709665224228886) (lf 14295670941)) (node (lf 101717107957927) (lf 7527109330774125920272) (lf 101717107957927) (lf 101717107957927)) (node (lf 117661972979858) (lf 9372080988917983051816) (lf 117661972979858) (lf 117661972979858)) (node (lf 9445818463007429755056) (lf 1157560354500165658) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6241361947) (lf 3416479) (lf 135250265948186) (lf 6241361947)) (node (lf 4094124077) (lf 6198817663272125448220) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9372062977818008420398) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 17248911468) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 22542605918217) (lf 783720897659125804) (lf 9076743930354720194596) (lf 22542605918217)) (node (lf 2105529) (lf 9298059818845317169180) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 7896161336625625464904) (lf 8523604059) (lf 8523604059)) (node (lf 3252619) (lf 8707538817509052563464) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1216014783430770703) (lf 3424567) (lf 7453286324582622838798) (lf 1216014783430770703)) (node (lf 11879686313) (lf 5829873768000938803216) (lf 129757942218856) (lf 11879686313)) (node (lf 114912858300559) (lf 8855401012569777553438) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441600868396) (lf 1071945231530573838) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 118208171548823) (lf 3228003) (lf 134150485868566) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 9298122862643030704144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 8855364991469339918380) (lf 1761367) (lf 1761367)) (node (lf 1135043461982617780) (lf 17248337958) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 86441664369572614550765582) (lf 783705504496336912) (lf 8781695098869074690074) (lf 86441664369572614550765582)) (node (lf 16980091053) (lf 6715371533333206204444) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961290) (lf 9150485880549023481910) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658288700) (lf 1157554859894734918) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289445) (lf 963865983540813870) (lf 130853024677926) (lf 128104984289445)) (node (lf 14430052551) (lf 8855419025868775440412) (lf 14430052551) (lf 14430052551)) (node (lf 14966972575) (lf 8855401038958056620110) (lf 14966972575) (lf 14966972575)) (node (lf 3211535) (lf 8560036922513145774088) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1122313) (lf 3244315) (lf 8560181037701221892104) (lf 1122313)) (node (lf 7315234853) (lf 1080966172667043898) (lf 130853829984306) (lf 7315234853)) (node (lf 1044953874296258696) (lf 6715398556030482104350) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2105565) (lf 9372081028500401651824) (lf 2105565) (lf 2105565))) (node (node (lf 44533509398537) (lf 3195211) (lf 8781559984283183562766) (lf 44533509398537)) (node (lf 64324987412517) (lf 7526983229984559317008) (lf 9076743949046417866822) (lf 64324987412517)) (node (lf 5436448841) (lf 7379517376979811090472) (lf 5436448841) (lf 5436448841)) (node (lf 1648386740299874350) (lf 1157552657650221078) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1269787) (lf 3441009) (lf 8707601877799440515098) (lf 1269787)) (node (lf 16711622809) (lf 6715371531134182948888) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164807) (lf 9371783754641110941742) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371592886) (lf 1157533967831318578) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319069) (lf 900805692213452828) (lf 7748434241857140441124) (lf 1319069)) (node (lf 17114325175) (lf 8043564128240474112028) (lf 17114325175) (lf 17114325175)) (node (lf 138003407790235) (lf 9371846811632964010042) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 1157560358258262098) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 109961364504713) (lf 3309861) (lf 9224047654872394416142) (lf 109961364504713)) (node (lf 7449468967) (lf 963883575726948419) (lf 8560235103986494619698) (lf 7449468967)) (node (lf 119860593516682) (lf 9297978755151535980574) (lf 119860593516682) (lf 119860593516682)) (node (lf 2023623) (lf 909815644542287880) (lf 2023623) (lf 2023623))) (node (node (lf 12013723795) (lf 3227987) (lf 8559982887014198624278) (lf 12013723795)) (node (lf 31339772796967) (lf 7527055287578597376016) (lf 9224444004624952574026) (lf 31339772796967)) (node (lf 1728595) (lf 8855364989270316662824) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 17248239642) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 120407194820747) (lf 3449251) (lf 7748434236359582302234) (lf 120407194820747)) (node (lf 105015911276699) (lf 7896107267041817853976) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401625) (lf 8855392014166615818286) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 17248600134) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 30239724216359) (lf 1080950779504255006) (lf 8560181053094384680996) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 7600896313666168111132) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 9371927876426256826426) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 1157560360137310318) (lf 1056893) (lf 1056893)))) (node (node (node (lf 5167751173) (lf 3309867) (lf 8781388847497343172622) (lf 5167751173)) (node (lf 3288719377) (lf 1144046255204073539) (lf 127556905664586) (lf 3288719377)) (node (lf 61028197556295) (lf 7600977379558972555294) (lf 61028197556295) (lf 61028197556295)) (node (lf 15638012073) (lf 1157522970298957838) (lf 15638012073) (lf 15638012073))) (node (node (lf 116560313417874) (lf 3440987) (lf 8781397859094644441110) (lf 116560313417874)) (node (lf 105015642841239) (lf 7822320286348798918672) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327672045651) (lf 8043564137036567134252) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 801730902282879012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 990895282853224602) (lf 3539325) (lf 8707755000186771390490) (lf 990895282853224602)) (node (lf 8389107765) (lf 6715326497336932417564) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 9371864822732938641460) (lf 16711884953) (lf 16711884953)) (node (lf 138555311210682) (lf 17248977012) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 57727649128457) (lf 927836086473351212) (lf 9076870031144286797860) (lf 57727649128457)) (node (lf 9445588753034933305504) (lf 7896134290838605381660) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 9298122893429356281928) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 6567734519353361776648) (lf 3318163) (lf 3318163)))) (node (node (node (lf 113810124972175) (lf 3440961) (lf 111060204470286) (lf 113810124972175)) (node (lf 16174686377) (lf 6862891436130552741904) (lf 137454523727976) (lf 16174686377)) (node (lf 113813078204559) (lf 9150566932148176764958) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 1157560353694859278) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 819742003801809042) (lf 3178857) (lf 7748524306153106620438) (lf 819742003801809042)) (node (lf 8120639543) (lf 5829873772398985314328) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 9372026947921477763116) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440148023) (lf 1157536166049300518) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 122606218076303) (lf 927820693310562320) (lf 8781713113267584204826) (lf 122606218076303)) (node (lf 4228341815) (lf 7822176177757792567324) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825607806998102042) (lf 7896134305132256542774) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067245789) (lf 1157560357452955718) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 128104984289417) (lf 1135002771931029550) (lf 8707755006783841157158) (lf 128104984289417)) (node (lf 57729796874311) (lf 9298239962830412316700) (lf 57729796874311) (lf 57729796874311)) (node (lf 778321) (lf 9372026966613175435342) (lf 778321) (lf 778321)) (node (lf 3375377) (lf 7305712368694143107080) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 22541666164741) (lf 3375389) (lf 8560199052099731406856) (lf 22541666164741)) (node (lf 130304007577765) (lf 927851479636181059) (lf 7453376416366379712562) (lf 130304007577765)) (node (lf 50033081294923) (lf 7895990176750040891422) (lf 50033081294923) (lf 50033081294923)) (node (lf 1777825) (lf 141302814277665) (lf 1777825) (lf 1777825))) (node (node (lf 114910844559503) (lf 3342667) (lf 8781596013080202592270) (lf 114910844559503)) (node (lf 12416622771) (lf 7379454313390888255504) (lf 9003083073541012045894) (lf 12416622771)) (node (lf 5436416017) (lf 9150404808059149271080) (lf 5436416017) (lf 5436416017)) (node (lf 140203907735759) (lf 1098966829831716886) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738740763) (lf 3539313) (lf 9224110711864247484442) (lf 50031738740763)) (node (lf 4094124059) (lf 6862963498122637312024) (lf 4094124059) (lf 4094124059)) (node (lf 122609976533143) (lf 8855337970971087274030) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528306077785) (lf 1044932980890206258) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 24741763391493) (lf 1116978477548462108) (lf 9224173767756588924964) (lf 24741763391493)) (node (lf 9371806279240076607646) (lf 6862999529118679597084) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224371956933029609626) (lf 8855364999165921312826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889951) (lf 1157555961688080488) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 10403045515) (lf 3227943) (lf 84671925010446) (lf 10403045515)) (node (lf 97318524477583) (lf 1135020364117164099) (lf 9076843017243103920178) (lf 97318524477583)) (node (lf 7315497035) (lf 7896044219945569435678) (lf 7315497035) (lf 7315497035)) (node (lf 1908841) (lf 1157559253780561928) (lf 1908841) (lf 1908841))) (node (node (lf 14161436819) (lf 3375445) (lf 6125057705276382412822) (lf 14161436819)) (node (lf 65424633258023) (lf 8855220860888101011472) (lf 9076870056433054236754) (lf 65424633258023)) (node (lf 1522263958689046594) (lf 8855392010868080934952) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 132507192107217) (lf 1157536165243994138) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6862900449933387776138) (lf 3187075) (lf 9076599809669085937690) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 8855364980474223640600) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901705) (lf 9150548926545760272430) (lf 8120901705) (lf 8120901705)) (node (lf 68727731871803) (lf 14093533217) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 161631833538599) (lf 783718698635870248) (lf 9076689887159191650340) (lf 161631833538599)) (node (lf 1564833) (lf 9150422815860589019164) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 9372062984415078187066) (lf 16980353237) (lf 16980353237)) (node (lf 2105597) (lf 1126035157578367094) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1207006484530069508) (lf 3195187) (lf 91268994875406) (lf 1207006484530069508)) (node (lf 7583703085) (lf 6420151563962208682000) (lf 135253487173706) (lf 7583703085)) (node (lf 100949364644900102929465414) (lf 8855364983772758523934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136904835670185) (lf 1157533965415399438) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47830836387863) (lf 3408225) (lf 8560090973405255712790) (lf 47830836387863)) (node (lf 105015642742935) (lf 9298059812248247402512) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531287651155116117) (lf 7896026213243641315372) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 139104933028053) (lf 1157554857613033508) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52228882915351) (lf 3441023) (lf 9224263834251578359834) (lf 52228882915351)) (node (lf 12685107381) (lf 7600770212876601507868) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 7896044233139708969014) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084797) (lf 16778535034) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101716168335525) (lf 1135001672419401772) (lf 7305712385186817523750) (lf 101716168335525)) (node (lf 1630279) (lf 7896161312436369653788) (lf 1630279) (lf 1630279)) (node (lf 14967070935) (lf 8855365009061525962828) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 6567779555349635563528) (lf 3449251) (lf 3449251)))) (node (node (node (lf 113811198697611) (lf 3547567) (lf 130851414065166) (lf 113811198697611)) (node (lf 168228903354419) (lf 7895909104260166680592) (lf 137454792163436) (lf 168228903354419)) (node (lf 122609439662223) (lf 9372026940224896368670) (lf 122609439662223) (lf 122609439662223)) (node (lf 138554573168812) (lf 747686058896179222) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 963870386419851410) (lf 3178861) (lf 7748542320551616135190) (lf 963870386419851410)) (node (lf 3825541145) (lf 7526974227183351070744) (lf 3825541145) (lf 3825541145)) (node (lf 103366625961301253300994070) (lf 7896026214343152943150) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1684412239320891446) (lf 1157554857747251238) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 122608365592719) (lf 1134986279256612880) (lf 9224480007033692536858) (lf 122608365592719)) (node (lf 4228309039) (lf 9371702679952213475356) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139083) (lf 9371900852629469298742) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664527069) (lf 1157540566511796298) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8560118005452542083208) (lf 900819985864613942) (lf 8781559997477323096102) (lf 8560118005452542083208)) (node (lf 12101460473106039095304) (lf 6862945487022662680606) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 729169) (lf 9298122900026426048596) (lf 729169) (lf 729169)) (node (lf 3522833) (lf 9076599799773481287688) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 40134926016521) (lf 3359007) (lf 9076842994153359736840) (lf 40134926016521)) (node (lf 129754184655012) (lf 1080973869248479299) (lf 8781541989675883348018) (lf 129754184655012)) (node (lf 120410416455883) (lf 9371729702649489375262) (lf 120410416455883) (lf 120410416455883)) (node (lf 2900034) (lf 725162012505718792) (lf 2900034) (lf 2900034))) (node (node (lf 936845490254913678) (lf 3539277) (lf 9224443971639603740686) (lf 936845490254913678)) (node (lf 134702322573477) (lf 9297915697060171284496) (lf 8707809069770579001418) (lf 134702322573477)) (node (lf 16174948559) (lf 9371783751342576058408) (lf 16174948559) (lf 16174948559)) (node (lf 17114718383) (lf 1125988427595989014) (lf 17114718383) (lf 17114718383))) (node (node (lf 1270064576834289691) (lf 3228023) (lf 7748380193164053757978) (lf 1270064576834289691)) (node (lf 67624193450011) (lf 7600878297068635340824) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798002144061571222) (lf 9371864819434403758126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955257345633878072) (lf 1157555958064201778) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1315079681447600132) (lf 819741998096760862) (lf 127554355527716) (lf 1315079681447600132)) (node (lf 1056831) (lf 7822239228152575868956) (lf 1056831) (lf 1056831)) (node (lf 8389369947) (lf 8043744288718243676218) (lf 8389369947) (lf 8389369947)) (node (lf 140204578693311) (lf 1157562558757945448) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1946296325) (lf 3424553) (lf 9224065669270903930894) (lf 1946296325)) (node (lf 1071961176731410598) (lf 1144030862041055299) (lf 115462009143366) (lf 1071961176731410598)) (node (lf 120960239378634) (lf 9297996769550045495326) (lf 120960239378634) (lf 120960239378634)) (node (lf 66527500509225) (lf 725162012908371982) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295670931) (lf 3490133) (lf 7748371183765775745046) (lf 14295670931)) (node (lf 65424633159703) (lf 7600878292670588829712) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211795902611) (lf 9298122875837170237480) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445818464107210014928) (lf 1157554856941944858) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8043618171440365453450) (lf 3309947) (lf 127553684439066) (lf 8043618171440365453450)) (node (lf 1126003273486450842) (lf 8855401009271242670104) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384969) (lf 9371927869829187059758) (lf 14564384969) (lf 14564384969)) (node (lf 1702428837122097210) (lf 15570575464) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12282355879) (lf 1080956277062393896) (lf 9076707901557701165092) (lf 12282355879)) (node (lf 1548449) (lf 7822320292945868685340) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 7896134315027861192776) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 5682272789415183171592) (lf 3187075) (lf 3187075)))) (node (node (node (lf 43433863553039) (lf 3326259) (lf 9076545759876487626766) (lf 43433863553039)) (node (lf 11879702701) (lf 7600743184681767469072) (lf 130855977467986) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 8043735266125826129950) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 1157540562485264398) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1252047979033067543) (lf 3514795) (lf 115458787917846) (lf 1252047979033067543)) (node (lf 9076653869361651925158) (lf 8043708236831480463376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804051) (lf 9297996777246626889772) (lf 14832804051) (lf 14832804051)) (node (lf 138555110105300) (lf 1157522971909570598) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 52228882882575) (lf 684626312694005776) (lf 9002956948562189631514) (lf 52228882882575)) (node (lf 12685058221) (lf 8855148809891132719132) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 9297996782744185028662) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 945864784204152902) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 128104984289447) (lf 900815587818102830) (lf 111061815083046) (lf 128104984289447)) (node (lf 1468220762355195970) (lf 8043744272225569259548) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967038159) (lf 9372026965513663807564) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 8560027915313891016712) (lf 3383707) (lf 3383707)))) (node (node (node (lf 927837190414786698) (lf 3293511) (lf 7453376396575170412558) (lf 927837190414786698)) (node (lf 102816485367955) (lf 9297861653864642740240) (lf 137455329034356) (lf 102816485367955)) (node (lf 8781650092566125297806) (lf 7600842277067709333544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 10805755926) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028833030774792) (lf 3162479) (lf 9076870023447705403414) (lf 10330573028833030774792)) (node (lf 12416639145) (lf 6420178589958019465240) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 9371765740242601426990) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 1107976778603741222) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8191210140627843104910) (lf 837753098071392280) (lf 7453232293481722200100) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 8043555121041219354652) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356819) (lf 9371909859828724056118) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513899808129212) (lf 1071967772794011722) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 163831125229612) (lf 1135007169977540662) (lf 9076861025044543668262) (lf 163831125229612)) (node (lf 114912455614601) (lf 7895963155152276619294) (lf 114912455614601) (lf 114912455614601)) (node (lf 106390194915959185433296928) (lf 9298140915524447191126) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326231) (lf 127552476479496) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p40354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fbe170863105b94fb63ee88e0a68b08f431682428ff34d143fc53eb8fae24b263dcc9b06fe31ea9f1c18f27c54fa62ff84d327cf235c45cc947117123763ed88dd0bfd4f960c785b9029d4f8e2de814e85d30ba437883af274e4f86435895192a625429efc41f0b254f7640693db92721fe29ecd1c90ac247029ebc64f082521864a38860901f248440753d586620b3414353d38cae1cba9e8c26706be068410d53cf8c4a104a9e6c1a106be0aaa0f8c1fb0c4e07c29e5c2a3035505e60c68178a79315142518412a78f0a8c0eb81a8a78b20449e1c90510994f0614e8284a77f15249dc53bd853a03229ddc419262208129dcc19102194ede0c6838702f14dae9b58834a76b4da445753b391a624fa9d8c067275621ea9d7c067275b20dc9d5c9210fd11e4e3d685cd0f254ea60558006a74f1eb43c953a5875e24444898870a74722bc9d0c9211275230e4a988c2a73f242c450c95311414e76333939b908e23de49b88f6a7334c241015391a6224bf29c3d35703652396472861e9a8b20e43fdc9050ff504ae3078607079a0ee40958595016205f268fc7bb0f6e1ed46a48d450cba347a9a7c60f0c0e02dc0598594a63b158c9b852eba6ea0f7279ec8d310fd3a8e98e841c91234e3410347c58f8a000a3e1cf3d0f6e1ed43a583110c424e1c1e888911d7a1f0c0e181c91d46069c10493209d73239c3e7c7c725d51f0e79e862911223b1c9c383d10f6e1ed43a487bb0f9e3adc2c48eb909da4e4442487c3106a21e40d9934f07c14e4679e862911223b1c3db87b50e921f3c75b85891d724e1c276874b07a20c442a987bb1cbe391423a86a5044e06cc3e9c83d09761f4c45a4e5f845a081a3e7cf3d0f6e1ed43a5938707a20c443a485530f761f3c72f82068f9f1eec3da8849109e1f0c3e78835112a06cc20e934f844e11243524891a70e3cf43db87b50e960c441e887bb11221a9411392e89c074cc441948919c0611243db87b50e92154c3a58311270e0f443dd934f0f8e212c4488205083a082433b82131ef94d3e1e892de9cbf089c35284492625380e9c383d11e7a18843158629269e1edc3da874b06221d242a986150c0e162428d8e5f27223d4c27684bb115a22bc3e187c7106a21e440781b703660f7c15682bf1c063a3c05780f702a2047a701c7bb0f72380a9cbc039272b02a400353938fa621429c8c7bb0f6a089c352844908ea4dc41168e6e9cbf3cf43db87b50e9216249c3874b06221eec9c78227045a1a9423a8e5ea71f0f4497453879e7a18ac3db87b50e924e1c1ea92c10b123d829c3c7b70f6a1d2c18887490aa64e1c974538d909e4e2e00193898f9e1f329c3c62b0f761ed4113822d0d4a395c224847526263d729c2c41d2622081a9c1c7d310794e0641e83e126ff1f4c440537d87aa4dba3f3c9390fcd4dee28880f6a6f30f442289312a67f4cfc0db533b856e4cec99a537783664dd643f88d3107536063dd87b90c7a18fc6c0537187aa4dc29b9d36d07c1380e31e863f1c054dc6276936f87c212ec9b6c87926d724e445653699242224279ec7b70f6a3cf43a447bd8f7a000a96cc00d033d4b5e425819d0f8e20b2418c7d310613cf696c8f3d0f6e1ed496b874a89730f5425c5367a662211a96bcf4b07aa0c4496b534f8f6e1ed49a752f380064bcc0cf5365856e4d8e276934ca6c3234c459535f920a22c29aec32126994d6e117820291d323a49acc3d50c3d4d5e30f8835127223929aac0a5000d4d4e25c87cb91621f2c99953518846001a9a7c3c107720cdc3a5534d87aa12ec13d934b9166234c42e5349814a03da9a3c233036d4b663db87b50b124b643a553459272215a9a1cfaf089e3dba9a0c2b7264b187c992827aa67f20d43e1885704f54cf63dd87b90c321854312840b0cb14cee0db92c710ad4ce613b88570f8620d40da5337856a3a7299ac2b704f54cce474861e90ab2154998c93710514cb6996932fa64a187a996c28f04f14c2e1e9930aa6574b4444853298f721edc27086dea64f187c13c932591d24c8e482885a8837106c98ec003112224843e252d98622154c3dd87b725b23e0498e8675263e3e82990d2d504094c7e1098205109e1f3c44a843725f94c767c083d3263710c498553198c463eba96cc31125b14c5e3788d46a5fb0f4c20d52d9a5fa4b6447352fda5fa18bc98ad2c10c3d4c36354930ca5fb06b41dc83cb047e187c1e9822f25f94c4e983841ca5ff187c22788eb261e1072669c7bb0f6e4bfc6695311909e4c3e4698894a61b1eec4f5861ea6174c1c20d530990921f0c41a81b2a60f4b844485305850e4c0e15681b6a6034bb444752ff8f761edc33086631a854bf60d687b90f6a0f1c1dc8f850c3e4b044f889ed25fa1bac172851113cd334e669865d19a14bf63dc87b513b627c437689eca5f70f4c30f52f9815e001a97bc2a10dc14bd600192f3905224dc3de52f18c3e0f84977c8e525db24e443c52eb90960812974c61f25a6081a973c92110954b969658206a5c706dc3e38836a5c31f1c96fc8e70c3d4b76109843719c54b6e28884caa5b31f1c42592c2a5af4b0c96ac61f25a7212c968c92111cd4b3e11792cda5864b2e0db92c990924b1e49c8834a58b08bc74a52c3845e081a960c3d107a63d7295fc22f1f2d4af67c6822f1de512d61ea84b4a577125412d863d0d61) (ReplayFast.packedGroup 6 0x36ec7a34ddf9ece3e2c2768fa49b771eec3db87b51b76377c7075337864609e297bc7b90f6e4bda7d1c563283937860518aea88271edc3da87b91c221eec70786190c2a104c6e98639003a38c26efc66119e136ee3dd87b51b75376e79293371e0136ee32e866319dd361616d870e99cb1f743fb4add95ba3394a0c8cd899cb2b74a0c87b50f6e378c3dd8ddf19ca197c76b43db87b6353e977861e95bb50641e583c104422b72654c53b01fd2b7656e87b50f76377ca0c87b71bc6339432f8fa317970aa40d54add8f6a1ee46f087bb1bbe2f2c31c8dbb0c7632a4a148add0f6e378c36686cb1a9e376c0d08ce5008a3612a14c619079a0f2c01480a2979750643dc87b51bc21edc6f187bb1bbe50a46a79435286e0684a198ce51796197c7d180c70d96376aa1bd41907960f0411081a6a86b1ed4a1482a91a9d50ce3da94291a9e50cc30c83cd079606840f68ce50146011456e5429a8321ee43da8de10f6e378c14486cd28521b847d154298f6a1edc6f194190f76377c1e583c1285150ce1e0941907961ed43dd8ddf0f6e378c7ca94298cbe0884672533d91c6187a995c74b1f3d4b6630f932b0831380e01b93f69b0f35ac33e4d85818e2f2a6bbc819128e200a6b6c7d9122135ae1e583c10435352e1e583c1044133661e583c10439221e489888699371f744224ba98d0a3e82562c03b000d243e0d0822484571ed43db8d890f763614487865d1ada08ac30c860f088d243e7a3822b8f6a1ee46c387b70c2a183c115890f0a6614ec6bb8b2509ca0314370490f84561edc3da87b91b0e362430a860f121e1b2436584e51aed243e66c865b0f6a1ee46c387bb1b0a1edc6c487ab0c320f341e5890f175216ac1aa8d7f0ed60e9c17c82fb128a326c59287d5121a1acc24a84991ad62b1401580a2921f1eec66c865b0f6a1ee46c38d850f56380c38f892b125a24cc3ea87d70fb6251448788091a962c940c480ff001e4cf45628f9984ba12643594d4b8f6e1ed46c487ab018603046bb8d4b0b4a3b661a7876a9c070bec17a8b250182352a6bfc3550b561c7c3b5892b0bef251c4a2422b8f6a1ee46c3822b19360be425787b719b236243d58ed91aee380c7cc85f70e3e1b346a58d7f25b24cf4562801b018a2c9299ec619079a0f2c05152d9a67a38c26bfc7b50f76361412d87b91b0e0be466c865b0f56003c0e9883f10821f5c3ec890f100e1acc2fe8495093203fc6b58ac5004e2c922fbc7ab0f6a1ee46c38cd90456326c17c8e030f76361412d865b0c3218542fb852d0a6e1acc6bf8d6b121e1f5c41f83e703a6003c2054f998f6a1eec6c2825b0f72361c17c8cd90cb61eac30c83cd079624b449887d70fb2243c42086b303a6126400780a315893b6636585330b4a1c7c26a88b91255380e3dd87b70cee08243da87b91b0e1edc6c48e0305121b343708f4e9c071ed450087bf8c3e238c3df882925b108ae994822a9ac3380c0da422b8f6a35841158ed89e43154c27384ca84571ed43dc8d871ad614dc3dd8d85092a1edc66c865b1b121eac1e583b90d9a0bd47cc871f0c4e18844968efd1f561f5c48786b3045608fc67f4d618c9e1ed43dd87b70cee358466c87b91b0e36247cc86cd1db350dc6a54d618c321854327943299b31ed43dc8d870f7636143db86190c2a18dc31d8639193635aca1a87b50f7636143dc8d870c7235ac31d8c9b0c6e186430a83cb078e33640fc863308213366a1c87b50f72361c3db8d890f76361431d8c9b078e19dc9e68d4b0d9a3b6466c81d91dfa50a4a088f211ac133663da87b91b0e1edc6c48d4b0d9a3362a1cced90f6a1eec6c287b91b0e18ec64d80b7050650de3dd87b727a219da76cc7bb0f6e50dca1c86750f6a1eec6c287b91b0e18e46b5863b193618dc3db8d890c32185430783c109ca104c2048d7700561b2c05480cb1db24f8a405c7dd101550e6a1b87b50f7636143dc8d870c76326c3db83c70cee4f343da87b91b0e1eec6c286391ad618ec64d86370c32185430784e5082600ac068942b019950de3da87bb1b0a1ee46c386391ad618ec64d86370f6e186430a94358cee50ce20494318f721edc1e583c70dc218cc0d081f29f6b045439b8eca9e433ed41918f20a85f086c33b4ed7841a3b5aa15c60f079a0f04053814e99b31ed41e583c119b13b6600386332855336676c821b041a3362a14cefd285250aca16c0b5000d50ae77e87b507960ee401b8e6b047a08b467f542987820ee43e1833aa84f0cd4a12c0b3050d508e1e98418a8433e841178ef6a83f3dcc2278fb2a83b0c8c9a6541b806e0502a0cc7bb0f6e19d2a0bc4bb1163000c45889050f91505619a8136a8274d5c0db54118f6e1ed43a4858d0f854dfe41e937f07bd4bee15a933e8f8f080c42587c711ce4beaa07c0b5281b00dc003540b84124b4aa04c7b50bca1872093c5b3024e053a096c387025a05faa03c6530e5d2e06a03834b068e2e02a03cb7b06a62ee2a02c4a3081504961dc860702fd048e0928123000d500e2cd93e78bfe4f9c26b54018bfe1e3c4a888d4a7ff063c0a753fd84be088209ec0a9066d04ee09e800502754fee315847aa7f316d421f53f7814e001a363c7bb0d8d4fd643683aea5a7187c969820298871aa43464c139886017c02e8c129887310c02d8d10a7c34f841d753f3834207ea9f8c0a70191)) (q (ReplayFast.packedGroup 6 0x2b7433e86e695034e94359494581121ee43da8db70c76327a495c115022231ca40dc7b510362e52431cf051d4e2086193820490371edc3da8d491a7e3ed468747df822a3b2a3edc3271a1d1b9e3da83cb078208843738a8100a22aa2373c04700922e0a0b0cef51f360adc78c40e58552086a044c7b50f7602245f88f47285637ba046c14f006e50ac00340898f6a1eec30c83cd079602240518aeb01ca1864046860f087d02263db87b50f76383c1aa85ab0f72383400787df1bfa02240b08b430a761b9a3ebc0bb03810bbe21b8eb682c3022404687b70f6a1eec70783550b56061c3dc8e0d0f56186430783cb078251440628d510292206c40e87d70fb6218c4a681610ed6065432d822505dd0226046808901a61eec3da860f0c0e0f341dc810f02fa31dc0898e0b0b2625145a1945126523d3a3efc08d0112034c3db87b50f76383c1aa85ab0f7238343d5860f0c0e0f341dc86cb0a661f7c087817d18ee044c70585970b261cc42578767129220663eb8cee8fbf1ed43dc87bb1c1a14cc3db8e0f0d960d542d581870292208440d46e7830e0bec07f8d770291023604680a7158a023205dc3c707724fba046c4150112034c3dd87b50c0e0f341dc817d18ee02ec70581130b921b9c0468b428fab09f419d408d8f6a1ee43dd8e0d05f614ec3db8e0f06aa16ac0c387ab0c320f341e5814910321f5440188d701fe17fc007808d1bc11b9e3da87bb0772181c04480d3079a05f463b85c902261edc70783550b56061c1e0945102923b1440b87df119615b439887371b6a4bdc19d40bb8f6e1ed43dd8e0f06aa16ac0c387ab0c32183c05d86e7168651440a4881d1e8e1f6c4a6944d0ed51b9e05d87b50f760ee4303808901a60f340be8c770f6e383c3dc8e0d0c1e035c06a8e070456361c3738dfd097a1d2c2ca46e785f614ec1aa85ab030e1ee43db87ab078e0ee426686cb1d8a052437382a1103224ac1704d8781121ed43dd83b90c0e034c1e6817d18ee035406b87b91c1a14ec05d85530f6e383c1aa85ab030e0c444a28dfd0d963b140a486e70542206c75487d7269a33be45d84d4817702ec2118f46817702ec00349458f6a1eec1dc86070112034c1e6817d18ee185406b80d51c0e08ac25e870d0a3d02ee3da87bb0772181c04480d3079a05f463b81111b6a1edc70783550b561ee470687ab0c2a0f04054833b0e6216246778dfd017e02ec6a88b430d9a0bd429d80d70ece381c4a2851f12571f54374892b0e3533be3db87b50f76383c1aa85ab0f7238343d586cb0a661d9c4a488218fae22ec26b429387820f2c10d87bb0f6e2b7433e8dbb1dad02263da87bb07960f044108089043633ba044c7b70f6a1eec70785ab01121f5441087ab0f7238344a28e990cb63b646a883550ed61b24a2a8d870c320f341e58209008a2bac04f8293000d3a6674c87b50f760f041e58821044a084c6774e998f6a1eec1e083cb1042089476b8cee9b0f20843dd87b507960f0456e8d87044a01446774d8790421edc3dd8d8690db02dc00348218f761ed43db8e0f0f7238341aa80890faa25142d587ab1042196c3b487311db2354440c818707820ee414e833902920c9c6da48218c32183c22387b50f762b741e583c100a20884677452d8cb6186430783cb078200ec11082ef888636ec56e42938f6e1eec30c860f007219dc22141618d9a0bd414940e5808e2b72044c7b50f76061c3dc8e0d100602245a1853b05f603ea044c7b50f7651746a887b90f6e0224a2880c50dbe3a62044c7b50f7618641e683cb01122bac08080a281131ed43dc87bb1c1a517c703852d11ae20843db8e0f0b56061c3d5816107320bbc11580e518ee173c2ff808902cd058649587b50f7651746a887b91c1a517c703852d27e621b43db8e0f06aa061c3d583c107720ebca28871b0dde08ac0728c7706e636d413e8337021e05829f9c7bb0f6a0e9c12c8255198a33bc3da87b90f7638343d5945102024fcc38f545f8f6a1eeca2e8d51125621b43db8e0f06aa061c3dc8e0d0f5618641e683cb01ce03a463b822b05de0de41d79451020203140518dfd15d614cc12c82550e3e331467793f38c6e4fca0b0c8d710421edc3da87bb1c1e16ac0c387b91c1a1eac30c83cd07961bbc11580e518ee173c2ff816100b2022404f8aeaa8bb1ed43dc87bb1c1a200ca2e8b430f6e1ed43dd8e0f0f723834366828928be3a643738f47017637baa2fc7b50f7618641e683cb020202940518aeb008e2b746f7cdef000d517617a81870a7603eaa2dc8071083244c420486f875e03f44379459925e2012a2bc86f075d51561e383c101520aaaa29c805125e1fc245fc7db117d51463db87b50f76383c3dc8e0d0d961b346fe80c51aa1513e1188efa90cb254c4324def8f761ed430c860f079a0f2c1e0843f084600e401d84211c16027c0a781251bde2bac5f88c7700ba044c722544d8cb6111aa25c8df1011512612886b2a57f4afc77a54479dd608bc7b554458072001aa21c0ab098d3b663668ed8a8831f6c0c4880901fd4fce1e583c727e550fe40f88d4a87b17fc3f9c805125e23623ecc7d90fe523463ee88d0a877242c40fc953103d50e637c8857123b24e448e5437864a4c92a1ac1d9035150ce9a58276916322c425b47c98f92000aa14c2b904553e2e08080a501e53d1e56e94191a96) (q (ReplayFast.packedGroup 6 0x2a3a71dc6190c1e1eec3db86770886181c72d8e4b1cca18b4319843708fe39a472b844f1c753b165dd86311d531e147c24ab59d322a440308ab49d33017402f8c1898b71eec3db86190c1e19dc2218fa9086e38ea62bc7bb0f6a316c62b8683182937663998dd89cd71edc3da874b026a1d22723c61f25de0f7271dcadd0f761edc6eb868119c2197c6ec4e378c32181c9fd8e109c63304c5664e1787a64e12708c7bb0f6a0f2c1dc86a50c5a08f2706c18705ee03fa705c7b304b618f43594df384d2027a6f7c68d08324c3c4834de38bb61ea26f0c5e10a35374e67d93171a6d36e615b83231b6b06dc6c2d2c90401352608480cc99e30b3c143838701dd103e2568271014110362068613081d33661b4877e9953128c2d7861c968b1ecc3584b438956027a576c2510d5d2bae36e85b70ef92aa63db83090db21caa488c0b7099523461aa8768908b17a41ca86230f51210e0c2848700c2209e2ff943f02cd202629883f6900b061c2e4811301b61fce0b1856b11a2209a38cc0ab09c2132238bc2fb0a7602362ff87f301f500963078619011a10fc01280390f6e1ed41e083b9000e029c05483371b721d2c373408d804a1edc3da83cd0c1e0f2c1e08de3283208846788051011a2fca32cc675044114b6319823e85f3186430783cb07820884221867c80574dfc0da402795d62d0a012c0250c4a1edc3da87b91c2202247a0863b198e009c1e583c7004a18cc0f94027804a189417c87b70f6a00ac30c83cb079a009c0508aed0f72384404483c703f2331c31d80871cc50be63198024821b39ac73187131cdd00ae01380250f6e1ed41e68615078e0be4086802b16890be631282f888274d5c0da440391da187a17ccaa91c6e1edc3da87b91c2202241e583c71c6218ec3898cc71c7607e428c8d8480571ed43db861907960f3401380a115da00ac31b84128057009c01286251c61009e0ca87b70f6a1ee47088089001e196466c802b0052009c6638b450c760be43fb81890a76516c07f402b8cb237bc66c800f15521edc3da87b91c2202243d583cb07722bb40c584030c76331c01581d9168a1c5c77e82fb0a7603fc73588090a5a237c48a88430d5d1c5e3da87b70cb21ee47088089080618ec663802b168a0764576818b1bde336400787ab07960ee438c871701fe202440288df125e24543f880910a5a1abc33f824504623522296c7b70f6a1864307865b0a5a111c5f980471bc5100e3da87b715da062c32c8def19b2003c0ca87b91c2202243d584030cfe1ac44888917122621dc40388450fee331c0158b4505f632a23fbc2f903a5100e0128659080618cc7cb8e630f6e1ed41e583b90fee3bd232cc00f004a0f5c3db87b50f72384404487ab07960ee46e984950c7214dc1fd888911be24543128e630cb22bb4018825d03b21ac477a88438cfe1fde1198e98804b1ed43db861907960f3401280a115da185442187f70821210e3da87b70c320f2c1e6802501422bb43dc8e110112374c31c88431cc6021c71848438f6a1edc30c83cb079a00940508aed0fef189c70547f58fee21dc44540258f6a1edc04487b91c22009431c8dd30c32185431b84088a5b0f3430783c12856053c2968006804b1edc3da87b91c2200946f0802519b236d46f787b50f6e1964576818b001e210c46f87f5012237cc48b8877108a20243dc8e111c1a331c0158ca9168937ce04487ab0d6237cc7974e0d83a206b4705c6211c15210e3da87b70cb22bb40128db51bde336400787b91c2202243d58843122a1ac433f8e0b035a078c66382f903a137be3db87b501120f3430c83cb1bdd36d60128cd901121edc3da87ab079a18641e58e631ec637cc6da86b11bdf126404f8aec9b6b003c3db87b51222244c6da8b45020238326dac8071262385c7b187b70f6a1ee470887ab0c2a181c17d853b0e3a03f437484f301a637ba66cc0890f6e1ed412d825d198e00a457640258f6e1ed40128cd91b6937ce3db87b50c32181c33f8455090237ca705c6190c0e0f2c1dc8e0a99b303e466c4025804a336601786598c320f2c1e6809e804b1edc3da860707720f340c08c79030a02246e98495001e1eec3dc87ab1c1a19640f181ed004a2bb412e8ea901221fd446f891519b2196c7cc4cd99c8e1edc3da8cd919e2083c7324ea98f6e1ed41e583b900b608f46a44e0d8f6e1ed430383b9079a060463c86191cc63d8c74781531d7a029c003803b1c19382e24082451c153a661228d489c1b3dec23d84511be5382e3db87b51be602246a486850f6e1ed46f987bb1a921a9402f8e689c0f24546fec8df0fe937be2918e089bc30be417d8cc700562d126dac1011689361e2c8859508464fda554d2f71e8e1edc3dc86190c1e10fc6c387b70f6a0f34307860707820ee401c842300760cdc0bf814f1b721d345548bf29b0f1b8405f86de9aef1444078481d8b560d543b58149129a237c40e4bed8f761edc31986250c5619dc5f640bf817e001a5f6cefb1dea1aa477b4bbb92562fb45dd811716c924ae4958c41022636ba6a8cec30d523af2677c0890f6e1ed45f98bed17761cdc32e8fa8993f0a841424c7788de10ba5cac0b125b51b9e373832706423c9a5c1c1171d952d0e3db87b50e992bae3db87b50c1e181c3a585968fbb1f744134aa98f6a24ac373cecb06463aa233ec7bb0f6e) (ReplayFast.packedGroup 6 0x90c3db860f029e332440d8ce119a6315c6948d2300da340a670c7b71f663bf45c84cd390361eec7a086811a79332656d806b04623d2a5d4c06b00b200f25c1c7bb0f6e183c30383cb0782165c211865895b701ac02c87bb0f6e1ed41e686190c1e0f2c1e083b90c5a38dc70886a100761084212809f029e19d43a48221067a19f403a8077045a2b6c555cb85008a2aaa56dc06b0c5a016471b87bb0f6e384421086750d4200ec21287b50e920f2c1e0822107720cf41e68619013e183c0a7867d00ea01dc1168449000a1b9c14382ad036e218e41d88d30fd601940338863022e1ce47654863808a2e3a03bc2131ded01d61e68059024a01d41168ccb199e301c6648cd3022e3afa03ac7b71e0a01dc753402780d601643dd87b70f6a0f2c1dc8415004e38dc12180751cd62b6c431867717062ea43e3823118b634ac69487331a452ea63da8ba919d1218e1e987bb0f6e0f2c1e082210cea10c496c820900d6016420a8e3707a6218c11692d295b701ac02c83cb079a186403a809f1cd60ee420a8e370486009c3dd87b70782049c09a8adb0cee0be45c18ba90f8e316c67082311a0533860fe87351a512ea630c84150c1e110c3dd8ce119ce33343418ba89707186420a860f0f761edc33b8443079601ac02c83b91c6e090c229886317521f1c1168cca95b7154c1e987bb0f6e0f2c1e08221263619d203ac06b00b2105471b802707a61edc3da80750f861d2c3a483110aa6218c20e889511a6213c10382311df618cc9bc8f6a90c7114c2288efb0c663daa03ac3cb00b20ee412184150c1e181c1e0833d0b2e01d44318d031b2a08c47974863882a183c3038597079a016409284531e5e30e40308d0680eb105430786070b2e0f3402c81250f6e1ed477e823108a6315c6958d291a4601b639a8b8280d71eec3db87b5079a183c30383c1077201ac0138863006e00e403a814f1d6e347477787c3067a165c7c38adb17760c9c33b8f7d042601b268ec6190c0e18b4319847895b7218c01c86190c1e0f04104803700d6009c75b83cd029e01d43da860707720cf42cb8f8717760c9c102884b1242239c5638f8108f21e143178f84958f18ac98a486380d6009c3dd87b70f6a0f3430c860f07960f041dc8e5b00761084212809f029e391433a874904423994738833d0cfa084c03bc32700db33b43998cde804f11243dd87b70c32181c20a8293006e01b403a807715b611e431980270cee2b1c3e18ee6804f0f4c20a87bb0f6e0f2c1e08209044219d42188419112a234c427820504060c44013886295b71eec3db87b50c5a2b6c33b8ac70f861d2c3a48ef70622154c98f4ac7882a183c1e083cd029e0be430c84430c0e0ee419e85971baa34749778dd7158e01145d64dd7882a0bbc2b292da9a3b375430c84150c1e110c3db81fd1b76347439a92f69bab105430786070b2e1edc6ea82ef25b615946764dd5882a183c30385970c32110c98b92f69b771054177832725b52b6e1e987bb0f6e0f2c1e082210cea10c496c42938c32181c71b847e80d71eec3db87b500d6394c01b803915b619dc7be821305252b6e01c80370f6e1ed4104829385262b6c3e1874b1dde0c44319820525824b5256dc0391f0200dc75b860f07820f340a787b50c0e0f2c1dc833d0b2e3e1c56d823f00e63b1256dceb71f0e0c9c30786070b2e1edc56d87851f0a18c4777822f1723341c3998d0c95b71ed4044881b0d0a366a149ceb7000a1eec3da83c1077218b431486a51dde3e1411387c3067a3e1c19382071b7221247898939050e20d4981406b8f761edc3da86190c1e10547da86771c7600dc2218adb00d61f0c3a587490622154c1498add25fa2254469884f040a081c3e386870d06375a3e3c2131f410a4e30783c1079a053c3dd87b70cee0f2c1dc8ba90526089c11f8e170c66113c21b8f6685271eec3db8677175210543e382931b76385c3408051172136ee3dd86870d0601445e942938f761edc33b86190c1e110c1e683cb05f236ec14980a31dee33560ec81a68f8f0f4c3dd8205109e234c44a841d0f8e1a043438cd0975310dc7d047c78f6a02246dd8ba919a901ae56d860f07820f3401b814f0f761edc33b8619082a110c30383b9067a165c9948add1baa3cbc6ec8f410d0e01ac03987c69bb31eec3db86770c321054307844315ba376462d4dd595ba1eec6ee8d911baa1a0477e5329882a183c303859707820f340a792db05de0c9c2b28bb300a2337256dc0370f761edc33b87b50c5a1a94113806b00e61f1c3e1874b0e923bdc1888553086e4e4410347c7882a183c1e083cd029e0be430c84430f6e181c1dc833d0b2e1f1c97b931715b61ccc39c8d9295b72f240228adaa62f336c39c8ce2a5ef105430786070b2e18642218ecb1f524b741098cdb022e302a3e3c4150c1e181c2cb83c1079a053c96d87c705de0c9c2b292ef9766011456542ef85de3afa676ccdd0e6a33b296dc4371f5138ee7da841507960ee471b82431cd21eec3db86771cca105430c860f1c76110c1178213086e332a7dac4150f761edc30c860f07960f04110843f0ce93d3e20a860f0c0e165c1e992fd08323cbc7a0cf411e8f1a1c34280889e831eec40d86811a122e4439c87de9e5f3b0c2b28fb290c7218c1178efd9d860c9c7d94ed787a64c1a56cc2270f8d2abe5578ad900c2)))) (q (q (ReplayFast.packedGroup 6 0x13b42658f7685f33e1477783c70772053c78982df056e0be240dc3110646053c78942ef8c1e181c2c8806f816a19f2036c7bb0f6a1a94224862b258238dc314862d07820ee4036806f05de14b419c87df816619f23e3c4e707c119f601380068a5b110c1e383b9029e0b7c17c8419082d110e3dd87b70cea19dc2188209277510663dd87b70c3e23ac47388d3124222544258419040a198c3308db2882f3bdc7d282b71e350be63db822b1ab21ccc6af42efa62607f639c87370049053e01383c7077202cc143814102d20b92037c62b2582154c989406d8f761edc9838419086219d496d406b80d6183c303859707820ee419e87b700da01bc7c38eb7064e053c7bd81fd172204920fecf8107960ee411f81bb0c623aa44a2414f9f020f2c1dc86270c4608fc1778f8480df01b41e083b9067a1eec3db83cb07a607f403786750cee10c49f182090406213c469889508324bf47a78f2f0aca08fc22786331d6501be0fe806d0c1e181c2cb83c107720cf43dd83cb00de1894319862f047e049467087851f4a3e6c76386a9064e053a037c1fd07a601b430786070b2e186423c92e907820ee419e83cb1dfa0c9c75f8eb3089e01bc6a886270c4608fc76382ef8f0a04920fec3d300da0f041dc833d0f761edc1e581fd1f5219d433b843127c60824101884f11a6225420c8f4f0a5a507a0fec06d1f660f041dc833d0f760f2c0fe8207109e234c44a82ef0c4a18cc7cf823f0d523422177c3d30f761edc30c860708f2507c6cc8d970cba10620fec06d1f663b2c30786070b2e1eec3dc83cd07960ee40fe86250c6618bc7cf823f1f721aa469e80891a82045c37586ed183634d467c80ed02f907f67d987b90f6a186430a860707960ee423c941f00de1aa47cf86270c4608fc7dc8d271a56348c37586ed022e348467a8c1501da148a037c3d30f761edc3468def1bda240433189391092080a036c62b258201b47c38eb7064e4ba2036c62b25821eec3db806f0c1e181c2cb862b258201b497483271d7e187c473812d9242212c03bc213040501b63dd87b700da01bea05867680db4ba47d4862b1ee618b47828ecb0c520f041dc833d078e1b9ca05930700da15847c980b7050e132c15682e509ce03b40db883b11a621fc1f083c107720cf420b92f680db4b7421892fc80d7089c1e083b9067a1eec3db806b00de0f4c036867508624f8c9838f4e80df183c30385971f0e3adc7c08327045e3d1c7778d1d00ed01b6035860f0c0e165c1e083b9067a1eec30c8d4b00da01bc096822f1e8e01dc23c8d1d17da3a9c0a7c5651b5104b63dd87b71f423cbc66e8da90cbe36b203bc7b70f6a36546cd87331b3101be3dd8efd03fa0c9c1178ebf1d4e189c3198d1d1aa23acc2278ce680db352c0358fb3045e3c143198d1d283e316a035c2270f761ed43528e370f6e01ac33b820900da3ae4563406d8f761edc71b82270f6a1a9403586750862112431592c10c3e23ac469889508323e1c1938eb680d7183c1e083cd029e181c2cb83b9067a1eec3db861907960884221806b00da07f4037812d0e6601dc6d98d930cc23df2096cbb300a2364203bc7b71bae1ccc6c9406f84263ea2036c6190c1e110c30385970f6e01b466e8cdf19b6375c3998f8680db1864307844307820f340a786070b2e01b41778dbb064e3e1a036d31719c61f7c5be406b8c32183c22183c1079a053c303859707720cf43da82f915ba33bc037892b05dd009e3dd87b70f6a0f3430c860f0c0e0f2c1e083b900d6016456d824300da1d2c3a48e6b025a009c2128423013e053c33a82210cfa33243dd87b70f6a01b43a48027084619d42c4874b06222b6c3e38f8d040a0f5496a402780da39ac3e187b50f6e1d2c18883cb00d601641dc8adb0486009c3dd87b905263e0477782310c4e18cc1038f7b25823d7442484551272349469388790c720f72036c3cb00d601641dc8adb0486009c3dd87b70c32183c036803b05263e0411880770cee110c7be8d1f04262e0a03bc02715b601b401d8f8100d608c47c3805905260f2c1e68619013e0ee412187b50c0e08241018849109624e4490887911ce01dc40d8f850f0a34ac55d812500ba04b460f481b80d6009c56d8f810462016414983cb0772090c3dd87b90c4618bc7bd92c11eba11541ee8d250c72349a092c7b5004a34fc39b8d0e80ef00ec7c3805907960f3430c809f0f761edc09a812f00ee2adc69487351a0501de3da807593e2187a036c3cb00d601641dc8adb04861eec3db83cd0c32183c30383c1067a01b433b8ba9013e053c092848108421094319867d154601d41188aab00d62b6c303861900b201b43dd87b70cee2ea409284810c660f2c1dc8243084210941e0833d079a027c307814f0cfa01d403b8aa30462112400286e7050e0ab44319346824b183c1e083cd029e01641e58619013e0ee419e812504861eec666842319a208c4669881b18ae2e0a668c60f07820f340a78ec31dfa1f1c5bd8c0902263372666c60f07820f340a780590796186404f83b9067a049412187bb0cfa2a8c664c23117062adc62bcab1008a2e2255bc681156e017460d4b8399a21a046664aa38c1e0f041e6814f1dfa1f1c66d865996f6011c551406d80d601643dd87b707960f04036829308421962036cb8307820ee419e83cd00d6016409283cb15b6) (q (ReplayFast.packedGroup 6 0x36dc11586ef0572369c73c8cd19556146a666c3d107c22b76001887912721f02012c089004a1eec3db867515ba1974a10441787720f1c16f87bb0f6e1ed46878d0d1a1233cc3998d07083e19d4680865d082d332617c9447045e0f449a08f1e84530ee41e382df0f6a1ac417c82291df61e147a38d9a8d631eec3dc87b51a06343c6858d0919e61bb43408fae84530ee41e382df0f761eac17c822f04523c7c15b822b1ab635543c3848b0d624e7c22e49459e0a10644a24c9787720f1c16f92bf02c233ca3efc3271c9639bc11787851a1d053e03587df029d32361e884ed18b71f2c25d484b8f761ee44258d811aca18ec6b347df804e11d421787df18af4d3c0034ba987a2504a55dcf9f1d7a0c9c97247df804e11d421785530c5a18ac314862107820ee419c87df0b162aec60f8ba91cf23c147808eeb1dbe0ae462d4ba98c4218b4314862b0aa62aec1dc83c705be2a8c5d48c571ee60c8c7874c578c4218b4314862b0aa62aec3dd87b50d4a089c62b8c5b8c5218ac30a86070a3618b41dc83c705be1edc1158ba906461cd47928f1509da35f262bc3d11f723c9c7c982b709da1f4c0db4abb9f3e3e6c7b181611e323e2419193628fbf18b41dc8629078e0b7c1e083390f761ed435282270c56188430786070b2a1b9c3ef8ba915764e3c7754ba98c5a188401387bb0f720f2c1e38d5b1aba18ec31c8c8d1aa6001c0fc812b005201f255dc6290c5a009c5518aab8162001a551cddb056e0afc73e49459f724cec79347df9dea058499f8f18829f18b431586290c420f1c1dc8e631cae053c092862b0c5218b472586211cc604343ef484b8f761ee464a8c970c72323a3efce5707a239bc3dd87b90c2a181c7208523057e13cc6bd8d790c7618e4015414f87a2392c7378e710f761ee41e383c107720ce472782df056e0c8c6ad8d5d045618ec31c86eb00550496172810d804e4be2037c2ad282501b66bc8c930c7635ea035c06b004e1eec3db806d00de396c7c38f81021a189c31986311a3a3dec9608f850f0a02243548f7d0cee0824092814f037e187c4738921109608041888323284a3c4a0a7cf851eba1ed430a860710fe3a2429184f31a7504967c28f5d0f6a185430382271e8e21fc7448523157504360368f81004e186430383cb077208fc777822f021a18bc23c887f0fbe3a247c383c107720ce478980bb06460ad4679410d80da3e04777822f1f0e009c7c28aa3024901be035806d0c32181c08686230c6218bc23c814f0fbe009c1e583b900da18c411f86190c0e18bc23c887f0f721ed430a80bb0e1e01bc28e481b9df63a5478f832308870ad499244199f6608bc782414f87960ee411f83d30f761edc3da8e711cd2398c7258e57045e113c6958d291a4a1cd435484431cc904361e9806b00da04340a786270c6634745558419175206fc0dd89450166206c1434c1b8f0a1a3a4a2c7b50c2a181c1e083b90672307c2918c1b17062e443c2894506463c3c73e844f1575306ea0f8c1b1e4d307e056867c98373dcc30a86070a463a845f6c4f3057235ba5d4cd1d0c66009c30a8607078e0ee443f852315b61f7c1704adb8f721ed456d44198c6610647dc4ac78f761ee46938d250c723442555c633004e1854303822710fe148c5558ac70fbe1ee43da83c107720ce405d8b911e8e1e141158df10dde37aa5c8cf6b1d2a3c7c27983230572355a5c1cf971d1e3c643c29428958f18cc013822710fe2aac20cd3430fbe0f4c1e083b906723c94191844308323e92555c6070c2a148c3dd87b51f663ee47b9941f1d4213cc296cdeb0d06379a0a7c06b00da043401387b90f6a186430a860707960f1c1dc823f029e14b4312847910fe148c1728aab158e2b6e6e98adb0dda1bac67b4adb8f6a1ee46e9822b0dde34ea563c3c70772009c43f82e5268633d43ef8dda95570f1c1dc8027079608fc43f82e50c0e185429182f9288e1f7c5554abb89e637aa555c7b507820ee419c8aab045e3d1c3c28edf0646366a555cefb1e3e3a5415b832309e6355a43fc169010514b6036814f0a5a21fc3ef812587960ee4036823f004e183c30383c707820ce416f8aab0f0a0494a16859095573bec78f82b7064633ca43fc06d07960ee411f814f0a5a21fc0138faf15460f4c3dd87b5078e0f041dc833905be3c941918d0f1a1233cc34086a90886105a43fc0271f363e5c3c2887f154702cc00349019272240243fc3c707720b7c0b0822a8a5b1f7c03682f90772053c1e980270c1e181c1e08339000e02d40568591257a157c43f8efb1dbe3d1c191852c90ff08bc9628f1f057e13c4a0e48639ab6357431d8c8c85f33ebc1178f0085df4e040db414f9f663c1411783d305de218c7dc8f0507a60be4793410d8f721ed430c861507960ee473882931cd239bc1218785011204341178f471c9637c431386331cc618e42048dc4821b02243dd87b90f6e1ed46a38d2b089e395c3128e63021a1aa431d8e65191650c433b406d80da089c31592c11c6e18a4316887f05de4ba43db87b50c2a181c188832303fa01bc0a78f0f1e4a3c5428d84ed125737fc39a8e0090ff18ac96086290c5a3c147dc82ef05f23c9c431c14f10370c4497442f9856e504a036c62b258238dc314862d0f761ed41e083b90d4a11240368f871f0a3d74177881b05f20ce405992f109ce) (ReplayFast.packedGroup 6 0x12ce30a86070a36009402c87bb0f6e18641e583b9047a334c2408d5515b60ab42598d1f1aa24d1c41e883510d224e447688490406082433b8ddf116611546b2d3591ec122ce3dd87b71a4a197c69444b395b60ab43038619004a016424080270f761ee43db87b51a42279c69a8d3b1a7234dc3408efb1ed63e340db845110763e04469842f1166154c25984cd0d961b7c7d54d55845a513a669c10d19a5354677584ed1de5335e1168ef499a7009402c8e1108921854303851b0f6e1ed41e383b905ca334c3a494270aa61f0c77593711de5334e20c83b919a60f04188833d01660a0c14e83cb0772009402c823d15b6384422486210f761ee43db83c703e635ac33b8d5119ae35e46be8d7b1926197c31d8f949aa300946a88d551abf0f441f08d5ba5da21226aac22d1d9a3bdc10782049aa7114c22a8f5c9aa33bac15f8e849a972b0402d8c2a9a7f11441774d3d89da3e4a68fcf6b09da3e32677c4511f01212e49c887907bb0f441ee412b8c5e0ee41e382df0c4a18ac1f38511154633bc425812a8fbf1ee43da87de9a3b344443d48e78eaa187c39f93a111cd0bbe1e882ee92570f4497581b683fb1edc3da892b03fa369c3998da49a333e342778e949a2324844814d01926e20a40ce4cf98ac24dc267bc7850e8124ae3db87b51256367a49dc74125c224ea66fc7b90f6a18543038cde8fb71eec3dc87da99df3c147cf8ce3109533a60db8ce780064e2441d4ce39e4e0ad47504ce18f0a2484481868e99a3187c001938911d533265c88cd11edd2e466648b908a5b1eec3da852d1a41337e05d851d0e1d009617c802499a73324668cf6109e23a12664c4ed09e63a2a5d4c2d301ed00963da87b71752009264bc4ef1999321656d8f9a99070f4497f4c578f6a1edc5d4c7490e96009c1e083b9066e04cc0034aa3954639e46ed82b91dbd2e467c784ef1d392e0e3a093a309752ca673c84ef1de5206e3dd87b910352aee31d863d1a311f6e6a08c850c7e345a114c10d0a39053e2c584ca804b009401393f682572e0c7cd406f815a05a407b406b815a001a012c14f00d60f041dc833d004a01bc095822915763abc19386310c661f6a55dc6310c663b0c7b58faf0cfa009c9a780b7085e3e34224931c845301bc318812b0dce18cc01283c107720cf411487db8fb61e147a9422980de1b9c319814f1ed63c7c1e88229029e01bc319863102560f041dc833d10a221b6052867c90a33ebc30a86070a462e42095c06f004a053c7d982f90255206e69b8c830c7634d220cc0a9050d0be60139394825718cc7b983d10c623ee41e083b9067a1b9c79387db02561a0c974412b8f761ee46d886ed264901be01283c107720cf40a780270f6e1ed41e5823f00de18bc095841905f20ab440d88511a1a343c3998c571a0d21460a7802500de18bc095841907820ee419e82f9055a206c30383cd05aa05f438687bb0f6e511c428822f0fb639e43418db31b4230ec39984ef01ae36a47798b29269e131c062828490a33b0c74a867d269e02dc95e856309de367a40dcefd064e3a9c759822f175110660a7802500de04ac1e583b9047e0f0419e80270f721edc3da860f0c0e1b9c20c8d0d1a1e1ccc6838595000e1f7e26080b101761c3a20cc6e7029e01bc317944707a2106415687df045e4c9476f47dfa64a3c7a20cc06f0c5e053ca2386e7004a04ac1e083b9067a01ac3dd87b90f6e1ed430786070e1e10643ed86831b661ccc6d48595098219f23edc6370f721ed430c8615011236dc31c84091b1d1f1e7a387bb0f6a365c3418d9a88331ed43dc870f09ce0f44013860f0c0e3b0c40d85130b2a4af42178563097611249b9412b87960ee411f83c1067a1eec3db8fb31e0a106409586e705f20ab40db883d106a21a449c88ed1092080c1048677261a3ea217cc62f0f721ed430a86070e1e3324143412b8f761ee46858d09258618ec984406f87960ee40a7823f004a18dc1e0833d00d61ed431a806f1ce239a43ef8e4480df009c237842f010604ac003402587820ee419e814f0f6a185430380250c4e18cc3188f9f1f2e3af47cd8f630f0a0c9c03782f905a6148c74784f31b4d0be63da87b91b6e1854303822b050e1bbc05785231b4d01be7b183d11d7a0c9c78c806f04530ab499240bf90a21d04434894080df1ed43dc8f9b1f2e1e146db80270c2a181c1158b830dde33446d3402587820ee419e814f0f761ee43da83cb047e0094311862f1f3e3e5c75e92bf1dea3d8c193820715760f446878d0910920ab434089390e1e21e43e3402587960ee40a7823f07820cf403587b5045201bc66f8625192e009405f8efb1d4e1f6c78040bf88921ee43da80bf19a60ab417c8d0f1a161e143758f6b19c2341217ccefd0f0a1a3c9718902817f1edc3da8ec7064e081c6878d0d10921ccc49c8d07106a4d3c982402587820ee419e80270f6a0be4a23886d1df63a9c3c28327004a107c6d785631de602dc26480bf050921b617c8449004e08bc761931d10da3e32670c3d109ce4bc266fc7b51f2e3af495f8f9b0fb71e143ed406f9e0a3ee47cf84190c4a3dcc1e8806f19a71854303828715b6332605780b70a39325e013894598ae10ba114c3cb0772053c11f83c1067a01ac20a80270f721ed430a8607078e0b7c3738c970c4a2514114841705f2332477d8edf0f0a))) (q (ReplayFast.packedGroup 6 0xee419c802502c23554303861900b212041e5823d0f761ee43da86e71a0634246858d0f055e105c34086ed045105861e583b9004a016411e87bb0f6a0f1c31086290d4a03ac77a8cd71ec6058416f844905de139c56d429385263bd220bc0251aaa2acc0db83cd906a24e442483cd1ee611547d943cd879a3bf419384551d650f366aa820685670ab4188828683fb0f2c1dc802500b208f403683c70782183c17c80eb1aaa07f415983e50c5e3c0416f8f2528220ce41e68fb885670f2c1dc802500b208f430782f901d6355431b806d004e186430384810c6a0acc55d842f0fbe19f2075c3cb0772009402c823d0f761ed431486a51c6e3c047928c8701d608b47dc8323082d183e33e86e907720f1c17c82df00da1eec3dc87b70f6a0f0405880b515460cdc3a586e710c514b649081530fd2019a275c0b10fad12ce38986f68527009455d92c100da50443dc87b50c6a3d8c7cb8f9f1ef61ccc20e888f127221e441a83e1268e139c156870e8453188498c41258b1610ba086ccf50f721ed469586ed1a4d03ae03687b70f6a16243a440e387a20f8437b887d011324144914075920a24f2036c02500b20f2c1dc806d0c5618cc317824501d6139c6aa80750386022456d8f011f1e0f549c3408980da18bc31983c70772049416f4075804a01b4319862b1aaa03ac02c83b9079609143178625004e0f1c0868229011201d47cd82b308a63e1421780e305263ee416f8c871e4a0f3619186b080eb01b431286330c5e009402c83b9079618ac12280eb1aaa0434114807501131ee43da8ef51e020acc1e68088852708a4086802500da18cc3158d5500b20ee41e582450c5e1894013829300ea3e6c1598453128a3e12159c7bb0f7231fc693863b1a4901d6114810d004a01b4319862b1aaa03ac273805907720f2c12287b515b60ab49a3883d10d223b41598075079b1eec3dc86eb0d023502159c7b90f6a34ac3758d2685271ee43da8ef51e023c143c280898112351c31d8c8a84530434012806d0c6618ac6aa80eb09ce01641dc83cb048a18bc31287b70f6a11241f281fd1dea3e6c56d82ad036e20f441a886912722424424868f1cbe1e14188932a821b009403686330c56355407584e700b20ee41e582450c5e009c1e38faf15b60b7c97c82e481d7009402c806d0c660ee41e5862b048a18bc01387b70f6a185430383c11aaa001c149822907d2147c075810d015a0cdc3a586e70d6108a601286330c56355402c83b907960914312822910350a4e1e68607077205fc05681808453009402c863307720f2c31582450f6a355469d87b91a6e1eec69a862f0c4a1edc14983e51a2a18e477a8f971f361e147cf874901c7163c3e1406d804a01641e686190c2a181c1e583b900da189c31686310a36090c15984b3199208a411884eb08aa3dbc56d81bd03fa027c07144eb804a01b43168631056608a4118862709660f2c1dc80590486181c30c84810f761ee43db8615078234946938ac70d5218ec2088ddf18fe0764a1742b38c0e183c30c802500b201b43168481004e1854318851b07960ee412182b3157610bc3da87b709d61d2c6c3842a89d70094036862d0c0e186402c84810c2a18c428d83cb0772090c1598abb05f2321a159c6310c5a189c3dd87b90f6a379c6f58de90a5a3ebc7cb86ed0c7635bc0de8cac81c7186430a84110cfa038c01642af9ec611547cb42299a3e3eba036c7b70f6a0f041dc822900da1d2c3a48337026619f2036c06d0452337c60f83c1077208a419c802500da18a46aa80590796091430386190902009c30786e70b2a340c2178aba83fb1ee43ed406d8452009402c87b90f6a1eac30c86150c0e0f2c1e383b90a360b7c03686350902091431b8d5515b63dbc7808f251f1e3ebc1e884551a4233d46958d2709d213ac15782b317221c74398892d0f1e24bc4ab406d84520ee41e382df0c2a181c28d802500b21edc3da83cb047a38dc7088c870e9601b460b8b29045a2b6c20b83231e4901b63da87b70452009402c8e37190e1d2c1e583b9047a18841e382df0c2a181c28d88b319ae07f403681f9183e0ee41e382df00b21eec3dc83cd0c0e2a8c0c08d791af6352c31c80291ac501b61dc83c705be01b460f8aa280db1eec3dc806c83fb1ee43da860f0c0e1b9c2ca8da71b46355c0fe86ed1f71321e3db87b507820ee419c83370b1e1d2260bcf731a7a3ee2594cd511e0122ce31087bb0f6a2b6c3528f6f1e023e6c22488b289673d8c7cd84ed1f1108a630a8607045212ca559ceeb08aa3bea259c025096618a46aa805907720f2c12286070c32120431187b90f6e1ed41e6870f055a0b540c0881b156606dc41e883510d224e44768849182e1d2c6438b291ac9321e3dd87b90f6e1ed46928d2b1a4e34a468187351ee63e7c31c892a982f00941888e5e9653115468c4ab396523baa40dc0590f761ee43da83cd0c320f2c6908d351a7634dc60b868100ba3e5c559881b0c7202840148d149577354c6778f6a8967009402c87b70f6a186430a860707960ee428d84b31ede3c041e8823d157612047d7845517221d2c19a87c297231edc012822d1a521ed46958fb90e6a4b5472f4abb804a3c0411683cb0772016411e86211c223e6c22488b3021a2e423edc7db1576321c31c8c7c91670f443dd87b91a6a34dc1f0863b26ed) (q (ReplayFast.packedGroup 6 0x359e3a7878107621ea26b2c8f7267935868f0822d20e1357605584ca91db23b425d4d5788a2355679e83e09aa70f4c6684d51851209da6a5ced728452ade2b08ab69a8f01b44274d418c4a467a69ec2bf01c1349e69382029a774e4c1014d3785f619f255dc1c7157534d6118820291d7113c1e9861f261e23aa693c4371a4d34ae22783e09a4f508c34286689a4b0afc0db4d21a7b6038268fc825075d34662248151010534562a9841c9a17154c1e34d09a6021072681c22d036d3406965820299e3221441f4cef8a821caa671c5530975337e080803299b31bdc31f81b492330f4c48c4cd7845a080a669c7ad06f6246c3c84cc987e60f7a643c2a9286932160e181a698ff1c4c36a48fb91f6187a62bd36d096d30ae9c5885d04ed307e195828497230cb45c84c1784122f2a5c8c333079d2e0e2a780cc96870a940d54b2986220812576c28904f12bae1f683de95b70a243714ac789da13c485e4abb8016067255bc41d276a236a559c56111da236a551c7c50f7a4b9c99888df840a067c18888de92a70d9c3c04947a86612da3f1c2270405015e04380090f8a1f8c02b485584ee21540cf4945815e0b4c143493d86421ac249dc321127309e41028937851208240d5492f8e2624b6472891d0ded248e1ac822090870df442149218202032a48dc8dd12b5246696f886325ce187c9878213086e241410292fd0ea60c442a9874e9227084c1024905842610dc3354903866a02cc14248fba6c212da035c03700d523c63e088efa5da0f7a476d3b525f91fe613b87f901bd23ae21b942291c71584190841d04f6217c44b48e1815e0a1a3dfc2890f7d237e144828491b7158425d48d9a61e107246bc20d0405235622883e091a71abc468cd6d107d1f4e1ea87d285d30dec17448cd87aa2e0a3f9c1850fe5232e1e98dee918b1a1c55b471783121c5a402c5a1100921163d78d7e8f6b1ed4422481d830e2072092c03b024922ee29a8e0c91671ecc57648a9815e33c2404c48f1011229e3d788d0913b1ec476c48998f6651223dcc7b9280d22563dc93d28e3f1ec438f471d8f621c720a4c18702911e3e3d6878e8f231eb43c8478d8f5a1e3238dc7b10e351d963d7876487bf0f441ef46b38f661aca07fc18901fd03ee0c480fa81fb062407e47678f5e1d9a3b5c7af0ed51d8e3d787628ed31ebc3b4441d87a61072357c7b30d5d222646f88a890d3237c444482591be2092001c8690005217e434885e902b21a440a47ff90d21ffa409c8d310251ff646987fc8fcb234c3f248859226229a43fc913113921e649788c490ef24bc45d4875925e2212433c92f10cd21ce4a388cc90e3251c44c486d92a6232a435c90512352046482881090c7248447d47e392421f8a42dc93911e11f8649c87e090a724dc48c4851926e23ba30fc8eb0c3d17fe47085fe907f236c2ff483d91b217fa41ac8d70bfd20a646a85fe875f21cc1d747d190e20eba001c7d100051f063e08002896f0f5425b44bb87aa12ea0b1c18502c505960c281648123062c04843e187a20f820b3c18502cd206e24a8e0a8fdb1ed46f147b78f6e2baa3f5c7b719b11fa60c98df28fbf064c5a147db86b24ff23ebc7b31f311f362a29404824f063c09347c789464fe23ddc3052799028e0c980a2813b064c04e409b8326026a050c1930141027e0c9809e830306340c0417d831a05f2362c7bb0d891b0e3dd86c28d831eec36046bf8f761afa3e1c7b325751e063db87808e5f1ee439747a98f6a1ea2396c7b90e591cae3dc872a8e531ee439447278f721c9a0bdc18d02f505fe0c6817e8f4f1ed43d347a58f6a1e923d1c7b50f451dfe3db877e8efb1edc3be477b8f6e1dea207c193081d1eae1b293e28dcf24bc41f46b184f60f34102467d875e17fc9f688748c3318ac88e46159a0220ca307cd610339181e30f88e3126e20a430344eb8c3e23ac46987cd09d5181e006819c89d70034001448390d60eba23ec3af10ee21d220bc27b040e0f369e1885a87971d4c3a743c7815a05a4a0d43c1806e21fa115c3d109da08aa1dcc61f25a2240a123c4830c0a11f2120c241076a091a17cc15318290abe1e8802a8527254c429422b8abe4dba114c741276622520fec3d11a9d06ee3c2893a82c34bb442b410da75e06da075c153276102ee43487ec80db234c3f5402789e60f82012c3cb078e0f041dc8027004a016403682f9017618ac319862f048a21b416f8aa3000e02d462b8d55066e1b9c67940bb80da009ca1683c107720be462b83390c0e18640128059017618b4240810d037a06ec318806d004e1b9c35887c71f662aac42840bb85f204340e1806d004a016401386190c0e0f2c1e083b9047a315c19c886d01d602ec2408d5502c22aec5598125079a06ca0b0c7b70f6a340c6958d2919ea1cd46718f0481d70be462b886d07820ee419c806d004a016430a86070c5203ac71b852302c21b9c0a7c0b5029d05861dc83c705be1ee430a86071546148c1158d570dd63572095cc2b00ba2b02086c67d05f20f2c1dc802500b20434316824309d601b2086c06d004a01641e583c7077208f40fe82f918ae043431586250c5e04ac6aa82df1909043601281611aaa181c30c805909020f2c1dc823d00da009c3db87b5078e0f0419c8229024a2aec6958d291a060a4c39a86231f720b7c08642298782) (ReplayFast.packedGroup 6 0x11d4215541d8a821c9aa0cc4a51d8d504e24f86bea823504418381a8a82300b43ef8d64a817502c2298455242d502e9148451243d501e1ca85e902fd50162d8877e80e3098c038809ea803180422353fb8bb61d1c3d24eef87263bba9dac5d727694fe625380a2a7e71dcc3a453ed8d5219a29f0cf2f0ecd4f762188054a7a70a8c0f4c1e903514f3625486c4a7870d8c9a74445834e0d7c0d44441888a183422045e58bca1e9a777c5e51ddd4f060f081c091e71c4c4798644a77b157c9d753bb8b12132a9dac53f0c394ece229841ca75f10749da84baa74b16bc21f53a385fe4e3a9c8c38d01da06062f18180a71f099c1ac83409ceb39d470f9389832606449c44fa1831a06447d0538983b200b29c2c18f032202a49de5381979613929bfc4ef26f94dde19c8136a6e7063c0c880a901954dc60c9819100594dbe33b867906c616ec3be5363893e1a6c13286c491e73cf447953598c0a18346e994270b254d3e33d867726871294362533b89521afa995c5e302f54ca607083e1263b1ffc440531b8a7a4c662ef83cea62f16242165315870e1774098817ca627159420e530d87a64c4a983d2c725da0f7c37781b49e1f0ad478752ff807210b297bc7031b454bc63828da2a5df150439652eb8a7a12f428f52e58162144c2634895861a2252366c52f01f50bd617a86cd0e35095e12b86aea5c717841c7870b0f494b861b386730efd23d60e6864511ea06d2729c589085a00142644d798b5e16d42644025804a394a654c0251af12e460128b908c3b009465443cf804a18721a0c025079d0cfe19f83b106814b7601d83369ab7356c1ee52db9f5e31c296cc1131771080664282009a1b343468787331a0d0ee61dc868ea5ab070c0d452d38baa0e04a0052d187021e42579cb4f01ae2bca966c9510f214b2e5e48c510222364266dc0b50b1a04e25beccdb16fa04446054c0d9692303408a8c08a58b017402d8d3aa58307340d952bf864e081a95ec4f3057e00aa95dc2b504ed3ee69c982049f6b1c4c3548a4a9f67146416f4faf9b5a04445f54fab8fce01927d4c56526153e9647b888c9f430b4c0774f9f8fea0fea7cdc56109713e669f5883c9e330ee460d46f39e321bca7cbd333264609da7cac3d30c3d3e4e998819e9f1f0544113808291d34d7c4744c5b87aa316a7c6c03901053e260a9811f27ba03825d4c0af17513e1e9ab93469f0b13c462d4f818076162c2164f7d9a8e019a6c7cc37184603645804c418e6631026c5cd8b0d02363a7bdc4e1098d3dde1188d3a9ee7114472343db8dd60f6a7b7c323264924b615c892c9acb076401946f38f0a1bca335cd650cd53dae429933c9ecf0adc1774f63839206ca459c8b304f123d69c188f49ec30ab413b4e018386380269dcd3b2845315e62b83e09ebb00ec9fb4f538e261bca7a7c15300cd3d2e79e83dc817f02fc1034f47846606ca7a0c22f03653cbe2fb88349e4f02a41424f25845e504a78fc22f036d3c6e2af84ba8deb1bd478cc08926651f3e3e788ae8f971f2c25a4f1586461ac2459d34b09711d7612888b31216245448b895108fa23743ae87909e271c4c472885b0c893c3e67381b49097508c425888e9e0b00249c54f01845e4b4a77ed2e7040d3bee6b689589def02cc19c47f18fe23bd6a2c80fe9de751041d74135826a001a303c20d0c0d3bbe35187a89dd70c0c3964ee7831620fc41e87d928b202441d380fe86c34ffc1b080cc9dbf16e476cc35b27fd3b5e2d685969d9b02a49e04ecb86ca0882763c2650d853b161c8817e9d871aa46b286689d7f02c42634ebd8b1a02d42644add95ba0f7275cc7130c8537561e992df25ce4da46888dd49d6f0a141418311055a4b32759c08300fa3abe13180a29d5308bc03b4ea78c4a4772750c44f2845068e0e181a29d3b13b41f04e9582c209da747c2fd05c13a2e0d381a904120a246cd4e8986424cea742ce8f1d1a0f3a73ec16d0472020a693c3d325be218c9b492e70426349a73cc5f727e937566ea82029ce34e341024e11845a3842737c05f012139ae15f81b49cd30a746d04e6589ce398e2c680b5099532161048c849cb70ae413d4e5782fa020a729c35f04be0f3a720c7531c81393e47092089c97117c9cf8b4483630adc0d84e45856e09da720c7130da538de1018209034e070c0d94e119c6e384271dc4a50d8d38de0e183d3270d38461e9940b034d383628d80f0879b0ab41e642998532307a1e6c1a9034e0a241048277079a080a705c26b0d85380614481a89bff0adc6cb832110ae1ac49638209190a06d26f9c2b71aa306d40e18d509be30a746f7c1ed035120e604488389aa335440d447618ec2167c33e4deb886e1144a114d3d89e234f26f4c4ed07bd379e9f087909bc70c140fc4ddf853e0a0a6eec4a70fd1376e427885d1275376669290bc9a7734ec44b4dd789ce0f826ead4230cc21a326e9c0b7050d371619084169b774e4c4844db38aa6132c2738d2a9b6318cc8f044eb87a613aa6d7c3212285369e3a7874b071e1fb26d2c7510e920d743c04da386061caa6d0c0b70509366e1028d99879a09e2173cd8704090b8e17383b305c5365e19093349b27045c0334d8786221d423f9c5c90fe536060558d7f89be13226bec887107d35ee2a284089af315cc2bf861c9adf105401e4d5d8aa635726b5c0ab0991))))) (q (q (q (ReplayFast.packedGroup 6 0x3e745f386e90d921aa412e878d12aa25742fb847d0ece0bcc2d28b9907b71b6c5ec431f811e3e9c0c7818d063e2f9c32e92cb073f186c3088446863f063c0c98a79032252743288b73006a006c71e42c38ea618241db82c30e9e1e92161c34b0f5e06340c78b5d06e6064c53c8b09011e060c30d83c903221ba437f86fd174603d406a82ed1d3e1e543618be704ba0c8424188650585023e30483b70e620f6c3d2831f0dfe1bf40478327031a064407a8611077e1cc43bf81930306063c30d83c918722b2c6d68bb3164e367c6ac87af0b560d5406d852f0b9e0bb41bc8e910eaa3a5c39086c71b52097424c867c811f1cc430483b70f4a1ba43d38611077e1dfc0c681830322155c2b1855d073e24c461f87af011e044c57a8d8f186e14bc3abc83d10f213e2047c7af031a064407a81930306063c5a88a6f17362ec406a82ed06f214bc27c8e911192230c3ad880b090620a404780fc873f06340c78756863f0f6c30883bf0e621dfc0c6818f063e0e7c3abc117022a1cdc5b1439f8e6218241db87a50dd21e9c0c9818f176e0e7c3ab8af5022629bc24c848d176a1a5c5d74757926214ec17d8611077e1cc43bf8c3f0f5e15742ab81930306063c30d83c919da237431b89330d8e1c6c3ab867d1f32044c537825d17693e660c9818d1516097461d439f8c220efc398877f187e24c430483b70f4e19fc3d286e91f320e7a5dbc18d031e30f40898bb6987f06340c78c3e9f33064c0c78af502260df45378b8509321a645da4af5832606345458499091a30ec34b8c34926306340c7819115ea044c580439f87360e641cf855d0aae06340c1818f0c360f2429d8ced11ba18dc49989150d8e1c6c3aa86af1876044c5da431f8e6218241db83db0f4e19fc3d286e90c220efc3bf8193031a060c30d83c9032224c4363949f063e30e45658dad164e36ac6d487af06aa0bec29d825d09323e64405847d02aa03ea18fc193031a060c18c831f161204446378c711522526c636549f8326060c0c7819117662fac5f48a7915f62f9c18c831f29371ebc17d853b04ba126423e8f99926a245c38d87550d5d24c63988609076e0f6c3d286e90f4e18441df877f0c6e0c9c4984f6597d204446374d0d822216ac6384b09831a063c0c88b0902222bea676c7b105f614ec7cc871c926319fc0c9818d0306063c0c88c39159636b45d98b271b561ebc2d582fb0a761c7449889331ada513c6d486971b2a174c24688dc87b718441df87310efe064c0c6818f0c360f240c88bbb0f5a525c96c8c39159636b45d98b270baa16aca4d83db04aa097412c824f19da36a464e8d0d1c161b1c32986550d3636ac6c68d950a76007424b805d1dcd0f6e0c78bb30c220efc398877f1b5a16ac1aa818d187217541c08191164e064c56587ad0306186c1e4949f075e11f44ae8935274e1ba4a508da90d8e18dc1ed8dab0ca2363424b85390cf90f6e0c78bb30c220efc398877f1b5a16ac0c68c390baa06445938193159628343d681830dd614ec6cf88dd0e3e125c24687551b1a0f6c6ca83e31ec952860c1847d122e064459381931596185c1e28499289e19f431b853b0e5a36aaa4fc18d187217541c08191164e064c56587ad0c2e0f140c182f705da0bec1798c9d1ab236ac6a6949d1b521264a4f872d290a1ba43828d9d274e367c294891aa93f18dc32b8b451b1a245429c88dca93b186c1e486530d8d526e30883bf0e621dfc0c6818f1776525c96c8bb31b5a0d5461c85d50702064c56587ad0c360f2433f86c31b521a0c12e84991a1a064459381931596063461c818307920edc11f824300b2347c6ac81b9193a006c17b949981221f643e84d1f81aa0bb468f8166a92f06340c787390e6a4b6a96cc18d031e1ccc61fd2d9187d52561178e88a9270e4c34f82450c621ea2a48c3d51ff9523e106819ca91b0f5492d411b901e046aa45c2310d1914ce29986cb0e3552262d993fea90f18843d440ed81da178c0be548586121b6c397548384d2028a7becf7d040d5206216849b085d51fe21d8f80a8fb1db43a746938d2651ee24f86c4a8f32164457827909720a2426680cea8ef17a43d2547581660a1417e8286a79f180c30293cf07d54e8e1c181ab274606a298dc49b1af2132c98d84c8a8e70cc41688dd2a8e34b7c6888c42a6a70f549a95415816650527d9c3c5031a0edc0c880ef1f6603c29a6c4f1269951be27380f0a8db06340c88b0501b2314a16dc18d032202b416d80eea8d713bc15a934ca8d3064c0c6807ca8cf4dd41ee546583260634a31c46f00f935de1f6802e902f06340c880b11aed19ae3aa866a829305240b1881f102d518607d945928ad517e30b86090c6218cc2914b11831a06445fc80d516212af60c98191191e2c7400d8abc86570cac3a54071894201c2a2ec29d0351516e2b184baa8ab00b401984ab0fd1088e77682bf1d0d087e10f83bd0445514e17e81a8a8a300cc016853f09560f3aa27c25d09322d12292c2fb0a7603f4a2980908a4314943018520a89b14fc28d544980b60df40b354478926168c41e426185fe09840dc81f8a8830bec38d543f87a648f2a19c0b728660a1ca17d3b7070e05fc286942ea86702dc1c69391286305fca17c5dd099550b62b184b8a857086410b8340a8530e3c2f0870b0f5150961b187b6a84300e4237842aa83f) (ReplayFast.packedGroup 6 0x24c4304818f077e18441e483b70d3e1ea437486e7176e14ec1a7859f17721e0436494410e0e524c3848929176201645cd881f01b6059a1a7c1d3126214ec17d8193031e044c537849904ba1ecc11a85c903060efc30883c919da19f446e863b12662da438d86c90f0230fc5c0834f121e2e5a373c609076e1ea40c9818f022629bc24c825d0f66172449883c5031a060c1df86110792064437f83cb173603d45d880d505da3a442978e930d523a1439087811d2e1d8461f4235831e074c089818d07020df41bc8bbb170a246c5cd41d3846a186c1e481d31b5214ce36182f58c421b1a149c5d525a1074e0c88235164e074c6d5853b05f60a4c0c78bb303262b2c0c68c390306097424c82f5028a057217ac191164e064c565818d1872063c1c0815902aa0df41bc8bbb0a4a341c6ac82f5001e006c1308c9c82bb057424c825d06e3051c33e415d84ba05721a6c25d0a760bec1aa834d02bb05740ab9460869b0d542d5849904ba14ec17d867d02aa1c5a0e9c293046a0644593818f1766064c565818d1872023c30b83c503060efc308834d03a60bdc17682f3193a35646a6949d0dfe36a45dd84990baa0dc43c0872b112a3ebc3748d8d0b5614e4969437183222c9c0c78bb3031a30e40c186c90db61b646ce8faf0b4e14d49f04293846a06340c7861b07921ecc3d68da91776089634886c283a708d43af834d05260644593818f1766064c565818d1872023c30b83c503060efc30883c9075e4fd4a2b944b0bf217dc3738d8d0a66327400d88bb1b3a0dc43c0872f1f5e18dc32885ab114e074c6d481950cbe089466e4533846a1d7c1a6829303262b2c047949d0a6612646d4475f831a30e40c7838106f22eec37f8d58869b063c11a8bb3031a30e41df8611069a0d546a68d8f1f5d14ce0c88b27031e2ecc0c98acb031a30e430b8183075e4fd4a2585f70bf2363444a83711b3a169c29a85330cf917e6a2585390e390dc636486d71f5e16ac3b3429383262b2c12c825d193a52746d44235811e064c0c68183031e2c2411a811106922a4414985ed0bf217cc29a852f0a7214ec62f8c65189231bc1b883cb17761e343dd847d04b20974600875f18d91eee30b818d05ee0bcc6008c210db622523c6c617078a06344ae894f0f1e1ba439586c90dae1e321e5c6170c120f141db86fd17d50dc60c6818f06de0dd461682c38dfe2eea149c18d046a04440c98a9106922c240c1818f0586300400d825905ee0f2c5dd837118da1ecc149836f185a1bfc637863b05ee096400d818d031e0efc1e48045181a03fc1128807032a21043fb429385ee0a4a1b8c193031a2a440c1861b07921b0c34b87bb18aa020460c848d1d320dc4709949887972c2417b8193031a0444548834903061eb41ba82928587063411a811103262a44584808f0306063c1df861107960b0c1cc82ed05f60bcc6168c6f1842527463684990dfe2eec3c586e90e0a31942e6878f12b623746868d8f8db21e023c5c18d031e044437f8bbb03262a4424c83490c2e0f140c18aa90e5a368c6868c710e9a18dc3648fb70ece252c4a68d6d11ba1e2ca2746ff8c2e18241e283b70dfe2faea43872c85870c741614be987920edc11f491b8c120edc34f87090f511eee30d83c90d321b0a161c23502220f2c0c9818d1522023c0c1818f077e186c30883c90586093c12e8c1918da1b0c3af867f0d361a646248c5517761d4424b85d10efe1e44686891a8f1b1d9c63842c3830608d408883cb0692515ca2c8b09058603fa3afc61b07921954363471d803a03fa1e5c18d0f661ec4636949d18dd0b0e11a818d02222c240c98a91003a312400786170c364f5a11ac18f077e18440c882c317d61e0411a83158db21b5c06842938036096477942358c220efc0c782c317d61e040c68b5d06e62c2430d83c917d20f2c3638be70e3a08d41a38345062a2dfc5cc829316e618ec78b829f04490a4e1df83c9121d08d60c7819314f2126412e853b05f61ec4364860903060edc23e8483075e24d448b881f052637f438f94410c7218ec3748bc30f5219fc3578235031e064c53c818d16ba185c30d85d30b9e056c5e88bdf01220f8c3adc00f082108d60c78993080618241db86e90f5219fc0c7819314f209740c68b5d27064e4c03b944900b639ac11a471d831e0b0c5f58611077e1d443bf43cb8c220efc3bf875105eb18241db8623290d0b0e0c6818f16ba0dcc584834b05862fa417d853b07960bd2299c15701f50bd63d7818f032629e40c68b5d011e18240c1861b07920edc7d382f50f4a2eec2ea85330c6e1b1c5f3825d0d52379a299c18d031e2d742ea87af032629e40c1853317ce097424c847d0cfa24d43af871e8a6706340c78b5d0baa1ebc0c98a790306186c1e486c30cfe1e444ab895b12ba4fac23e871f049e1d7c5c788dd0d3612345e842f58f5e063c0c98a79011e06340c1861b0dd20bd431b871d125224d44a8847d04aa093c12e8b7f171e2f9c70586990cfe1e345dd42f58dd2023c7d387af031e064c53c8617031a060c30d861107921b1c7ce8be70d52097431d865f08fa2dcc5bf895d126a1e3438d853305ea2eec3648bd917321eec272831f816e0a1c385891085870d2c3d78753031a063c5ae8373032629e4584808f0c2e0f140c1861b07920b0c3a68bbb1f4e0c7c363872d0e5e)) (q (ReplayFast.packedGroup 6 0x63461c88410c12063c30d83c9076e0d341c0837d1776341c34c839f0d890d360c88b270ebe308c29d86db188205140c98acb0056060c30d83c90e3e18dc3628845069a367a49ac5ab0ed521160c88b270ebe308c29d87b1188205140c98acb031a30e4420802b0cb6060c0c78255049e33746838c190ce21a646ac8d91177616ac3b584930baa3cba38fc7b10cb6211438f8dad126a19bc23e825519b91d7e36d8c41028a064c5658191164e2104015865b0c2e0f140c1875f1a9a38643978637150236a43dc8651193a00d400d8e349a9b21043af86db188205140c98acb03222c9c0c68c390056196c0c1818f28fa24a45dd87ad1a9a36a412e815d08fa17cc29a894f1b3a1dac36b8dac9a9b06340c78841005651f44948e8d17751b6e620814503262b2c0c88b27031a30e4420802b0cb6060c0c783a905da0bec1798b9b1846353437f8bbb0baa384c36c86db1ab236742d585350ed62534022804711ba337496584990ce236a2709c191164e0bec61182ed1736185c97b4c4183262b2c6208d9f808a3372620c6c903262b2c015834d04ba31021a6cc191ab2064c565802b069a31066208da8869b16ac3d7814503262b2c0c88b27031a30e4420802b0cb6185c1e28183031e0d3424c8c230e5e1d7c31b87d7122e35b423e8e9105da32745cd88950dfe36345dd85390baa20fa60cc193159600ac3398c18828b05144204c6d8ed6124c7974a8184ba12645404be7831e064c53c8bb3108200ac12a825d16fe19bc56948d18cda4b623b2c49911a21f5a18ac8410eca00aca3e86c90cb606340c781911b3e2eec18a818d031e2d441c085c9032629bc4988617078a064461f92d90b3e1d8c4a1894b12a235b43c787910dd219fc39686370fae2ed432986511cc22da23b2c02b28fa1b24420865b0c2e0f140c9818d031e064408a811714ce2bbc6cf8bbb0e72171c1ba886116c60d2c3b28943129625446b6878f0f221ba433f872d0c6e1f5c5af86530ca239845a348618322063c18a4291831a063c420802b28fa367c5dd8b5d06e62c2436481830632525c19286d917320bcc9fa886105212b4e0c6818f17ce044463646b5831a063c4208609076e1e945dd8617078a1cb4584802b0326064435a86530ca200d46008e13003600845694c01831a063c5b9811118013a366d58e8c9d230bdc0a2847c9d1b185c1e2872d03262b2c0c88b2700561ad43298651193a398601a801b1c2738f471c87851c6536ae30d83c90e42368e31486c49b3f18241db86fb0f49308e4208c231b553566420818d031e4b6a611c18d031e3d925cdc841031a063c6ac8c2302262e6a691c7510c120edc318862d0f513156113808095bf064c0c68c5515be016c6914d8f8a1e132a69bc629047d33b623a842e98e70f241db934498df09743574c418ce230660238d9091a7097424c88d297d714ec69b4bb9816e374c26582d328bd2ec63c286f892670a8479347b7816e36843db84c8925318241db891b8f4e243e31487a4805700ac420c18d031e04ec756470983da069a11ac9010d1508962768f6683a7114c7bb408f811e1cdc39a8c72811f310461c402b8c2e0f140c9818d0306063c1df86110322023c0e98225022e04545778a67046a2d7c3d9825d09322104015867f0e122eec3a883750efe1e445b1895512b225442cf834b0bee35b44148767168a14ec36486370e5e2d82384c02b031e074c1128117031a045411a870916bd20f677a883c8e13063c0c9818d14ce126412e819115de261c30b83c50c4218ac31686290d3e1a743968b4b01022d5c5b0805f1cda39547308e490c7218ec98392bd0f820044292402b831a063c0e98225022e045411a8b5f03222bbc30483b700561ea438386230e1203d45ad8b4f01b23a4c74886a91d1900ae48786c91082063c0e98225022e064c0c6811514ce08d45af849904ba1ecc0c88aef130e023c0c183bf0c222eec3a883750efe3e9c7d88b630d52167c1a587671f3a25344a786270c4a237423e8f031ee214bc29c82f705da00aa487c841031e074c11281170326063408a8a67046a2d7c24c825d0f660644577808f0c2e0f141df86110f02243c5b1874f1776167c1a58fa71f620dd4354891b1f3a14ec311872b16c1246e0c68191031e2bbc30b8183105219f44a882ed05f61e3c5a78b610dd2368a487c611077e1e0430483b70e9e1e9a420c1d3044a045c0c7818d022a18241db85c30b8e2d6c5dd86e7031e074c1128115022e06342e28b570b8e1a745dd47f7802233423b0c80b01fd1c5e34e87168e3706341f1846d186218e47bc47178c120edc373c7070f510e7e31187a8844b08940c681931516063c5a8861b0c22011c2238c32869f1cbc311872a844b18441df834f0efe08943a8434f831e074c0898235176a08940478c3f0e9a3e9c32e839f175908d630d83c90a6508960c781d30226186c1e48235044a2ed211ac18f03a6044c498808f0c2e18241e2818d076e064438b8235069e2edc37f83cb173603d406a8e9f0f2a2faa1a7c193031e044c5378b8500b6063c30b8193031a186c310862b0d3a0204730863908122eaa11ac1d30226063c38b8b85046a064c53785c9126218241df8611076e1ea437386e9176e14ec1a7859f17721e0436494410e0e1c244948bb11736207c06d94488e2f08d40e985c90226) (q (ReplayFast.packedGroup 6 0x30f44308c3f06aa1684015865b0ed6253c4a6818f28fa24a45dd87ad0522060c23e81b906f62e6a0dcc7ad031a064458081931516185c1e2818307920edc2fc847d18620dfc32b8c110e5a06e469b4291811621040478113031a045461e81911602064c545802b031e2fdc00d829128fa24a44308bbb25b24dc471e42919082022c0478115031a044c61e8617078a0d3a07dc499092e30ec3288c30811f022c42080fb062a023c1e286170c461cba130c7f1012103ee0c6818f176e045c5b0408f8116185c1e283150e55022e4208617078a064c0c7808f176629e407d825904ba2dcc569808b18461ee43298dab0e59022e04780fb031e064c53c808b04b22dcc1278b8f074e06345ae819115f60f141db853b04c203f406980d501ae2e8c5ef81b90e1a0b92130c08f01f62f9c6ac818f032629e412a8b7f005621045d9825d15a619c45e485a90746196c40185f706e21da2122c15302b650f407e408b831e064c0458a7881f706340c7808f16ba064457d819314f22ecc420834d075e01640a9805b00ba2e3c5e883db06320e841a28b9904c2308c29d80fb0056063c047834d075e01640c68b5d032629e402d8b8f00ba2f441ed8bb306320d145cc8261184621041a38b7f0cde2b4c5dd829102b60d241b9865b1002201c4a88d6d048a1acc31d8c00863306340c78841011e0d341d7805916ba064c53c805b171e01745e883db17761eb4148815b02a62ecc1b9819115f6185c1e28183063217cc61183cb0906515c4a894590f1e03f437485350e561b5c5ec45f38a760bec43743db87920edc35182428633063c047819314f206441ed8afa848b063c1e483b70f1e1e44376867f174606e41224291831e064c0478a79031a2d741d7884102a60d345d9837303222bec4c98183077e184439883190efa24a45dd87ad0522308c29d82fb28ae5164292c7f701f90ebe1a68349031e023c5d98841031a2d741b9819115f6064c53c899303060efc30883af0e620c643be892917761eb41488c2305f61f443ec87f701210ebe0c8818f011e2bec0c98a79075e0f6e4c980112716063c04789930c3d0ebe1a68349031e023c5d9818d16ba0dcc0c98a790056185c1e28183012237f41ed852518461cac1e58aa928fa2e6470d8345075d14960c78193011e29e41a4818d16ba064457d86170c120f141db852501a6035406b8ba317be0b841728bb90a3d0f6e0c78193011e29e41a480910fde25446fe8bb3031a2d741b9819115f6210437483db1846149406a80d702ae2e8c5ef878f0e162eea1edc34d031e023c5d9818d16ba0dcc0c183cb07b60ebc1a28b990df609821edc18f108206343d686fb17750f2e0c8818f011e2bec17682f317462e6437f8260869b0f2c1a6874d1ead0d360c7818d011e2d740c98a790c120edc1ed8bd1069a016c5c786a317d2348c3d3434d811e063c1ed8bd11ab20d342d28bd9031a21042d492cb0bd62ecc1a587af06922d741b9819115f6064c53c81831a3e2e8c37f8c2305f61f441d787d9104a02440b3800f003a035c5e18bdf07c61f321edc18f011e35641a685a517b2063442085a9259617ac5d9834b0f5e0d245ae837303222bec0c98a790306017468f8ba30dfe308c17d87d10fb22214048800f003a2f0c3e387cd082a0f5c22c43cb831e023c5d9832710810d366ac834d06e31cc430483b7031a063c4208d59011e2ecc39a891b17750d360c7808f17660d2c3d78349031a2d741b9819115f62104015865b0c2e0f140c18769128625344a7895108fa0bb417d82f31746308c5cc86ff177617543c788dd0dd214d41ed872a8693063c0478bb3031a2d741b9819115f6064c53c88410056196c0c183c90bf617d42498499091a4b2c5698bd10ce219b46ac8b8106921da44a7847d05ee0bec5b98c230ca61a4a1a4c8410c1206340c783b70e621cd40a2cbbb0d2e1e9a047c841028a0d341a4831d011d0d260c9818d108205140888a9100561ecc3d78ad318e219b41a4434d83260634420814502222a4412e8ad30056063c12a8c0d0ce20d260238c50811f0634420814502220d245848183031e0efc308808f0bda17cc29785350a7614e46328c5f184631241e587bb177611f43c68731292e1b5c3be408f831a21040a28111161200ac32d818f011e0bb417d82f3185a308c61086ff177609846ac8d0d0e9a525c453894d128625441a685cd18ca1c1435a878b15a50d360c9818d108205140888a910306237424c878f15a61ba435a4261877e184436c815d8ea21df2047c183028a0d240ae847d129e1f446b68193031a21040888a910056196c304818f076e0dc42f58045008e303496586730ce23564569876918de1cc4047867f0f4d05760c9818d108205140888a910056063c249849925962b4c0acc671008a30320a2c8410056064c0c68183031e0f240c88c39164e2b2c0a28c410db61d7c61187b10a760564a3e892917760e040ae8da90e3e18dc13086931b2909860c18841031a30e40c98acb03222c9c3af8c230f6214ec36d8145031e00ac0ac947d12522eec1c0815d1b521754620865b091a0dc412a8cdd0cde35642d588dd129a1daa0acc191164e1d7c611853b0f621b6c0a281931596063461c884103060d346d4825d093205740ac815506fa0de42928d071736003c00d801d193a36343278260869b) (ReplayFast.packedGroup 6 0x21040c7818d011603ec08b8183011e1ec408a819314ce064457782fb02ba303407f8bbb0a7600ac32d8609078a0f241db815916c6051441f8d6d0cde2d7c12e88d30eca093c33e867f0c6e2d1c1a287a9169a068431881f282bb0d1c12a847c82b3023c420808b01f604540c68191031e045c57782fb0a76064c53387b10056196c0c1834b0ed211f44a6825d04aa23745af8c0d092619c45aa40ff811e210404580fb022a06340c8818f022e2bbc17d853b0326299c3d8802b0cb6060c39c85c706ea03fc5b1859f06961da44a6894f11ba11f4249849904aa2d545af8671181903fe07d83750116171c39c808f108204540c68191031e045c57782fb0326299c3d8802b0cb6185c0c1861b01fe16745aa866d0ce62d7c606825d068e2a0423e86370c7225745a987910f1e1a04375840916ae0f8c5ad40ff8056210404580fb022a045c0a283750b8e1ce43c1808f031a06440c78aef05f614ec4c3819314ce1ec41e28183077e0edc41485ff12a2202c3c786e90dda1bac5a78b5b02b21fdc07e80d301fd05660c68191031e2bbc4c3819314ce185c304851f01a614920a2c18f03260634533849309322d543368b5e81ff0b843a887b681f7022c0c6884101fe044c0c98a8b008e022c42080ff022606340c7802b01f651f44948bbb0b8e064c54585a1011e24c417d853b0f6230cc0a28159031a064c54581831876126441e4145831a26840c987f7151503fe0458841031e064c537893101fe00444c68cd081ff06340c78841005603eca3e89291776022c5a885c9032629bc364808f12620bec29d87b10cb6060c07f8145176a05741d1825516f619c43378bad18da30fa0aec18f030624c40c98a6f031a2d442e48145176a0e04122849302ba23445d6414584ba126412240ff908200ac07d947d0116155c2aa87191f2103ee0478841011624c417d853b0f6200ac0c98183031e03ec2e4811314de03fc5da825d093205145bd81b9048a167c2ce8c3f0ce62eb20dcc18f0116210407d8113032629bc4c687f712610516420808b01f6044c0c7819314de26340208cd081ff064c0c7808b108203ec0898a6f0b92023c49882fb0a761ec40158609031a060c1db82c3028a2da40dc85ff11ba202c4a680ff16f6095418a8bad0cda0a4461f8b810e621ccc33e8bbb06fa1e9c34c8b8481ff0b0c0c9818f14de24c417d853b0cb60f141e4866f187e22745cb81a101fe003c00e81fb0caa2eaa18ac193031e012453742918586196c0c786710cda2e043b48c3e8373022c42080fb0226063c0a28b69032629bc047893105f61ec4015818d0926123424b8bad175e2eac338865516f606e412a8bbb07020c540ae41458056210404581130586064c0c78a6f0b92023c49882fb0a761ec4304818d03060edc1488493091a2eb45d7866d187e0c64398873302890c66089818f032629bc0c189310b920b0c1488493175a19b461f86711702006c12c865b02ba1da40aa894928b203f2161c18f0b3e167461f866d17590a4600d8259048b09142ff8ce5012105760c9818f14de196c0c185f509262eb4338866d170230fc23e894f0ed103ee420802b032606340c78a8b16a203ec0ae8493093230cc0ac8c3a81f7063407d8bf703262a2c047808b108200ac30483b70522124c24c8af5186630ec3d3866d0e9d0a46498818d03262a2c00d818f16a2168417d853b0f62196c3048183076e1d8448b85ff0b8a30d41278c3b03721a5c1cf424f8c761f5a07dc18d03262a2c420802b031e186c1e480fb1f3209541278c0d182219c4619849302ba192434c86c481f7022c0c6818f16a216840c98a8b011e210449882fb0a761ec4015865b030603ec5dd85c7052230c4161831502ba124c24c848d186630ec61a86710cda4d8c6068c3f18220d443b4837f1cf10576420808b031a063c5dd83150b8e2d442d0808f126214ec3d8802b0cb6060c1df861111ba2534453815d187d0c561df86110e621df496c42c3831a064c54581830c6e19541614291803a125c41e40fb811606340c78b510b42064c545808f108224c417d853b0f6200ac32d818301f60a4431b864905871d9461d4291831a064c54586170306186c1e4829118761b140dc867f15ea1a6461a88290bfe3044450880b0ec2017c22f871d001e0f5c2088c308523196c30483c503060f241db849911a617fc33f87610f52003c31881f881f70634420808b1262023c015865b0c120edc2f7855b0b8a170c61a8c3701f606e461d86e7031a064c54582fb0a76185c30d867f0e3631bc48a89170bf21d843ad8c308373186c1e486970d8903ee0c685ef0cb618dc07d86b30c9230ea07dc18d03262a2c49882fb122a17e43278c30811f022c420802b0cb6185c1e28193031a060c0c78191011e044c2d0811515162c0461e82910372225439787b9186218dc07d8c3b0a721ecc3eb89150bf2237417685c705862e6a0dcc291011621040478113031a045461e85a10056196c0c7861b07921b24a3e892910c22eec61f85c725b20d543b5894312a206e41cd8f990f22194c33f86c483731b24047884101160454089818d187a218461f83550b4200ac32d876b129635b44a18951031e51f44948bbb25b2171c14881931516185c1e281b907321e3c374872d0c6e194c07d86b3187506e6364808f1082022c08a8113031a)))) (q (q (ReplayFast.packedGroup 6 0x1fb26d5c785017d201640287409a6f1b840f48d369b530a240e193389b3f0bfc16f4d9d872a1ea26cac2090cf1339e673934698cb1db4632947c9a9b0c846a64d918eda1b926c6c1530466303a6acc2b7268d353615b8bba9a6f151c3964d238b2600aa690c1db034d347e0a9811e9a330c2c9dc4d0d8462081a2bcc46308d60f3c21e857908592ede15a8323176d30ce3a9867a8be70c8c619433b876e18441df833b0be5341e9b781aa8fa31ea43a4419d8fa20672678c5e10f4d30e615c8c3899c7054c67187c897bf054c5ef87c88e372394963871a99d323dc3334adb8e222b6a671c7fb01c133769d3816712bb1f744ae4c9d845e4e2c41d884f1c6d17be1a5846f0bde508264dc2a919362f2a61ec8af187a22d264dc1a90412070c9cc4c71845e38da5d9c0a9176531be96a81b498a34d5c6284c3ba72630ea636c74f18cb1d2462fc3890f51314615a8f971c0206d2624c6df18830c249774c3fa5be100c61ed2e71877217c49d4c39a1660ad48934c358ea60a243724c1186420ad49674baf856a33a25aed1c7016a4452453c1c91821225645380af1129210642080af214602cc42046a3975e02dc5ae45e587261a8c2f24c33a71a397a618c31104f530ae15a8c2a985b1f9c0334c2389ce0382610d39b0cd130661e78ca909ba130a608cce71e8d303623b8469079d2b2e565827a98034d5c6814bf78b1e10b2494d38b12512fae054918a97d302ec4844be7864609ea5efc811023d2f6619092c297a30e2c11e4bc98e2613c44964bc3856a4d1a5ddc22d267d2ee66788456976f08bc99f4bb585722ec2537cbb5016e29ba584c0a916112d4e5a980b1016e42e25dad0d3016248225d9c0a722052ebe86b80b1245d2eb61c3817c9757114468488d497472e8c05a80b121452e8e88580ad217d2e6e88680b5238521fe85d80ad220920fe43f883e9733029405590de972f029486e4b8f814e44fa5c2c0a722352e061138d1896ff13bc46d4b7b8156029c88f4b73814e02ac89e4b69910e22f25b0c323040d2d7691780af21f52d4e8c780af217d2d1e07c8b4696a3003410692f2969b11246eb4b4787da00ca593c00d10c51e563ca8750961302948694b0183920e8a57dc0a9231118560e486151ec5167e1e8859e8fbf00b43ef80328d8f09ac363494f9016253a48bc3d10c3d00c61f6803083a3074464d891695eb02ac56941a3834606d2569c0a924112b2e08f881310b92aa642e827895234ec41ee4a8b89e60ae49944a81856a340a53cc22d25f529be05790de9327115411881531ef9261e2c7842e80630214018493189b2130a494c84f19ad246e9d5806691f70f449c548dd86424c82469d14906424852468c4a50d7d22c622a83d1046251c2453c0a921712276690885683fb07f44004895814a42e2437c3210409218e1e88cd090c3029c8984845910222d432948419082440a403c4ef100e1fc2420c0ad217120f61e88e46905b029485d47d18fa219a240ec2b92871201e9b684ba900b217c4a046d989de0f4436c480389de15849be415d8d1a05747b1480189de0f823fbc39102f91fc627783de8fdf10bc21585d70b5e165210ec35f04391fae0a1811c8fb31d5439f47d190c620b23ddc2d5284d12de9a584b68f730e0c1a047b78e2624b23c6c74506ba1df23c5c2b91f2d1dfe217948126311dae3ca87488ecb17740bd47618322063c064475f84c602823adc3930f4d1c7e190932c8e3b0b4c0fd471b845e349238bc22f1ec51c2e05b82828e0b0c446d046ff87060cf2373c4ed0a491b6e2d685b508591b6600188b511b51b362a387268d6b158420e46af857e06d434cc83909651a5e1478e448cdf02c428184db098d195e26485d70a45195628184c68ca70f84328c44919c610ba327c0ab277519262c493170bf74c6c217441b8ac2106a2fcc28f257517ce2ca802a8bdf4ed421745c781924efc067459f89de22c22adc22f1d6d14ee0c48bea8a4b0f5447d42e98f5a0ba2249c7b30ec90f6e0c588d28797061496943af83b250421d3c18b288d09461bc880481f7094407d43a3801a523a1d0c3d100050e7e17f945285e70bcc366439b8f5e2072013c3d1004d07de24c8c6e83eb07dc1e181f4873300e4a3143738bae4baa1b8c0af1f410d3e2d588a682b302bc0ac408b8712022a076c38d01d90d362a39484869700e4a324349872a51da18ec3d1287d0c662a092f0862b02dc26342c387124fea148c5bb25c109562df87ea849f4c1c32242458b6e1dfa0fdc0af050506e627983de82bb344441b415985aa0a0a0a2c5b10ef9045612f823c81ff09bc324869281f71a145a2408fa106426c227908c81171d1c2ed87a6805706340c7884101fe2eec04580fb022e0454047802b0b8a2d5c2e1871716b5023e39889288057210407d831d031a063c42080ff1776023c04580fb022a064408b8aef05f614ec0c98a670f6200ac32d86170c12060c30d83b702b2245c0ae8c0d068e09540a285f50b3e16745b18b550cda2d7c54086af0c6e18e433f8b530f5218bc2044145929e196c0c68183031e17fc3b4814516c505760c78193031a299c0c1815d0bfe124c24c8b550ce22d7a0aec18d031e06e20acc08f1082022c07d8115031a06440c7811715de0bec0c98a670f6200ac0c1815d181a05640dcc59f0b3a2d8c3398b5482b3) (q (ReplayFast.packedGroup 6 0x63c1f28d3b1e2a3da477c8e6708a208b47604f159a760f241db823f0326063ca2b8f151c9208bc7604f1587920edc11f8193031e08c4760cb89008e2ac21f2c6090c3611e41f28f7e9d2702c467f43e5831a06447ad8eed1cb211541198b1b182a340406a93551d0d088e1f2822304123614317862b1df23c747d68ec1056e24f26dac609077e18441db8db487cb23149c2822304120f943158ef91e3a08b41018849258e3bd43178fac9c870ae478a43e5844618ac1f24e238c120efc30883b70672164401543e5832606341e483b7047e399c01b807a844708241118d8507ca348c7118037000a3ecc7494e2387920edc33f823f032606340538fb300f63a4a691c609077e18441db8d2287cb361411183c9076e19fc11f8193031a205c1f28cdb00f6390a1f2c817076e19fc3128d8504460f2411f8209032606341df81911d2600dc040833708920f94015802f0aa619fc7118ee3045e080c424884f258e4c3c7a0841d039a3de2749ce491c9a38fc11782b51a01336e0c6818f077e0edc05a8cdb26ed390e7248e4d1c86304471f4db5867a165c0154d85a70a2312111c62f0c3619fc1e48d85044618943624d858462182430d867f00b211fc1e483b7047e08240c68191102e33fc0778fb3055a3a4c142831128c22ad46da83351b0a4d1c7768ef10abe3c0a6dac2311b6a3bb477885611d49518630486110b260cd42c84e93855a08c410482031092213c963930f04fa4d1c0158eed0aa64eca67fc609077e18441db80af015a348a111c3b70c1219fc3d482310c36016423f83c9047e08241e28193031a063c0c882e504462c6c5588b89182a33d406a8e87008e3a4a462c3bf0792086a111c3c5076e0b940c9818d08a623147c1822319fd50e60c6946d18512b7e30b861b0c6650e255ac193031a2ad456f5457889e114c72a5453845a1852a25c45107b9511e3198f2aa88303c4a1fc4bd0195078e01681e3081150f61ea83d31ee9348e19b8d22a873189c208541787a20f4c7ad541188aa0f829fdc2a90ec129860108a609c63064c0c68e30a7d706843b053e588ea08fa719d385066d388e7118e331c3e38846088e249c63304c7188aad00c22a32718c193031a38c29f0c6090326063430d807b00fa08ec23c53d98aa60c440154e939d26074c71f4d3b9a763da40e98e549a774f647338e49045e113c69d53d988a2074c69d822d1df10b6e30b8609031a063c1df83b7032218cc1b883370266336c16d8e0ca7af0c349dfc26703f14ec60eb829503514e660de828283e302a414383b5070a22a4968810103e14e3e14f86e2890702dc1c38482a71b152407a536f83524e3c0d5477b8ef61e042b985b71d8d4db639692ef0a8e131a269c87709a54d8e27086e2a69b16dc3a4534b8f521fb42f08910a68b150c2a484c6a673076c0d4532984da028a990c3270646440a7cfc53d0b6e0f3a77dc38d01e605ea747c3630ef92d16079817c8bfb09f474745f18a6e007c31f8f9f012115b641a88730ad90fee1ec83fa87570f6422f439d8bfa0eac1ce85f10d022d1477d8790a63704840bf531987060b9295ec4ad25794c1e0f281a6a5770a7c95d4d9f871a367a765c2671d954bee13e80b712223b1c063813b027e00dc9c852f789ba13223dcc2fd0f7136661908d9910dd4bd61ea938aa5e31db4a3e874b0bb616b42c94cd9923a4b1c97684ed056e33646f44c219842080a975c10128a94b8606493e501994b4e3858da1035206ac16482cf271d101604c81ef080a00d2884d10925a615842b19258a5a749942b2924ca213452489e855f2275435e86b91172216157c88450d7a7b215942b191ba9d8f02dc264469b8db6435a163c49f0d363b1a0acd2e50a260b540ac80c501e907ee16380af25a607ea338c6711c154b6e313934ea5b3223c96ac90118354b4e1648307860e03ba241c38d050d0d161a284828b7f16fc9ff428181520a02241c2f109054b4616981c0a597040407852bd84e2027a95dd3a30509470e13b885725da06e287dc38b04ca0d02879c6e50dbe152c184872c8bf717ec21650d78a7a1dfa56ec3f315b9426e2d6853d0bae0f3a5c1cb830dc512a62548674a11b0aa40d44fb788de261a7d8d4810b7a111a38fc3d30e3d210e2e9884285d317341744faf87a6100a2bcc03b0af13e9e1ea94168927062c24943db8f660f6a1e5c7ad079517be01c85ee875f0f0c1d740fb891603ea5fbc03b17ed261e01d89868ebb1ebc3ae4fa1810e2b027cec31102a205026d4c1ab1b52069a44ec2b911393e66133836704413e461ac83369eef1db43a4460f8392183a7b3c191031e032a7b2c449084d2aee97a8aba9e8f4ee430593fe9e4f30448304ef5856e340a6f9d3831be53ade3a98eb69de70ed419b4eb7841219ea430c0a910c1227644e8e5a9d3f1db433d4e99a5be4ccc74bd2e7264624e26a8c2b51aa131be117820084eb0a2413a8c6e896f13b425b933484033a5c144827910ae216496392e7040206ca74bc1a90356070c1048d8503653a462f0875a9d1b113c9bf46c384de1b0a73cc0a7014a42aa730c62921e51c8639086de986b4c8c03a8279186a1cfa723c2b9269938f6277855f089e4df271bc4ed1c6b113c55b4e1b889e08aa70cc76d0ce91cee3c2873a814309b40504e138bc21e8a6ebc76d28fa1d2c9a78dad876a) (ReplayFast.packedGroup 6 0xdc411e81e30aa603c4003851b084610940098e5d097622b496381b7045e18ac7334013832606340c78013155e12d46658045170d12d602d805f189d078e40b80af06e2154c304818d031e18440c8801103c6164c2c8943d282a509c01b82ad01e2139c3e99373099a1f2c25a4aab8aa62aaa3e5c4cd0aa61f2c72e8aff041a4e1476a44b587920edc11e8ef11c9212d4457936915574bf420e844900251f4e7ba8eed1cb21f4c6814aa7911e225c96393931a06397c15683111ba52a1e5438e5e952b0ab40774a6b8b16163c1f24817822a3c22111c3bf076e1624015833711de336a08ac1150446205c7954a59806e336a478c3d111e1251e0c98191005d24f601c807d27ca01ea08ac1150446078e058818d031e0644a20411584e60efc1db802b066e088c40b80b104e618241e28193031a063c30d83b7032204e401d803708f603c4077851305be078c017862718e604520f1c6170326186c0c881e3081523be1df83b725b9231647788569097139c57542af832606340c880ef01e200b415684e703da0aba386cfa72716154c42e8c3100551a86227884a88f30c84756422384460f5c0528479031a064405280ef0e1a03c223cc6170c1206340c88e0c8447088c0c78191014a032c3b084cd051206340c880ef01e20ab4273894684473d7c31982228823185c30884e51ecd0f9616d818d031e0efc1db8e2306720cee01d813685b7182419d422384e602947d941ff87a63cca0dfc18d032235da00bc18f032250fa009c193031a004c00b81bf00a22a140308aa0837f064c0c6818f14d601845334017831a063c024805d008e2d22009cf790326063c553805114e5004600886310022004c46293890c12064c0c6861b032207fc00286330c5a11e43138adf010206fc077945f002e39fc0c6819104462c7458180db165d088e1118d6301ae3092111c0d901aa311a0ffc011002618cc9f041a1806e04e2095c2311e31004e6c28012802f305479540138026005c555801107ca06340c78cff1a4604dc16d8138802f00443198c730c2e182430d847b118a00449c48627082218b400b812b182a38c2095c6170c12148c30d847b076e0f141708e591c7e39347368e6728ae2fb200bc6090c3611ec1db83c505c23c3472a8f6d1d063da45a582b9046233d2009c8c500224e240ca83c5077e0f241db801318e6189c0958e751c7e3a1431980171d0504ae0c8818d000a03c400886170c1204ac319851a825700444628c730c12186c40b847b1e564e243138817022b185c30d8411182a38c472840178c2e182430d83d707e611ec2088e308027231400893890c2e18241e2861b076e034c17080131e2238947268f230c4e18cc78b847b0a463c3420883f308a213cc6df4013918a00449c48013022a005c3198e54822b00443198f6c802f034c008945f057223140089389002608240c986331c5a1ac41888323064200ac7b88eb10b1a3d7c2788fa08027034c30b86090326063430d83d708f6148c009801708a23e0c15c84f30255005e30b80d30c120f5c2918193032250e45f68e39010e297c06a8abe8027185c069860907ae148c00281930322387473682b909e62c84560801b27d6324a008c209044607fc6c2801300223bb47748edd1cee005c77f82b909e61ac4188832100563a942a980371756392200bc0170026004411182090c521a82009cd8503fe00141e2818d076e064407780f10e1a0b7a008cd8503fe088c10486090c360edc0088e871d0639ec0098e9b002e045423d8e3f045a114458d4017844618240c9818d0c360f241db862908f208fc0404013856e2bfc71f8037127a39ca008cd85078a0edc16e8013118a088ca0b81ff1b0a001410486170326186c0c8876105120684016801108223c347128f1707e607345888abc802707fc00287611b0a0f141db82dd1c3e088c10480130c423c343048193031a186c1e483b708f208fc78e8081045e515c58d401383fe23140d082890446505c1048011856a06440c9802d185600446cc8aff1c4200dc70e4011832606440098a9500222c3a009c1930322005c0098a589c3f36140ff80050446505c462819303223c443b08289034200b47178009185535de16a80ee91eb1c4c47a4c159e7e0fcc71442af878a064c1e48191038607e46bb82ae9637064c0c6819104062c6c5588c1510924bb41ee83e107da007406b802f1c3d2d2e5a58f5b28ae3da25a5c45108aa3dfa57fccd7150f4b2468146a18c12186c23c8eed1e2a3be21f2cdb519b6388a0ffc1ff07ca064c0c6807b0d4201f252bc0ad027107fe1119417118a08241db811516963d6c7768e59045a4fdc75a8a8714ae21240ff8321270a3c4252bc22d032606340c892ed258e340c0d982ad038603d49b884e714ae38ba543ceb51dda08b40c9818d03223a1c0a98aff150e080c424884f258e4e2c0d9801103864dc47174a5787be008400f8a569697088c304861b08f60edc08a94171696394269dc3bf076e38ca5a5c209032606340c78d3b08a23ba466b822d109e4c3c5a58a8714d63b0497e855302263ac47d6c0a702713b06104804d12512d2e116818d031e01745a5803f125134ee69d8ec11ef2508c9b4803f0f893de60238ec1831a063c5c4805b16ad34ee0c98ab1045a3b8a1f2c6090c36088c23c946907920edc11f82090326))) (q (ReplayFast.packedGroup 6 0x36a2025c1370622012a08dc8ef1f4e13c42778f510c5e3caa025c4af0c2e063c30881910ec2032c14484cd09ca22cc1508f08809308b49848cd680270f546684011809600445fb8049077e0f241db80130aa600ac719821a802723bc025801117ee3ab40098e5102a6063408d83d5135a162479c411b91de012c0088bf71d5a004c7288153002e0f140c683b702363c240aa800d00123b4c71493891dc60b7415a8183184d0556009804b00222fdc7568321037d046e009804b00222fdc024820914da06fc18880a9270a0a143e98ed280270044025801311dd0126025801117ee3ab4477881702a63944009c0390696068497f93171e5611242a9937f1e71004600986090c22104423d8593016e154c0c9818f00961964728801114da23bc756881702aa055c79981ff1c2a0634557800327160c4418b8111112e213c143811b25fa107406b8437086610d42248f4501023a7c11382030416012429d8a77063229f223dc01314da07fc01583112716213c102820d08f5046e0c9818f0322046c578804914a919662088ead11de054c00888168823012c0098f3303fe06340c79415066a00dc008802b1ca229b4001889718e62aaa009c0110025046647787c910220462009cf091e66064c0c6818f077e0edc00984111d5a0cdc190865916f910467998013102e3c240ff804b11de064c2088f4d15623a7c7a2843702362a9406a80d7258a1c347288a591e711046784804b031e06449f886c9051210442c6802b0622366a009c04b041a084c7698f451d3e069c33c8a8f082229647288c7301fe004a547c20d1da63c241df83b71d5a0cdc1908ddb0056204c987855325fa299e028811c94bb185c1df86110322139415092e08823029c208481794ce205a08dc18f03222bdc0c981911632011452e411982a604649ec811a94cf064c0c6818f14ce2d540228a8e94cf064c0c6818f00a2012453347d385124bca236c4ef1f4d084601c941e834300e4a34404b8422012c536846d03fe36d479980b30fa639440d08553155f064c0c680031122225c113841d08920202542c4f11f4d1f4e23681ff009629b410887d2902f064c0c6818f18162d240238a848fa7224411682311dc618b47a4446d842223bc0c683bf076e08fc728846d07aa3ce43e5833d1d5a054c4d0446d8096084411f8e5114da224411382310fa63d24224846d102e3caa536c00d08f5205e47780031102009c3148f50847f23bc1a58f2b0072064c0c683c9076e01f403d844908ea089c11f820710924bb401386311ea11f4e00982091ce11df611888908423012c108847ba70a3b4a108c04b062200ac2a98211016e0f943e588170022374c6d083c91ca23ccc006820d08f610745558451288e2f4223dc2891f2622321f2cead064e3d5a19dc3d11e550ce60a982e98f0a26ca08dc15302361f1216dc449199908460158609031a063c30885950b2202cc19d41838326063c026804314d9012e4778f0905b60f9410883bf076e0ce41e2804b127a29643b082ab030600247ab8e511c520c8c9c48a791dc5012e78482db0c220efc108877d076e0ce401585531e9a3ab47ab8a9500961f647a287610cf60a241048d9885b702ac16d421184220f9416dc0a705b508461df83b7067202ac557893d14b200445588f09030700447ab81ff1ca20c8c477802b0aa618240c1861b27161f14427885d127e4da4102820717ce396c13c874104160844113823105d22aac00987d31f06143c23d4ab1801a2f2c7694aaf81560efc1db83391e123ab454a802b0aa63d5c558804b155e30cc39f404b927e25044099393023a0814028804b140a4e2a558c3bf07924fec10d4aaf91de06340c88f4504261ac460480d5162d2a861908992952b0c841918ec88f9702d43e54a6b810e259a52bc4cd18ad251e2298d4a927b06340c7803b14d604e2477c0171cfd1f2e0c6818f0f95205e0c6818f006e04da3e5c58b007604e21b8c0b3281906fe00b8ead1ca22f7c73f4115836e4dd41ef4017877e005c01583b7037e3a4c08a81a10f960cda0d0c18d031e068208ac115037e00441e483b7102e0dc411e88ef1ca2064c7718e291da608b425a48ef9ca206440c681bf1d2603c440b83c9076e0dc411e86110c3610fc0088609002611ec1f18946855f34ec0154115837e00440d382af03b61c249c281bf1d26005c01581150c12064c1df861b07920edc19b8f111dba3ecc712806b08f63c34726823d08a208b40438ab0855f06fc00881ab034e3a4c00b802b031a0644077827d037a04541e283c91dba3ecc0fc82af1e1906fe0df80af002e00ac3e5c18d032203bc13e876083c732246588061180906fe00b802b031a063c1df83b7066e23bc52b4017832606341e483b7102e0dc40f1893d1ca206fc40b80af002e0dc40f185890b160edc1df833d050e0ab41e4823d000e108c2128d03106e4b9c009820919ad005e3e58817037e0dc40f18589015e162c1db83bf067a0f2411e8e491d4a3c0c19380170fa7064c0c68d05186e016c56447cb902e0634057819128dd06fe40b80af031a0644a3781be896b021c1068aa0837f205c057818d03222a5440b80af037e0f2440b83bf096a4e1410d44b5902e02bc1e483b706e208f40f184b51c921f2c21280068f9702bc9a88012896b064430b8609031a205c05783c9076e) (q (ReplayFast.packedGroup 6 0x469a2dfc04100c90d6e1ad81290b7d30560c782af278606aa3e5c1890f950d061ab8340981b20a446184f69817176424d8190981308dc0e0423d87620ef411e4161804e058472d4bed8992131c2b8850103212f9e01d858b076d2f7e69a84551ab52156147800d041a215213ec27d1b4d026e136809a97a321e44ab48f5820200cc01684ab08111b4e3a986d2825f04bc30842ab856e23d2090c101019603340a5812105560bf40774bb5889e3d2c7ca4bab8892261a5c8c4db032115d62ba8d80970f3dac36a4b7d96fa43e4288928896fb143c28990ec96ab138475e436186c2032a5a5c58909912d261ea80090f910f1648883c51d8d21f601384f310fa02245da4659815e1964a1981588cd70f4c21b866a956b0e5455a4aab8b9a2aaa3eac0ad15890da61ab83830fa905160a28e8f06d2033a162c2eb035e0b12046c1890b4e02320e8c81b003e18f40e84a5d8baa01843438cdc81f703ec030837d14b92c862458e4a88bf122c34280fb273e117a58dc3310ea20e3c143416786f2174c0b34539803a0bb429c80fc96330ec41de8242962f4ff412f83b104852c46131809e88ff176423f43e5a89e381c3de43ad87ca377a1d4cee707520eb41304b0f861a063a57bc4e1288524d61aa893495e3061c2d58f2f069d2bae29893e695bf0f6422c4ac98646492a560c40b08ee4f3a55fc185091a017455ec5d3104d20261d3887510112ad62f4817c826b04cc09a4ab18b6a128c0c84aaf894e520a555c6f10f1d0eae2e583aa8dfb1bf467741498b9e036c0a447bd89321ef2552c20d042646c2397c50b099507d639781f503f2099c5e54a95a73206a2547c55f26152a26991935f00ea09e425c86d10e7d1cde10989050e6e081253ec44f045e385a53bc3d11a9e37a2536c2bf09e6037a40ec81d1cb52976a1d81668dcb12f43724a59a41626b61f9920492bb178c28d493d8bc603bc29048ef86361754190832302c625743c748b39df605fa44bc321222d205e427881302391f4e190913a8f9714bc41a47bf816a04fa3dec25d01211ee62c6942725f6240a3bfc5d9279d1d86002810101920d94970470d800a131a34dc16901e119660ac8513027a04c44884649841a067a30ec5dd0bc6244230dc1b71a8a038230bc45325b2107211ac6a9046a239205fc785064e08bc05f4611814a4b2a304c327017d07860ee81e1031d17ee96b82048af30eec18292e08a77458c191912e88f708b47be4479800a01fa219c1b326ea0f82208c357031d004600892d287cb004495d43cf80223e7a1e4c01121f50f16008869a877f00443bf43b7802217ea1a5c01121350d0600887b8867700449b74319802215e218bc01118310b760088c0c85b7004432442af802250aa11fc01128a1088e00893b4841700449d14025802200920ffc011195106fe0088b908343004430e4193802250220c8c011079d063e0088340831b004401c83eb213610ba0c1c6750cf609ac9e6416f8abe23b20aacd3d1f1e349209ec2d5050d046e01c8cec82331a9c6ca404b806e05bc7594045a7761624002842e807f113c989402b8c5e147a00bd31d01c10046008861b0c2210fc01f80170aa600ac1df83b714da0cdc053893c807f005c2a9802b031a063c1df83b7008a112401f804b0076261c77b81388097004430d8611087d00fe008861b0c2210fc022804b0892005c2a9802b077e0edc19b842f000a4e149b98ed314ba083401f404b91de064c0c683c9076e0f540ff833b1e720d2c3e58e511d5a054c4b1805f133a18ac1214045802e154c015801111de06341df861b0c220edc21f804507aa0cec79c834b0f96394419b8ead02a602dc4d38421000d0116308861b002210fc00b8553031a063c022804b002e154c15740458c22186c008843f0006220400b8553005623bc1df83b7023201141a58f2b199a20042738f3912220cda08cc0170aa606340c7804b80763eb2022ce511da61f149d587bd2662005c2a9802b11de0efc1db81911d5a04640a98063008a067c144813d25c100fe1df819101561efc970401780963ce400888ef002e0f140c9818d031e186c30883b7087e1f2c756811b001a29b40048ed31e1238a405594452712394477182dd02a60ad45a7803f1511046e0258f390c22186c008843f0f963ab4477811b1e560d2c728815302aa06fc18883e50b1200aa0aac04b1e721f2c0c683bf076e26b42c483e5067a268208dc15500963ce4308861b002210fc1e887cb2716213c08d80b70b124eec01584e7062206fc01c82db085d0556308861b002210fc1e8804b1e721f2c1f2823f037d046e0258f390f963ab40088193031a0efc1db8f09066e088c54a802b1eae06fc20f8c55257d015e27082a10dc9012e00888ef0c36184421f805706963cac2778fa700963ab4308861b002210fc02b834b1e5623bc0068a6d001206847698f091c524e24a358ee28097184430d8011087e015c01c818d031e029c025405782360824308861b002210fc1ea8431031a063c72880571c5205540c1804b014e060e08d83bf0792060c10d938508f23c220d0ca6d06423c220c1c8ef1ca23ab40a980110862046c10483d500ae38a40df800d14da3b4c784938915960ad47714155877e0f241db842108462ad410d93890479046e477811b001a29b40048ed31e1238a49c48ee3056a) (ReplayFast.packedGroup 6 0x1db436f8ebd021e09a4133825f04921c8c37486750cb61b243988f77054e15ec2c381290322302c0d084850e060b1429480cb09f605241d2837b155625544ac85f7110a058c6268c1d18b22a4c02f8687075513ee29481850b9e036c1bb8d69193235c467e8d83158636241ec868700b618f459040cb8a52032c1d281850b9e0ddc6b88cfd1aee36221d2cc25169d032e065814906f62aac2e6852912aa255c2fb887909f6058c62683d918b1058e2d28762829331e41cd8b64819714a40c285cf06f20ddc0b180cb103e169c0a483a510510b1645b85cf14ba036c1bc816310462094433895b155632ec1628d3294bb2e7c1cd8d74916f2d641cd8c6286ef1ebc2d2837689af02f41da876d0dbe3e4418a84d70df63dda323c3b50a9d12a63058613087d09fe13f84a30951153e1508f9089af16bc2c984118c0a10fa1bbc8350bee1d8a1b6c6010b5e31921a0c0db01f50b0617581af06ee0b02161c3930049074617581af03a10a9e3b6874b1eee16bc2ee81310b250a4e2d785d7032109fe2a58408849b0a846c841339eee51f43cf8410817b1db433b86df0c8e36441508e9f054e3ddc2d780bd0eda19dc25281910dbe3644184872d0b0e18a43a583571c3d032e5ea8bf316c62e4c5d3837b14b902f674f82a71eee154c6c8876d0e960d5c18882c3095e19dc25286df0612196c36487310a4e153c2a585410e46032c13f8133017a387c579867f0d7218b431586950682063c1b6838701ea0aa40f988b715de09344a6829309ad22de86990e921b64d9486546bb87aa3e122edc22f18a9032e3b686df1d3e0a9c7bb874b0cee12942a785af01960d82153ce9f0eda19dc25286df1b220c242ed85af054d176e74f876d0cee1294184947d06ae0e240c786bb0d72176c37d8c648bb7180c6c240cb8b0e04a40c8854f01950a9e2ed81910e4a1c8c349879d0d720a9c0c746939b5a1b12161c76d0cee1b7c32386930e9e1d2c37d82c28d271db436f86770c8e3a7c2528d9106ae0a84349854f061e1bec6d18f77076a16bc0c88587066d1a4e45b84e7288636441ab876d0dbe19dc3238e9f094a0c2432d8731160a0ed41c48333070e368c3498f770e5a52241c184e701ea2c0c86f4b059b220a841ab876d0dbe19dc3238309031e1ae45828be31eed2c1619b81330252032a581c5270a962bba579c5af0bb24f7a27cc6f109f21d12577caf301b603645828b0315de33ac5854af395e630942e780d7161a2c7458f8b230f5a12245784c25985230946178ceb8b9612243d78af097c71bec396860318c922de3b686770dbe364418482a7116e149c5f18f7728fa0e240c786bb0df61cb25f1c8b71d3e1db433b84a50a4e16bc583c1910b0610fa45bcd9105420a9c69e8d9105520a841538e9f0eda19dc25286df0612196c36487311c3a16bc0c887250a9e150439182c30e96375c70f867f0c5a1ae434a94891ac6063c1b68387049a22dc4a6c5a70b4a2f8a45bc29309a909366968b071bee31746fc8cb5167233ac12683530baa0bdc63d4293916e22fc4a8894d0ec631a41498e089c3f3bcc3624dd78b5e1a462c7843e85871db433b82c30d22375a70ecd91054e1db433b86df06123ddca3e8389031e1ae437d87a89a7b3a7c3b68677094a1b7c6c883090c0634f47bb879f1b0a1aec0c74d3d8c063a7c3b68677094a1b7c6c883090b0e176c3a586470e5a3bcc6d14d098bb215dc231819082570f4422a812a869b0b54289808a8653113c6848d2a81171c2c48883150116188c1a641fb85a600dc0b481fb06521064197818f181208dc136807a8653052c19481368b670a841428f7b09c21c640688d3d0b663b62402c8051cb538562c4842692e727a44b984a71621364e2298d93276519c625286709c1b343411892d51091381e1e984371d852d861188b609bcf208419388169bbf0aa4067483d87e620f26dfcf411b774b249ad4c37986e306a6dac55f26f1310e3b68676964b040401747f780fa1fdc03f4391846234d46dd8c4283030e440c04b0d964a036c5864d958b4636523a2c6f10e89366e1ec848908ad2f765cf8bd70de22f72583c18503122c1a6cac48f087136163cb879b0e5a0f0c3624d7786fa29726b1c26f03e5356e126801b1cdd322e1e8919898f71eb46f346d78b96173465946cd8dae1b32187c54f061e1cb25a2cc7b06f60ddc6454a61891e168c575447980de11e45a247938f2629845674793803e006c596474586f61e4a27ccbd109f10d163d68375259a0d12299c5a3107d12b63a2940487030e043c74271895a09c4299451d8c0a184c28e470f8a8e0d3477582828117374c38786290115353e1548bcb211a4f5c3714d459bbe3bac9c7429b8536307a69ec4bd0252034269dc03905b5348e7b58c7e9a3b162438c46e58e8a1b9267fc61f08aa355267ac467085533b608080ee80230a7400846cf85420a0a071c4ed01c60f8462b86cf1d2933761508927850a0a0c18882ad150d1ffe25980e106cb1ffc493412786ca049a66dc29d050a082c1414ccb853a1c72654c0011ee5165e2eb8596875b02a41d64c73864231ca649c2b9238531de1918d9a98e7000474c4c55857e186a627c0b707592d361e08b4d00dd079e0f381a6986f34741f04c338bba3b12618c44900ba4f742134c2b82a2139c07b4c27807231da60cd1a30c52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64e0408193255a4274228827e8327064c848844f0d4229cc5e98b9d03a22e220c9c23308aa2e220c5c76d0cea062c00d872102661b7c3928b0683171db433a86df00361c94390813303223ddc3cf843f0eda19d436f801b0e4a1c8409980e51b2202f41af898705420cda0bbc4a704d2027c0c8818f087e05dc7c641899b221db436f8309017a009400d87210c4e188401a864b0cea1c9409980e50c9a023432d81e3031606442e081888317196c3b686750dbe006c3928721026603946c880bd0c9a023432583090c4e188401a802503c6189431b84850c0a10ec63280cb0e8e02040c58e051a86360c63a8e0f01b61bc46bb418b84b6064c359891510d2062c0e3c68500be0f9482e82a9038e413a0f1cdc31ae234a457081d11bd9062600d876d0dbe192c33a87250e4204cc072864d011a18dc0c48dd115d238146fd8d430a62122400f825900be0fec3fa809083131db46c886df0612006c39086270c4200d432586250cea1c9409980e50c9a023431b865b0312064e56b8ae715862ae41ec81af0d0a47c20c4c25b02922454434890b1142122c0c4818b9a6234e468d8529003e0fea0c4c48b0d0a017c22e8415087d052624586b2826718841b640e58936302c0c98f76811b1db436f801b0e4a1c8431b86751b2202f41af83090cb61b2439880e50c4a1884313864b006a0db40a4874b1eee009409482930bae1214253852301a604cc0738387031e09240c4818b1972331c6538c9916ea2c543d6853105da32c42e8808c8317058c49a8b6e831325244a594591ada1acc6528b13153a14e464a41498c6e196c39887b5058617846f081910a463af424284a701a61eac099c1330bd6052448685f70ec632c42e98c04829305242e98a990fae32ba0a4cc0311322fd2099c13316da328454c8caf195632c42d58531092504ce0a481331986322407d8c0482932ff464080fb196d04ce0a4816306ee250c298881f17f231f4a248a9681cb006c3b686df0c961db436f801b0e4a1c8433a80bd1b220c24310836d01ca10ec4c381910b0604cc323947c81cb1db46c886df0612006c39086270c4200d431b8675017a196c3648731019607dc24284a701ca0b0c0a48189195a2ffc6518cb5197e174c12641898312172c2e78bfa8313062412f8cb11986329c64481e307b2117a0c4cc9117fa32046558341196d05260c2818b150503960fb848501ca006c31080cb0eda364436f83090e42189c01a86370cea02f432d86c90e621d2c0128129168a098436b82c503121ebc15386f116ce323c0a48c90854f0f2c65d4261995a33046518cb5197e32f41ce85d1049b14c41bb41f7803618843b686750e420db421f4189998e1bc464c40e5803618843b686750e420db42088c648197006c3b686750f6a1d2c7bb82a71d7e4c5201ac27d1b4e0e0c16f4025870a009200dc76d0cea364405e835f0dbe0c2432d86c90e62032c396830f188243cc30986030a4e0eac16184d7049a12a44c387ab04c2006c9e881f70cfe1ea41da80e480371eac0e1803500360f6c0c4802105ee11e42a784fb0b9612241bb857b15d113ee5e984fb1bd915ee0c485cb06ee2fbc6a185a700be0ea22a7cbe11c0a13ee45d894f069d11e65718bdb1bf637d46f284970f5e11e217bc02105ed0f6e0e1803509f6125c1ed8af916762cf459c8b350f6611e62e58af087b7125c0c5847916822cfc1ed8b3688f3007c17bc63d1ffd006e3d5801b09f62cb45998b2f16622cac0c5854e84c309a404f818f00720e54041401b83121eac130857b003618b46ce426183121eac2bd801b072a2ad4a0382df08f1006e00d8dc9159e371c6de8dcb1a2631143d985ab04c1006e2d3801b15aa37346e88dc11a2e312c3d7826186fa035c55f401b8f66006c5568acd151a122c1be806115a206242e580d7104d006e12d82f70036304c24c82608af729c45e28bbd17822f1c5df854f89320f6e2e5825e83ef15ec0fb8a97194e328c6528ca10b560f6a0fbc5870a9e125c3d7893515e2252c6b681f7197a172c657458795362a646758a9e8af72db45b58a6916de2dc45ba85cb0912062c1bb454f997232fc6588cc30b4e0f6e2e583da89f7298c52a8a5f14b633ac53244d78eda032c6c886df06121cb433a84d70e9e107c25444d787561db436f8d910612032c396860307121a743d4412982521eaa1d5c76d0e963ddc36f8d910612032c39686130c1619d405e83ab076a1a442a7425da886164a0e8c25d03a10b1626b8cb519222ff406d82c489af0f2c3c7895512b617dc4128163197e326460281e31962036c0b343cb9982331c6598cc516ee14a43d7848b15e10b1665d8bfd190235dc65540cb8eda1b7c33a8723058a032c1d5cd91074b02f41bcc35f01c90b1621d843d0322160c3cb8f7684ff2d5c539805b1711032e3b686df01961bec3a5425f8a520dda065c2c5019602f4133825f0eda1b7c39186e90cea196c36487310df618bc38187011eee09fc26b857b0252302c087843f090a0de46fb8dcf1c12253429883ca86f306141cd8b7117822f3c5d08bd717c22e345f282eb0a62174c1bc86850eb90b16065876d0dbe1c8c33a865b0e621bec31787011eee09fc26b857b026204a4605843f18ce314c5ad8c6b188e31a462e84850f6617440a4c53115e1032e3b686df0cea139c26b86fb017a) (ReplayFast.packedGroup 6 0xf5491f825f0639205e20f853d07a20f546b5923e902b0f4489c83d5247e140c86d85012492481415c861320da12040bd8153133e18b41714809885e109c002803b0f5614f42a183608feb0f54273863309fe141c282854e83ff06440ff850d09951fb675093011a551ed619387b481a303440d547d7a7064e4c34847d1841e2a8a3e3c3d511211ed62b188cc86af0a1c1ab82828f67084c437437b8afa0dea3d5c43d087606423cfc8d30f2f0c9c191912a8f270c8c53c478f857e1e3c6924791857e39ac3c7c8390df11e360c884470bae109a2f8c00d00123f622a7d0df20e2498c89e91e11ac217c20f3c1e7031d002e005854e8b4307540eb818e830f061c2d0883510e6044c2e4856a8ef7174c22b47718a7a4e323b1c7710dc11d761338b0e8337066c9934747834e06a4104828918ed186e0a9822d0c351c9605b8d3a8e4713b446a4703a3aa4b047f6470187aa0f4c92646fba3da157c8f046db8db615140c8461d8c3a2eb211ac78504691b5614486d48deb36040c846d7902a047a04cc02f006602640f946b390be365a350c3d327150c160808b25006609b403481f307660c1498d80c88d3708b49604363816e1dec1b18c1e8d23397c1598d028c9b13b4325c91726c2516a0eec1dd1811191e22a8d5f1a1917f615b8323150d17c60a98c548bd700ec05a82da8b6713b442245b184662f0c9d68f4e8b4f13bc07045938cde23d22c3c03b0b1e05022bdc15119d9153e1068aba84fb0a24720827c870b0e1458c83368a73150c1494535885e1f1a28ec4a7052500ae3098605005614721ecc5cb07b214ac606451b88a608c470b44fb8e261bd227cc7750ced009e22a802689af113c01342c9847a063c14b82c9050512a6a40842d087a064223cc479233e12a431086232346469ca4a8afa89ab18a48e644ad88e60642254d19f0c4e45ea23cc4a9015611e2254cd41000a029c883910d0c42188c3139111222a4404276884527062ecc249c2b71e3d11e66a08ba3173646b488586210c46189c05991c516ba46048c784f3057e2edc11791c917560bba22ec3271c19106e0e68f40882311c40c843fb9a8e01921f2c3b505c1099613286c087b7230c27a43cb864e3df21d5c32116e50ea605390a8874b029c89c439188a60e421cec2131c0d0e6e15a8176870318ac8d140d1819a034405387aa82930e040a49056870308b411891e686f715c40c8424f87e6073442d824e86f30834825437787b214ac1fb436d830e169c41443418682078a1a7c0a919b505162d8814486831814560430f81620eda167d2f1003507c616781f085ef0f4456e42ed89c62e0a13fc3d5179102f613f80bc858b173427c42c387a233fa0fac30d03e90b064d68fec854f172c56f418d88de0632025c60500950a6e24b85f084ff034c61c426987a23c120fdc0af03f509862e58d9a84bf02d45f3425d815616ca12dc5d507010966056869a849b0aa4105423f870617f211ec0a9053507de1ae84ac83c7151455841d18b621e3209ec0af0279071e2f48d9c83270f4c20d40a187a63a8a014c4ab005202820c5c403272634d20c4cb1b0fa105de15c91ea82cf129c75741638642205c10340e781ce00ba0a4c22f20ed04ce06080ee825308bc82c40fb8a622022073c1910a86027c04e826d047d03960e4820d1b7d02f685282b7216500d61c2823d066d006e05e801b1b2209ac1bc401b8eda364400d87210c4200d43a7874b0fda0ed41d240cb892e12642468dc08123178462f4035803618843b68721019600d4046cf770bc2319201ac0cb0eda1b7c6c88309017a0d7c33a801b0e4a1c8409980e5004a05dc3138621006a192c312864d011a18dc32d86c90e620a4c2eb87470252121428d8523095e3af426080d3012203ec0f181630b4e0524073816709aa230445e8ce51ada062c5748d431ab62d020b3c5350a622cca0a4c0810291058e6e58dfb1aea2b940e88d308293061c36485a702c6096c0a48915117e13542988d1b038e2b5a0b1cc751ba22ba46a18e0f06fa017429887ad157903ee069865b0b560d3c4a189491296207c43288771ada03ec0c5816309aa17b42988ad51a2e512462541639bca31846b9816715c503ee069865b01ce0e1c0c782490d663e4413980fb1a5e0b046b940fb89aa14d42988b308123034c36480fb01ce0e1ca17818f00b209240488bd317de2fc45e28a7b17b62bf42e88531003e16941d440918d66242c48a890d12a237f42fb809102c606240f1409194ea1e4c048418997e62e9c1bd85d10d021e4207dc6c90102062407d81e314fe2fbc0e38b9281f71d8c0b185eb17b62f345c580fb16b106264a1894b103e35b40c4818b84b61aca0c4cbd3174a2d7c53d816780ba059a065c76d0dbe364418480bd06be19d400d87250e4204cc072802502ee189c31080350c6e196c36487310312062c2428605087631943a381290196064c5ee8163129635b412e81bf04921acc5f88ba50de22f820c9c76d0cea1b7c00d87250e4204cc0728d91061202f41af802502ee18840c5843b0c0a31940c4865b0d920932065c76d0cea1b7c00d87250e4204cc0728d91061202f41af81770c42032c0408c650c4e00d4312864d011a10c4104865b0d9207dc0c9824d8736043c12e41f7a40247e40e9905e832702040c9908925124a6411984531711)) (q (ReplayFast.packedGroup 6 0x451c8a491430ada45121dfc7ab0952176c215431980760efc18c44d387aa499407680550c56497c26987850dd2384c31991e107d208bc3f789f100720902269c3d501da0154315925f005e134c93187ab0a32508486f907104620c6489e832702a617d47be85531ec90c6601d8319085517d619392bf278a347a1dfc43d08760a4c1df45db88c60dea19cc33901da18bc076862524d9134e07683d50a2a1424931433989a60ce407685110b4b18948704533a42a1e1490743398672134e07683d501090ce606980ed00aa18ac3748e13005e14243d594211f024cac312926924de41cc19c913e86e70cfc4ee405589ce03b41e987010a224374287925709a60dcc92a83d30c4a493c3898055057e15ba1b9c0ed0e02143c28485110a6618ac00d837318c914ce38084d307a603b428792570a2243742738533016e1b3c15082ad00aa1c449b145958c4a493a2b9c83f087115a62b98d8089a703e41e980ed0ad24954312924f09a615be31991de89a7134c1e980ed0e02143c92b851121ba139c35781c3039a00cc7fd456d8f0a18dc389872714a115a638084e10e0203e400d825d0a670f4c07687010a2243742879257240e0ae492c86330c560b8c70992530f0a2802269c3e701d9127611789b686db143c04840ed81da0d961e883d5247d05f62eb85df084d03b61e8831d01da10ec174817d20d90c7e502896b008e2632174c03919e905f618e83d101da51fc89c843b02fa436c1748311064e0c8492592050b1238543a888e108ca50a2174c31d07a2144c92480ed0c0a18341748809089212742508465248a08c468688490fce019459280871ff10ba61e8831d01da154c2c4924b08760f44174884d00ea1d0439f87850ea6491435b867485d30f446868e5f248a098e31691dc82fb016418e83d101da51fc89c843b0c0a183401780d302a64cac291817d1342095c4048e150aa6130419f8d1f0c62203440891dd258e2134348425787a211242328f7d046249120bec3d106220c9c190924b240a162418f875081db0c7401783d106f603b421e87ab077e142c2ef85e10bc6143409280050072436c89c906d02a626cc0af83d109ce492489c815302fa4814270924704ae0ab4376828313620a5c677425782a60f44273861b0ffe4774313924082fb0c8444e415f9d8e2d2c19f879f134103b618e802f06f610b421380050bbe35fc0c8405581be0d9437b402f805e0f5402a84ff0a0e18ac92f90df0a0a498c27386330bb6478206ac713010b189492d402f87aa015427f83d3249a18ac92f85430a7e180c30580ed1012309c838802f010a25b4038823113bd021602a84ff07aa0f4c92685070c5603b486f8c2720e2054c89e803b0a7e150c301860b101200bc12b815f0892497c79b8f3b0a0a498c29e85410a4e0f4406a873118ca49840be856f010a233c51e88750e260fd212bc3d507a649342168c2720e2497c1188972810b166c2b6402f810a021c017949082fb0f541e9924d184e41c424a84970462522c5f4806481ab0f5492f8f371e76498c2a1853d0a4e0f4c27392651c261e1451f8a49130a166c06a8569176221b448f88291a22125434440ed87aa015427f850707a64934315925f21be3cdc79d850524c614f429f85270cb603b4237841f20e2054c0af913d0b1e49947098785145a28fc512848f02af14cc6ca40ed8aa60f5402a84ff0a0e0f4c926862b24be437c79b8f3b0a0a498c2a1853d0a8214fc29386030c16139c31991e101da261c9328e130f0a28e451f8a25130a1e3c24482330b4903b61ea863323c205441e9924d227a16540a9801b20e2498401c83992842020c312826324b64d0c38986af149618f451040558a8614f42a0853f0a4e180c305865b07a60f541e884e7063a48fc281850121b6492440f913909a620242a9858905d2016401c842b01da19fc310924102fa1ae40ab80551442286450b871308c2491c45188a10dbe22e4485866d0ce6134450f89cb0bea095a02ac3d12272055c2188f2d07a600043b28713130628f451a80d508c2122437b88a51142249443a836d0fca0fdc00e80548ecb0f4489c8f2d1e520f4c92386df0cda1de4a4487650c72125451e8a35132e116c450836c8ecb26545198a3b028e12249f346b987a226c44d187130c72491c4d7866d0dbd05f61e8913921b60f5491f815102fa18b424191dd240a1e7c15f8aca81db0f4492583d5247e1404924850321b63cb479485430a7a14fc293860309ce49147098785147228fc5128985091216944d980ed02fa280424182b9240916961e983d10ba6035422c8bb11142247c41493a10b4a1cea174c3d1063a0f5491f86030c16134c40485892496207c89c85012492140c86d876520da054c35c92451c260ba235cc603063a182c2698809103e0f441ea923f0a061d9489c90db20da054c29f89a30a8226c428092490a8614f431092410e2618e431f9247135e266437186b9257a18b40178de289a70f4440f913907aa48fc28092490a06436c18e853d0a8214fc293865b07a6205c40a84d30c4211d4920876520da054c4d489a51362268c2d18d950e26206444d44d387a20c741ea923f0a7a394c9258501249214fc29383d3248a384c3c28a2d147e28946ca85a309a6226a40ac603063a207c40b83d107aa48fc29e8ec7085a00e440a481f87a2) (q (ReplayFast.packedGroup 6 0x18ac8ef92530f0a1e42076c0110c66004431582650656004431283d507a6035404092a5254200bc94f80ed25464a74a0e86bf1f690cae31780108633084c6df426581020f541e980d523ea00441328519010200aa132c0110c560c6431283d507a6035404092a1254a00bc94f80ed25464a74a0e86a90e26099218cc3d507a6035404080110c5608bc9504081802218ac04043098612292c510863d13810c2618489bb0c7226fa184c63f0c76287a16ec20f0bf502062b48080847f054c4d3896300be2672040c01109fe14240c8850f0a220354076802f07a60e4c25e8081285202443d4874326b20ecc37e925524ae437490382b90655020601780ed002214242878393098212f42c6855309fe064428880d509ce0c643a593150e960f4c92992552276495c86e82dd010208fc31983d321ba495c8ef82bf0796156c171423f87a60c2417e83e681030f4c86e925724aa1d2c3958081047e0f9e31991df057e0cae4fe89ff0d9627e216ec3d3066218cc9038097a92a477a040c3d321ba1d2c18883e70e160cac15682e5031e3e2483782dd046e025c04043e787a6437492b920705c20ae41e5c9ff13f21b444f94319805e03b40088781077a0eec31280ed0022143c27f872b005e035436083d3249e494c92a92571f6a494206ac01101da00bc315831901aa14242878589072736940488d6686b317846d240d580220f5406a834b8c5e498a06ac3d5002218ac92f802f24ba03b437480d506965084312925b283a1aa44688a4a86970f5483880d50dd20f54008862b24be00bc92e80ed0c6618948f0925b283a08cc354826593da099452540d587aa03b493080d500210c6600885770c560c643a4874f0c5e024218cc0110aee16ec0fcc3e9084d0046008856906c9004600880ed005e36941b283d307a2162491e40538fd6033a008c365002202d425f8319063900461e883d3247a1c1c2f0878301da00bc1e884e70b120b6c5a58d3b007614f4a0385232486084c029899b043e137c4a9801106961d3a029c3d12486084c2c483d1248e4924836913900a627440fc92410e4e1c4c52341f987a241b43109245162e08c44f440538b120f44000811702260814424884f120224743f28f5300a630c4920805b0c421a3c922419d822e044c4e48edf131103b61ac831d01da0d640ce850f0bc200bc1e983e907ce18cc312862b0f52071c1d983b507264bbc3609251249e494c1e983d10d52287c4d789eb149628cc29b85d30c7e122403089bf08b207e4452800f10ea0fda0cec35901da178401783d307aa0f4494f9283033a4a84a1487070c6618943d48091254a47d494e83b50d521b044fd82b7057e489447090f686db18ac1b643599a3a03b438385e1005e0f541e8925d247e18ac312863307d2497c3d481c724b60ed41c986a90d823e340a489ea86970e247c843198b121c1c3c183d109ce2d2c7638005016210bc1f491392492481486d8321103903b618c80ed063a143c312871906961d2c25e8c490dc90d2e0768319005e0f4c928831d0a22143c38c84c1097a13fc312924f09ce1d4c1a592530d520f9c319821307a6437492b91df057e493c00086670c1e23e48cd92c7123a35140da86f705c618fc4fb434b8c560c7218ccd1d01db03b43158364833b0f4c1ea83d10c564a0a076c3d107aa48fc38080ed07d2261c0ce42158fee028c75783b51cad0676309860b005e111ca1087f481db00bc1e983d501da180430285df0f1a49320abc2bf0c3503b601780ed07a60f5492e924d24be18943a8874b24b634242bb87530d5206440ab942120e2084c9ce8d3482af1aa421884a50cca293c51988fd0d0e4e4c03b40ed87aa03b4218925f1b620f54017925d0c4a496c3548157233a084c6df81c32119055e000821503920672076c70101da109c3a484630ede0642076d42117ee0c441ea85531a1210ac002925f227a41c4686884f1026347c86f851924c636c402ac3d5292a3374904402f87aa00bc07680550c56055c18c83cb0c661db400d8f770e96175c2c4834b0f5647841748e9f0cea05241ac86bd1936086a18cc15701da0154315802f0bc21eac18c850f1c2a1624729809108c60f3c3a7431981da18bc01780ed00aa17843d583d50c56497ca10907104620c6489e94290a3e1ea4048839311c227741909208879700bc076805506320f5427383cb0f5610ec14985150a12145c61386330a9d0f2e1e5805502fa055c07684d31c2a162423183cf0e91134e01780ed00aa055c269817d28420c6431583d524be44f483884e50a3e08c42bb87730b720294213874d0312112418883851efa27a4089898a89a7143c272857727e50f2e02a80ed005e055c31783d51ca618ac92f942120e208c49309263010a18ac31b87130e4e27b419cc6330481055e017805501da0c6426985090f560ce4213837b090a12f42889421265618ac2878e130cb60f4c31983e7029209044f889e1133a277c4f287ad0baa06142988156877f054c83b4339805e03b402a831909a614241df80050a221eaca10932b0c56143c70983390c6e196c224846307c610940c8859925ee1c9c2b6860d079649ec87290770bb649e2306d28124fe43ac83e85db8e26054c4d843cb8bb61e1483d90e90462054c1e545db87a628b44d98a251492294424781850aba1ec429b85728adb) (ReplayFast.packedGroup 6 0x49948f6850f250210243348a3311f21a1c9638d2488131aa4312926e8613026c1e983d1136a274c4e789cb043a1744245429b894a126c124862b04461e0c0c0802f05360c2410e84090d021a0c39a8a070fb6278a184c29b0492126c2518633090a0f5431582230302026c273812d24be479c287927b0f0e0afc24a87350e66117c18489d0892b0f4c1e889c3146e288c245c457273e1f0a22fc3d5049218ac096849b094618cc8f3925f0a1e49ec15f82230f0e060404d802f09ce0f4439a8733061226f45068a31143a1f6c31e8aff08be27a2184c0d3094e126c30284230b16450c7c487f720ed0a6e25384a5093618141ea82490c56088c0c0802f149a274c51989750e6a1ccc5078a450fb6108c4f5868700be04b492f907701a6162c3fb424984461eb43c18319030203b41ea83d11e52492c91f8249248a1e143c492490a16140414d8309090a126c251821d052210243aa87590796491c25e872124821aa450f8aeb147508764e9821d139d0f2e39983cb1489102623a8a4c86130f441ea923f05261bd214dc4a50ce20a4c0c889d10b761ccc4eb424987a20c640c0843104920a6c35384a50cd20a4c47e811b272641b466b82628537188412483d107aa48fc076924b04461e0c0c0809b248209c4184840908ca18a435292491dd6310431682270e160a6c8ee440981360f44920824904e20c241ea923f01da492c0c08293023641b4314862d24923bac62091dd0e1608b414dcdb9240909c62518408849300bc04d818107a2184c29f854107aa48fc28190db0a0249241e886210c5a49048ee8309057e38ec13886c715fe09244da89d513960a6c4b242238446122c1fc83d101da492c2f092e30302243c1e883d5247e1e841c492491ba6481419186b1056e098a1fcc0ed07f1122e2f080ed030200bc1ea862b0c6633c43ad8e1307620ed4287925f23c2088411789c687f31c1c7094223830200bc4ec8223149e129436386210ce1088e076818113b20a44529831907aa0f441fc924b247e1d54923871901da06044ec829114a60c641e883f924961d643aa83d5247e026c4e2841f044612f451c8a25147e122c31e853107ea2da426843f981362714273862b07f2107c11186331472289431e86250c5e5234934926d23c61444342878f21c10fe60c089d9005e309c3158b170c6605244f84319805e03b493b83d507a2490c315927124ba143c93a87851c2606044ec8671149e026c4e28319001e0fe451283e30bde28e458b83be87f30f4431e881b092a245443483f8863306041ea802f07a2490c31580ed24ba143c709927724e249d43c289d9013627148008aaf12f2021c00f90750bde28920c0c3d5097e18ac076802f09a6309c109927724e2497418c90750a1e14441188e1324ea1e144f881811366054c7ae914089a700bc1ea84d304264972269c4bf0c66154c31580ed005e18bc2c5821324ea49dc8f29271017e4502260c7850f1d12fe1e8802f0426490a0cec3d1043e2a944e8899b13ae27640ce873322ad11d65298681146d0f2e399868114610efe34083be876719744e9426581662b1210ec0ed0d021a144ec8e91138d038601c9354813703b41ea80e1013618ac09682dd0766437c28c8e1324c61e1410e907104620ce44f8421d81c2026c13283d50766437c0768507007211bc10e43b381c2026c18c82dd0c5604b4076850f0a22384c87483b30f0a293c35485a4843b50843f7816904390c6601783d524ba144487142dd81da0f54932851121d504b61ea925f0a22439204dc3d101c2436c076802f24860994096831904260f441ea923f0162070c921924b22720c9c16e919903b23fe40ea944520da026c043896b1246259216ec00105b90c661e880e121b60f5491f80b117ce0992096c3d101c2436c017924304ca070c8ee8319079604b40d943cb87a20f5491f8503044e08b483680390422046c23a851d00fd0c7618e81b286330f448ee83d5247e038486d8513249202c4076924b04ca384c9228785045e27c4a22824081c303841e883cb06320f9e31891dc86330f441e5802f2486070c1f3831924890f9e31480e0879718bc070c0e1005e49d41e892490c5649ec1e892490386084c6df826f8c6647aa070c1c301da00bc1e880e1249649dc13782f58c6647b2137c3d1249618ac93e8e6b045e04b6096883681c3034c132802f01c20ecc13785230c0218141e5426f81c209bc017861305ea1b0a1d9c26f005e18ac0efc6250d8103860e183d509ce03840ef83b324be1e143c88db08797177c3c643bf8d0a27c21d9c0e103be03b470982650a1213fc06983e90c6604941d9803904824cac0a489f1133a1e141df9142876710bc215851d0fee0904995814913c6259c4f8899d0f0a017483b421d984e14741cc41df81da038470980d3038600bc1e884e70a42490c92287850f22293c8ee86a92482076c0ef8c8b07a2490c000820f0bf627641888323043a368490240e181a603b41e884e70c561484070878325c617843d283891ba64814191881c81c30f44132862b01a614840e184e7076611d483682630c5639ac15f883b0ffa03840a9825f22710ece31583d1024a1a9489c862d044e4774735831d906e4b9c95f426587a61c0418e850f24ae144486e81c304c90cae1e983d1177109961e980ed24b2139c18e83d30c66)))) (q (q (ReplayFast.packedGroup 6 0x216096810d00520494007805507a20fac89c808502462c42042c3d307a20a6c06580850b96115c45288ab10ea33941848a1f0f7a016476282a685370f4c4b6896f09120a6c130430f90ea2292153c3d307a2032c04285cb00ba115c4d1829b914a21d41bb412380aa0f44096810d07d600a4022924b024a44e47968f29001e0f4c2428605094a129c21d9243010a048c2f684571156339414d852b143e25b43de805900ba3b144d1429b948225c414d87bc82470f4c1e8812314360fdc44188a108b60a6e02c8ec50521048e1e983d10b960cac22b8759028e229443a8309144609544c7408587aa0f445178a17146625bc29583f71106222c4618ce50f7a016476289a702b6054c27b4055801e04340968029008a04941e8867f00aa0fac89c924b010a121430284a508761d6c921829b145e285c295812285370f4c1ea83d1061e0d7c29583770b96220c45088c3054d021633f810d025a00a4022812507a23ca4796913924960a6c921941906320dec488808504a20cfc3558a07141a282c50183770aba155c2958d7c863319fc1e983d507a2180c293875b02460c3c24483f711062284461835f0b960a9e15384f7063201640a987851d8a26ca1afca430d02290218cc3d507a2172c27a430f944a1a0450f430989120dda091c3d507a228e45178a1714661e243c286ab02450a6e0968029043a136ca21412382460fda10ec10d025a00a402283d12496049489c8f2d1e521eac1bd85c11222094419f8a03140e2834505852b09120fdc2ab8d7c80ab19fc086812d00520f44251821d00aa490c21e8293098614d42a2803904e2189c1204293821a00a409284a30afa0dec0f1854d01560d8202ac0290cfe128c10e83d10cb60a4c1bd840700aa1aa49204293825a00a425184c30b6a111a10ec63308020dec04ecc270481015633f9419094604340968029008a04941e88055010a15f41bd8c3303c61d6c20089af149e44e4925906d02a61e1486d92e524910216022812512221e7c19f8a0e80ab128c02a84c3184e35ea02ac5af088d00a614d84a300aa0f541e8923f0c56497c086863323c200a48388c270c5e18942d79263291a111c042809d29224ca475781cd093902761ea83d1247e0a6c251802920e2309c2d7844708020a4c3d540858aa600e41e883d5247e0fb4315925f073201fc2ee8227032210042a59491039a4b04419883710a24e84322871324c2006c36f92650ea61cea014c3d507a248fc315925f0c6647842188233005249741098c210d520212014c3d507a248fc31991e10c56497c11980590536128c04e8ffd0c4a1004a4687ab0c5e498c014821d04820f54086812d07a248fc31991e10c56497c11989e313ce01744ce85dd0bd227c43788785150e361c932402987aa1fa40148b11034e26dc0e4919c813b0f541e8923f0c664784315925f0466016414d84a3001e027214dc3d507a248fc086812d07d5015614d805485bb128c1f5429b80720f441ea923f021a04b41f581e3052610ba02ac3d520e216d41e8923f0c56497c086812d0c6647841f5862f03c6151493184e5052610bc002803b00aa44f2149c3d507a248fc31792630c56497c2a984230b0616149aa800724ca44f486f8af50f0a0c94402429192e228bc02e89aa84a30944190832724450946896832322ad06061af8220821b0f4408683d5247e02ac08683d107aa48fc20f812d09950436086846b083e126c0968223083e043409684db030109263158148844706442da84c2821b18cc086873108de11ac1ea862b24be41c48f082330c5e498c3c282410f4627c204ec09d010e0876120896682470f6c441410d88de18ac210841f089204b410e812312220c3c0c3822324fa41f490a90eb05ea16c415a9149021a4cfc05a8f9c84470c3c488846f08d618ac73184c302f618cc2a385490c5e0b8c12089e7133a27b44be89db01ae1bbc874418788de057631981488247087423783d50c56497c932907102ba08c430581870f0611bc1ea90710c56497c20f84490d1e241c484806d2726019c091913d1e9e437c76c83d5040e0c8408b920913d204f47774123889211bc1ea90710c56497c0c387830d1e241c036806702a2108420f810f02462dcc0a04187883e061c0918750830f107c76c875082bb04b420f8421043a149c23783d520e24994315925f08d61124319862f0c4a4784931948d0466088c3a88311030e09240ae815108f50576119815d136626ac378810c84930f5492f907123c208cc120898a830f0f5492f907123c208cc12089e882bb0f5479d92650b92044c0c3913d0d5a50540ae920904024672111c3d5038e1ea4777838f133a27a44c589e704a2276a10ec46b07aa18ac20f849b025a06442dd85b5030249943178c6c830302ac262412d84920fa414d83d5049218ac111818101da0874096927d24be142428784ff032249ec14985b51d8e390c299421d85360f54124862b04461e0c0c080ed05ba1a9c10e830924ca1e14931850505220a4c1e584748613088c16e86810d06278c0c082490c561a9c10e829b01da00bc28484ff03220a4c3ed85bd0b6a281c7638b170f3e00e43df42dd849218ac111818105ba1a1c4e7867114650b760c083190862308214dc3d5049218ac1118319030203b421884850936128c252863306120a4414d82dd24fa) (q (ReplayFast.packedGroup 6 0xecc4e6407f846208bc82d407d807208c4094405b80b60f4403e807f013e03d411791dd01b20f441ea923f0022492c01c867f003a189c0a7863105d210b4362913924921a4c1da83bd064e1e1419e8a1481b3027c07a83d100b608bc8ee807d007201fc33f801d005e189ca09842a813f027c03e407f80fa016c33f807f0d061a1c519818700b601fc03e83d507a248fc008822f249647743c28631249101fe03e80d900fe03d602d83d1046241b206cc07d00b619fc00e83d507a200e406c9421085610b491f84730aa6162c00887a32272492c51683270e8224fc4a0881327260474028882081b301f402d801d07a2508411783e680fb0f4c02d807d045e477a02dc3d307a2016c02f923c819702c49bd405b87a2016c922809f803a508403fc15d00b700741e8862b042241b41168262802300740088055a62e00a600293ba803b007402d83d307a248f41ea924d0052126c02a90dd0c5611fc5ca4055803a015403ec3d307a218cc91e405587a6007403e920700aa016c83791df056a0f4c1ea924d0f2649645438e630fa501f6014849b00aa00741e983d5249a0f4491e805b122218ac23f405f8c56494a02ac01d00a9016e00e805500b6510c01483d3003a0f4491e847700b6126c2da8b9080b700743804029803a1c0400e802900ab00bc220402987a600741e8923d07d602ac2518d79087d0076096810d00520154488831500b60074211807f094e136c1bd405b87a2027c03e809f00aa04b40868029024a50cc488857d062a078c05b83d507a2017c51789a7142e173c0c2837d00b614ac4b784a71bba0dec4e793450a8e092c4c08a3501ae1ec417d84f7119211f41a1835127c6264202fc09f00aa04b40868029024a50cc488857d062a078c02f8061094e26ac4d1837b0a8e26c406592bd135d032e244852b07a60f44342863904c20c3c1fa409f80aa04b40868029024a50cc488857d062a078c05b801d008a0f541e889e313ce26744ef85cf0a561224042805d12ce129c1bd93450a8e25f44f680d705f613dc46488c71016221c07e83f5001e18e420789ea810b0f44836907d0c5618bc83b87a320f601663c289f080ab0074086812d00520114092805900aa1e7c19f808480bf018402f8962810b0f444d089dd140e018403ed06d0c66092202ac059003a04340968029008a049402a833f0f3e02c4069940700fa27d41c6943080fb0f541e88a1513ba281c50586870de2172c3a28bd109f9015602c812d021a00a4092801d008a05ec0bc93b700aa18141da879f13ba281c02f809f12d5016600e810d007201fc01c801d021a129c0418059003a04340968029008a049402a80d302ea05cc0658527067e0f4c1ea83d10f3e27745038a0b0b9613dc463888508c219fc34387a7142901561e983d1156a0cfc3cf89dd142a281c505837f0d0e172c230888912b64e9c3a286e90dd627d4508838d06060b8200ec05502ce03d401c805507a202147fc810d025a00a4022924b024a44e4091814701b2244418a85530f9a01f41938a03003a25fa03ec22706224afc4278813023e054403e40d987a2481489c924b064a088c156833f141625fc06c90db016203ca0a3c12301ea00e402c810d025a00a402283d1010a492c09291391e5a3ca402a822707a607dc9028147064a281c50585cb091a1164450807d02a24afc4278813023e154c2ab84c310521f342958a0283ef02dc18a9345018a0a0c18093552771051e0228125067d048e086812d005201141e880852496049489c8147067e00a4042812d021a04941e89139008a492c0a38123016e24449a2857d06f61eac252924303ee1f6c4ba89770cbe25920a3c32712d5048e08680f5007204b403e8029008a049409180d30c3a0cfa091c10d010a04b44b8895f0a5e25bc2e58029008a04941ea83d121b613dc05880f311920da440582f312d103d6086812d00520f4404281252272015483681470246128c3e6840b0986153461980f512c6054c86d80b101e103d6096810d00aa051c04283d120da00a409281230f9a130c6198291227201149258315240a0c94251840b0a9a087411183d1055a036407a90da824701540a383d1010a3fe4086812d00520114925812522723cb479483d50246180c2be891104a20cfc5038a0d1416280c4b5848d0aae007c00e83d9137225fc0698d18824701540a3808507a241b47fc812d021a00a40928ec50522048c043852b12d908764bd805d1301051e253875e824704b4086808507a241b414880551ff200a4022924b024a44e47968f29044e0f4c1ea808712da25bc4b184890b96054c27b83d9118e155c0a3888512e6258413094890cfe2c62042c10d025a0b74014812d021a18ac042857d08460154092809d0c4a0fac9e484c70162085204ec6330c560902042c6330139015602a84a3025a00a4042860b0a8a0a4c2614085821a04b4014837b085e0014265405580aa003c096810d005204941e983d107d6048c10e80cb0a4e02145178a1b09120fdc44188a108b61dec02c8ec513550216096810d07d601541e892450d2a0212111c227082d032e1bd8222810b003c096810d07d601541e88123043a00a4022924b024a44e40658084843b1804301821d088d032e1e89245044e0f5408d823b0aa60dec8ee8527257e182442492c70c5206dc92482bf0589) (ReplayFast.packedGroup 6 0x16c1018849258e0f4c00883d1247a007c0db82ad0e1618bc9038db924ad00be1e9801107a248f400f805b0102398c319913b23be06dc156870b240e365c0234023908e214c1e9801107a248f4011924f005e31fc023c62f24ad00be1e98011003e495457b809b2119008e1e9801107a2189491e401f8e0200460088365003a5084319801107aa007c932802308d618ac120862f07aa499492f805b24c61e8c02c402387aa18ac008925f003a18cc8f0862f0856109c931803b0aa602fc89e401f87aa18ac008805b003a035400f80230c6609044f089e513c6279c24385cb0a523cdc79d8070804711ac224801f003a2fdc06a83d50c56004402d925f20e244f4011802f02a205fc7be8387071a0c84727402f87aa44f48388f3b1e6e497c02d801d005e056c0238311040e21243f3890100ca1a3424c805513ca279c294807113c101561208ba90709011e1ea9071227a00bc0ad80d31e76016c00e83d1008e28245058a05040e14a442484f70fce21e41d38064808f034c1ea913d00b60c84088920914de2ea40788285048203044c5402f87aa41c402d899d1efa09041888321128a4822011c3d5227a41c479d8f3700b600741e9817b21be054c7a789a5135626a43f3806d0b4614a4424890704061a3434784910cc217342b9401f8c5618cc1208011003a007c215846308d6016c36d89df085a34242a389ed07aa189492d805b0c7218fc4f580ff136d007e06a83d50c56004402d801f0b5a160c212863307d609042a2819107fe12ac8388a6b2921007e002801d17ee0354398862b0022109c231846b003e16642db85b90672016c00e83d307aa27844f789e713d2262c2e1856706aa21b44a187690cb6198c0428e0b138d007e02d83d50322152431988b301e20904838913d133a054c86f4011803a0044a10801f01aa015200fc0110c56008c19c801f284a00747c0805d1b421c2c1ae86fe804700747c0802300ba016c011801107aa18ac00e8f81003e27bc017846308d60fa44f389e10b521ebc4889433084a0dec4ce862f0db6149c2a38549030a173c3d189df13da25f402389f080bb016c3cf8372805f016c01189ef003e00740088f810c56278c017805d0a1e142428884bd26561e8c04e89e913e227ac03a8733257a41f411f914880bb00bc00e805b004627bc0088f810c5601742be842680bb18cc00e805b13c2278c24385a90f5e0f4c04e89eb00ba271c33183531e8649dc8a090750872479444f8327150e0c744ee82ad05d6094c19f808b08fa0aec93a409d803a016c4f0865d24ee450493883bf064e04344ee405d84d6077a017c0110c560074017862503060faa011c09d0021007e00e801f00223e04a1085531ca618ac02d802308561c34017851101f60174042940516320d9c4f089c70cc227aa042c05b003a027c58b80f480bb0044315801d1f02394c00f857d2842008c215870d0a224cac06b805b257a18cc120808513c601744b340fb80b649dc8a090e30bea41d206bc05b06722672011c01d003e00447c08e5308c60dec27f83150f3e008a03ad0e521d61e14874407187aa168c9f44023803a394c00f80110c56118c1bd8f81284213fc18a805b067e0ce44ee401f803a394c0088f8100b60f44763879f067e28244ee8a052842109c216846b0bca00140388ec5142a13144b5815f0f5a175404d83e31372280c00f80fa802300747c080fd004600441e880d72496490c89c805b257e213403a884f10260c9c00e83d1084e10ac2a98005023a1f640a192470426033c15082891b324812096cbed0afa132206bc12d089203f4008805b003a0f449259139257e21243f3890101ae436c7a7906d042211cc9228c1b249202ac5f640d7825a03f405880d70caa0dea06bc3d10022492c89c832701fa008c763833f01ad04b622480fd00220f442328467249644e4922906d064e117412b924902a64b9486d410d87121e9a07ec011003a0f4492580fd06220c8c1939205227202dc6e9803b0b16050409f84cb08524e442dc853d01b103f61e8802324860044925805b040e213403a80fd0aa61f64270924681fb016c1e882071092240401192430022492c00e80d701fa04343aa924709ba13640949245025a11242148005007600e4265942f067e0fe4627819c825b016c00e868d0d1e19743998a268253109c2328410821b008c1e8924300b600744f78427058e1f6c04f40fd86ba091206bca0d00b627741e8924b003a109c2f28071142a0c7c39982551425011e37580d7091e1d5a011c3d10022492c00e8f8122720c9c07e8a05005e282c02d89dd021a4afc4268075109e204c42487e11e5a3ca432d83d3000202ac26d84cb06f6154c24282e90c12047439f906d186617342d585f50872436c43886110f9620d47fc80470a56008a07ec3d101fa491c008801d1f020434266924b00b644e495f884710a6213c4098849258e0c9c017833f016e24442a98609023e054426d837b05d241b42fa90db175205648ee92491a06249c37686d4821b0f44925805b22724afc4268327005e0c5419f9205021a130c091c553186904361e8924b064e016c95f884d26460c5490282791412491c3688a130156051426240fd805e2bda04fc01d013e03f432f8663145103f600e8a2b0cc2293207ac9e113de19744f540d988ce12b204fc01d13ae))) (q (ReplayFast.packedGroup 6 0x18b488d41df87e62ed2042c45f22764414163913f093607dc04286312235021689f80ab22560bfc79e81f72236451c0ef862d081e450c854844f261a154c265850d18ca4514147808483ff02c40ff44ab8c66446a251c62d0c310b1e882845f2276126c25186310c5244fc88d82c72285128e24d910508be44ec89f81f705fe3cf488d9147081e42a438e849d85120d4224dd139093318cc88d8495a20a124622f81f7227d123613e91128917452489e8e1b2285120e05b80570e32327c241835d280912161198c1a8907015c38c8af70eee165a23fc4e1003511f6179884e882313b42084477889e0bfc23ad30d1e7a36ca239c2b700210df6117837c88cf08ec8814465889e104a230c7d70339117e3108627220a446c8a1845b841a027222cc453063d115e8b8916f22b6386c8a7444385720512220c323033510fe15c82e8887b0ae407f44399aae245a219c4f11e3510b648c915a8853003406a4425a6be022a0cdc19d01aa4e4c0cd820488471144161841f9e424c32209cccd1e420282208c3e71a55103e26b862d2285102e191807488130f9c26b422984521072203c2ad0289101642d82fa880745348b691671c7a42ba1fcc22f07ef113c6ea420fa21a45948b3820f01390fd6418819c87cf4bb417d425584aa23521f1cfb903390f6e1798aa887b3113c0fe43d5a72606721e9c31126090f463cf807487970bcc41d43c9a2c64574136914a877f08bc03a40018002348a1dcc0010fa10ece0008606846b000411a419b8002066a1d3c00109f50e66000935680170004005438f80021eda1c6c001125d062e000818a870b0004473438380023c4a1bfc0011f0d0df60008bae86f700042214377800223721b9c001187d0da6000871a86cf000449443658002229a1b0c00119390d7e00085f286ab00046714353800250da1a8c00116a10d0e000947086730004787432b800224b218fc0011e310c7600086f2837700040dd431980021f02187c0010f890c2600087c8860b000499e430380024b7a17fc0010c3d0bee00088e485e700049c540038002000a174c00126490b86000934085bb154c3b542c7839208bc2278717086620ec273930f1a2a2442162cdbb0e2d0aee2778f1a854f02a497c8ced1f1605fc29f895c82ff05fc6768f8b0bc60c1214dc2b7030d0876000932f04390a4e9b3935a8523440c15b9321082e08bc315911084db113c000822f25d24c3439c83b884d7154c5ca426180024cb212bcce1106d09562a9822284970a2438242459232459211fc4af00360b3c2668311096d07460e8801a84770adc0a7422389ce244210ed1310d2e45a2108c4e71f1507de00081c90c0d07ce48c910e83bf24648a041db856e059a0e8c4cd0dcd06ce0d78202833b00042014187839a059a0c1c4ed07e623cc664417f964a337c13682ff03e5059e000841282bf184408093551f160e3401682df00d20f0c3ef415d8bba18420adc4cd028d00960ec8cd5004a07020acd2ed1991053e0008f24828f00045c3414580023e5a0a0c0b70a0607fc16481010809044614e80ec821b000467340ff80023dba07ec001051e1e2a07dc1db28b903d60008c5081db1c2c1058da081af1c2c6d0838305ca0bfc180803281ab0004668409f8a2218cc7c58611071a4f4c16f409d80023c0204dc00109da24ba047cbb514ee44443149114811700049994023889e08bc011408580022d448824081846201d600092e880e30834006945280bb023c02e92a908a24a4202ec45508a64a1202dc2b7056a43e202cc001270d015615a90e8808f1bec8ef402f916603c2011c3f328ce4b0200fc0010ef900760008a8926650046600800187a20f4c00e805b0022007c91e8001041218ac319862f0c4a008c92991df24ae493c0239207016e015418a89110e1e016492c855b00ba1a34345802f1d3e19e433d925503a21dd43898dd313da0bf41e4405d87a600441e8923d0c66477c0239207003e02dc315925300aa156c1448315099a1894927862f24ae016c47f890910a64e0c63f8f6324aa0a7c8cd4059803e0f4c00883d1247a18cc8ef8047240e015448885530c5e495c31592530046016c3c28dab0d160c444848dd327064c0a02ac3d300220f4491e862f24ae18cc8ef862b24a6007c02d84e701da144492c84c121b9011e02d801107a6015420b83d1247a0adc023405580220f4c00f8321064644ec92c80811cc500be00f801107a60f4491e862f24ae18ac929878524b2020422480230c4a4944017933b07d500be00f801107a6495c3c2925901021e0c0008209013e0d7c36686eb1495008e00883d307a248f4312924f0c56494c0008209003a1a9c354867924a100061e9801107a248f4023801f07a600441e8923d00b6080c42492c70046494401790dd000218cc31291df249e06cc0db861503860ab415b919b034e032c90381a9052a120c157402387a600440118055233500be1e9801107a248f402d802e80ab0f4c00883d1247a016c000863323be18542ca402380b6080c42388f70046199c1e9801107a248f4315862524a61aa4927402f9a4a15ba011c05b04062134991801f00220f4c01782890046133402a92590102398c18a913b1b32481a02ac28900220f4c3aa9255053e4cdc903402f80b6080c426932310924b1c1e9801107a248f401792590ade) (q (ReplayFast.packedGroup 6 0x8fc8e242cf80160b3c8c4800b208a18ac005831723450b3e167800b2316411c19b91b301aa00247ed8399045a06b468182ad0c5246dc1538dd8866f411c18bc22d01520ace0a782b300e90b3e0058625059e462c5f58460859f189482342c79076213c3484293845a08fc22a806d1e9d0a4635985b280a713342588052851f18a49074271845a01d211fc84f107608bc1e992c283370c840cd421f801a004a10dc00d041a0bcc427935b0c4241da107c0a908c1002e593800a83c713cc10741078a0e041c0174197832e07120cfd2f5105e2c02005c00d0015039611780588017004c005407d855a0a0a038c321077d002e005807d0c5618940728039033e01c40f1800d06c9067e84a817b801a08341b340e582f618ac317819f0392039495b83a310564b1c73592f921f9078e1bc82c4833f18bc13986250c564acc95a820d26b608bc42492c71a4a1a8c003417b8c4a18ac317817a80e301c484b417b82f648bc072923082f7498ca4a925e80fb002c03e921902f64a2c0f1939482f7002c03e92190c461884946817b000a067a0bdd28d251e08349ad822f10924b1c69292f921dd01f6005807d251605ec0f1c03900e242020bdc00d00fa4a2c0e4833926aa43ba03ec6230c424a3ca4a928c8017002c03e802982f6385498b83e9005105ee68e862b03c200140bd41e1a776087428484ff0f5505ee05582da82271624089842f29020fa42358316822713fc498407d8b121c64055807d047e34ec9dd8b4b0a7a078408981298b123854094869d2699044e69d807d047e078431493bb169614f408781ad0b12044c29182db1af2078c3d581ff02fe087c6d284a720da1a7c1168071096a403a089c6010c0a05f4238879b088e00d63a887490cda00d4352407d847e06b433f8635015619fc2c4810f1a764eec16d8b4b0e5e1c1c289850100fa09040bd87510e923b7c1ae8337079e044c1da87ab0436385424f8678847f1884311845b243e4a6494b82b710a905060558d3a8017162405b89111d8e14f4005862f0c560fa4284842703121eac27083628017162476384e1047e1624392800b03c218a40a0906c83c307849484141845a1624392823f00162444763853d021e50cc0d686350282143413881290f5608f46d293ff0d3e044a138c5891d8e02dc6bc85b71c2a1a743a442459b0205fc13881288283162448884e72492055c86d400b9d8e244427380b71636188c31092992696421c3a4800d0b6e083c00590f10282404211fc0b7033f156c144819e8227087c089410d856e043210ecb4b277616246c785090439067e006820d0526067a089caa516f2333c0898c06843b0e4c2db874f06da1d22107c2bf06a907860389086838b0f5466b41bd811e021489d81bd038a078410e8e1b041d087633f91290c62122c8bb41e1838a0f5c0de913b0cfe023c22f81ad0c6a441407283d70cfe45b4201855f14fa0c8c188813d226107160e281bd2276023c22f81e1047e07dc10e423f83ee45b42af916d045e36ac18883232262218424e828483c30214047845f21ae441c0f091170f0a443411782911b560c441398bb30832327c15683a7222506f689d867f011e021422f915922c606f41eb844f047e447c3189161122e1e141818f3d1a22135c34490ad0d4e1aa422b83032742458c6a584310cea1d4c39e8311128a14ea11fc3d70cfe0f220dec0852216117c8ac81f7037908768a6862f22d50786883862f2229077e89c862b228507162559138837b447c319914a811f06f4882808f164e128c892863322a1023e0de849b011d06be89a862b2259023e22f9167035e18a4315916b229a117c0479131010a4564886913b043a08fc12241bda20a44ec0de81c503be0784208820fa23618c48a341e1a27644140e281bd03be113c042808f1f2a44ac987867f223e10742a9842d03c2457c0f9c28f06a1077e89d808f22563ebc9c98919229e02141a8820d051e08140ef915283c30b3c3b68f7707123e4419b83bd25b50716319911b038a18bc072867f011e021422f913122d6083c11782b7043a105c0efc311059d0716319862f22024454233808f8152023a0d7d1210c5a459a047c08f01e70c0c18292e72662003410688de811f06bc0798273010a44ec8859101220e18b4888808f07b22102047d13b01e644043169111035e441c0428631222a117c88681c527aa442c889808f01360fb41f983d9055a3f2c851835703c2337a0e2d13b01e64404318911503e606bc883862d2222113c042910b09da295c00d41af895603ce079808508be44ec88281bd03ee45648a691670c5245ac2768ebb0e620c14045830305f64cc404492e725da0f8400683b3041a235c22681c5040a067c0d783450df106f622d910481e712441398bb3227618ac888862f222a117c8868085060a0c0c42992e703e608bc1b4820721460c444708285059e1232042c0f30c62446c20781f701e6021489d86290c5e18c488b9101220e09b488840f3a28e02ac24a82c72276117c042840f092a12642558635011602248a491392256450c227887d03be1e148548fd10b2604040de80f3261a139c2a98f530e32451224cd147093202dc24a840f010a44ec17d92ed2292446c89c862d2286113c0ef84d7063e3f44854822705a64b449e0835703e2078224dc1f72209103e22f913e858f) (ReplayFast.packedGroup 6 0x36a212bc25709d613dc27a8d528a0f11245ca9443279e3b5a27bc25709ee027c3198d5309fa0bd426e85fd09bd14160048fd08a070adc280c1671c02051227ecd5309f700247f044f784ae10f4275c63302bd0e261168321267e081c156884f0196204c0a8826b023d057e28883891f16367c0af443d8be2354a12bc257087a4094817902d0c661344811443d89d6095c319843d01ea418a093c0ab024e001a21ed06120be10f482a44f580123eea275c2571aa609be006904484af095c13784eb0c66384486444eb84de18cc86590e90bfa43aa22bc0091f8109be137863323aa115c90944df80123fb2093c0ab09c21c641548127019d09be13782b500211376004900889a713846a742f58012401a137c26f05e90f4e15c83d284df10f413742579aa6095c86984d309ab11cc87444d3801a18cc85b42579aa618ac26a84d3032e464c8cb919508a608cc12b8d2489b30e645e144d589aa13ac319917889ab18ac6a9800d2352469c15c8323082e08c48d144d38f2611cc940410386460efa017c5111cc602c45ca857f005e131c312810289a30c8c17043939076213c63841038726040c262c0c5098706a49df81aa898306a476581aa89070a8c0d442e5890624cc256825d065e0c0417244b58a222e5418a8ed7071212d225fc0b708c1116622c823321c912f62888af6896f4bac0d341e18c560782094c1291ca5041e301810686170c2c2bc41f1999607c2164c0af05910d062a28340896b175c3bf43fd816e0ff2258c0a519d912b605486ce824300140904459a1d2439422c90ea8947159424dc32703750ece8d18e0d234d03f68f590cb01fa47a21bac56526190a361c691a48517299c10241cb856e0514174838d074e059c146828b06ea17340e58c7a811f023c00581558852466a047c0050852002c24d80a5014e023c1b384a3217618ac8d183b30c5e41140aa91a689570c8472344a38016029c04783670ac2029421484a3233242ec74691a289470d9c00580a7011e029424d84290c52469c2b082b7158e4d7224ec4f3071d126e2148afa8933465405790c4892f18ac91844958ac20c846e288e317022b2a248c62b24d1067e006819e851f0a3c909448d8aa615840478335078d122e0fb924083330ad40cc41198d1a10c408c415589e2236c55b88ad08924f6c9638154890f0ab45a6447b89ce0ab4177c44f045e0bba23cc4e70202096223ac3111a1508fe2278475047d02463a480910e9d07be27684ef21d1024e48c9000805b040445482c903de024c016446b81be1fec0454197845a065a233c2b70d323bd21e5c3cb1de9117e74f8c4308621a9c4654457857e0042226c6a7291510b61f38722884b0e640db44198ac2320a208c4ed081f109446d4403889e1ad2200c0a521d10ff638c8af7193e0a8437243e9856e0f4e19082e8879318a487243bd8c4643a21d9c4530b610e8e273861087272e542888101071215fc45943898a2218421bcd36b1cd50db6985930d05f64d4c243844d25da168c53083df09d24f9a0c4c44f031208fa16dc2b7028909166c98074832f065c02c421d90f64b9c69a41e391b20b1a0a1c14325ce51e20c4d30f0d6905fe0bf935482af0ab4615400b801605040ab800b0852062405a91048313055c005842905b600ec8824157801602ac0ab800b0b1210a42658321208a35345dd91a7056a144c85d415783120f5c0058589085206b40f190450156132c26482db09ce14f410e91890be20d948d182452176055c60c421d8016162421480ab0996139c822821d0311078e0c48429001616248229189016e2444273836506da42ec0f18c1886db10a40c4800b231241142c4891109ce08b41798ccd109e112403b8045234108768c483650c42468a0c4c429001602ac8cc800b0b122e5431584290996363c273836d0312410c85c8157232906262c484cb0a12363c264862b0312156c1f483cf0dba385421d821c86db0cdc8618157239d002e005836788524672022c0451c2a140c28687aa868b438c1a2927080173d74214800b220906660a2819902cd0d16117834486cb11546aa82c6868b0ad427782ee852308b448d830e802b084c1f1400b86ca12bc1a28039002a002c14891a700724d5400590bb182218a48d14365801612bc00a91990c5e18ac1b1d1a7292a468a0d0c40103410d7622a8647185611ea1aac455046624ac54882ad0af50d461888794868b0054005832104e2411219ccd4d234d0cde823862b209d0b3e48b82b3a6c23cf42768652802b002c8c4939700290a9e00480d4802b0054005919c84b7139c08ac1510c2100560059189001600548224041845e0aca00ac2cf04b602a4009800b002a010460c8013001208b400586e909da055c1eb81ad1fb2045485d4041808202a411f404188aa08b479e806d07ba01940208dbf26b618f4424890129150056005873108f2002400a8fdf2396135411683d7035a1ba427681572182045697c817f054e0fb41568114862f18a48ca425b8c6e0b3c005825b231e412c116862108f20c5c8e28f3d00da115414983e100ca019c85f84e7010e05443088fdc84b70b3c005918900164114005863708f21cc400a86210016468a00ac22d08aa08fc79e806d11f63a741f083dd00ca019c2748015092e0ff4441895104b61a3c3eb8908862f18dc005862108f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4317809e866f12f40384097a4ae025c92940718c5e18940388337234e49b431981f723d501c608880708673084c335433780e2044419b428d851a467a19bc625066e0ce40ce883108b62c042484339a1760da41c043378c6601c4195c0b7063f03cc8bd42e3a3ca479c1ce91e2842b085425387f684d70ae40a28adb065508ee1918321216901c6315807080ff36a41048d0080e301c48698071241e01c403f8369242501fe31991d500e318cc008807f00e2433c87f940f07d242c2038c07102a7503c008407180fe18cc0a990b300e243420a9c6330476432a03fc01100fe503c0a9417b86420dea0a9c4292346044e1b9914280ff18cc008940f00fe47ac608914680ff0da41e9911a80b717c406a401184d60044315807f00b61444058817b277618bc0a9903d207e40d481d8b950aa602f619181ba80b718bc02d807f0c56044c81d805b00fe044c81a805b0c6601fc0899033017a053a02dc07f0c6618ac26a807f00b618ac83b405b80fe18cc02d832505c640b4170902285c70c9421f8bb720bd016e03f863300b640b4a4a902280b701fc3198f2700b600420f0c785103906be19383be82bf00241b040fd87d615f40d0408d811a0c7c936834324e90236937834324ed01fe31781530c66023407e801100fe0f5c0f0817b02be44640d7826f833a07e69c1939318e1057e008817b0c56057c2399173021a45da0afd12722524494191815e83c3044c85990b5214e17f4852417b8b162e520a9c10f0c6603f4315814907a1023631780fd0c6602348f592130f264a02046c1130c5603f431983d70292034c1718241067e02343cf83492656343c67986f11a09044e12f801081fb0044317805b80b602ac2c493bb03c207e2046c24102921ba40bd81532236065c0ef405b80221624315807f022600149dd8b4b011a024436e81a91f3206aa008c26b00b6004407e805b0022419c137902b0c66416c19b84d121250cde288805b0022398c319862b2276416ca4a908e84df18ac008805b211e18cc1b4905a8393398c2c6808c80b718bc02d826f039201fc00892b1045a102c088922a80b709ac008826f07ae016c5be8e6322760724317922b071243e202dc1c900fe016c05b829d124d016e31580d304de0724008862f24564ab402d814e84df18ac03f81110022072403f847324520394642818a84d7044403f41c98c6600448ef41918c5646f203fc07f020709bc06a407f80fe12fc081863322f504d62c5803b0789040e319819101a903f6317909081af0ad407f407f8c5603f490780fd0c6601fc821845b20a901fe07e863300fe035c2578103232e45e409a90b916a62b143179103232a09ac05f413581560724881858b1b1e04d20e4c233039204d609a91948393363c2a985f4820703f4319845b23a903f6319807f01ae0f5c07e8103066e47448c1862f0bfa473a081c1032082414c5db902101622b143179031292a41420cbc2b706fd057e118826b1b55040e8bd80ab158a18bc19c910481fb18cc03f80d701fa02ac081905d213e18bc268909c8207040c8f3815f2286162c6c785fd24f5057e8f3862f1a9a49ea081d20302062b148ba41038c5e353495c40fd815618cc03f80d701fa057c5628103206608340ce93931041057e8308ac50c5e08bc81f8e89214103f60af863301fa06460cb850a82bf18cc03f80d7158a18bc0aa912908e645da0aac321010104360ce939316c101fe3198011013201fc8de918d209245fc317810d237d01fe319801102aa18cc008807f20b6116c847407f8022026431980d702be01fc8fb862f0bfa4ab203fc62f002206749c1807f046635647b18625255501fe008807e82bf47ec957862f021a4ac20aad1d92452419c1198059039218949134135857e0dfa03fd1f700fe102a084c62f02bd03f6191801e81af02ac06b858916964eec6c7850901220f3c231842709c2078206bc01102a90266006919a80230ff431580111aa609bc28785150c6618942ba80b70be2035c48883150b0204d426d8191050a51d41ff80c50131035e2f8862f0aea139c27f85090a22064407e80b70c5e0ffc06b8297013203e40848ec7026a0a1c156846a8a2b004405b8d6f000d143e00880b7000e10543dc803c87fb044400842e587fa0b9222cc32704e1042605b8109018a0a0c98c8da081fb116486540118c5e0042017c32100e90046017862b01fa027c319801121a6484c8ea82bf20c60dfc90744d5a04a41ac834836920a9095e118852c82f7484c895920f23aa0afc6c64011805e03f404f86330022409c07a90568023095c01780fd013e18cc1718010824f049c5e540118c4a02ac003862b082a00f47318b55283a004426a90ca802318941208149073633ec0bd801123d505ee00891e30e2647a20a9c39b02a6303a07ec0fd20c618cc8c4817b23a903f631980fc81873af42c681bf018604ea07ec0ab005e001c12b8d5302be09bc20a80fd0079142e006917a81fb2d5407e842908e6469a07ec0fd22f500be6a984f504ae10f40178d530a16137a017c633005d142e28586330a1e432c8548d4d21d1143e055839b00220e6c88d91eb02a60c8472d8acb10ae154c9ed8c230995142e12b8d530b1a398c5aa8b9509ce115c17a84df0572004427d862700123ffc1c7900489ef00247ff42578c5e095a275c6b10412) (ReplayFast.packedGroup 6 0x4c3c68a83c6824318c412d844f00b60a2c55b93bd220a46a448c91a118ae133400d812126a9096e8cd825b070218c418b438187020c5e8bd800b288a0c5a1c0c2d305160a1c188864706ff5114822425b86c6466c02d9189220a0c84a22904508aa08c47be825b0c8d0d8e562919a86c318c48bd43498692467a1aed17b05160d921a1d17b233a0d0c3dd813d23520c442af8a7c86874674227841506860a2c2468328869346742279189044a188c8d343418646078218bd1a9208a11541188341062e04f21a1d17b235208bc1a0c28b186e469a145d19d09da469a0c9c56100122d2413481931022213c14543378a26132a195c311023e05442584189889e33e40c49184862b0b5409e87bb06220c5453e835d0abe414a18fc4f3057e0bba18bc311010108a61938228862b41048c3855f0a35027e22a809e810f00240438fab06310c0619085611c2d0b8e1918913001211f2162c32312250ace1098d3485370c143aa8ce8852711f4102427188fa2082132c45508b9095e05b87d712121154242420d88aa3a720c1c455291504d60e6818280834664020919b026a095c1068005035e2252106c317232245e4005919705fe3cf41068de90c9a3f5c1f6910302fe00ec0d790b884af45ec09a82570c52001417f81af0566126212bc46104ae5114826425784ae29dc1f6800b041a3f648d4817f0c9a42ec882803b035d095e314905100724be486281af85fe4d84277865103f904d68c4813522f504b626d812c826b099409a84bf272e411209ad10b026a4e5c8254135801611648e440b584d20bfa020d19b04ae45ec00580412326440c0d791968083095c8bd800b016a01048d9911123a204d400591d1064e00e4138904e826b4be486184ef0c95010612b917b0016010488381af2371010612b917b016a4e5c0058041000a46a488290450ac611549aa813484af09948c44065810e019209ad37f217502d68bd8257233a04d48c691bd016a010209ac257233a04d48c44257a2f6095c8c691bb016e01048de4257a2f60a4c8c591ad04ae12fc8234293a33a45ec14991030016465c0d791928527095c8d1800b2352441412590450cb2115419383b284af02dca2240d9807203643d5842a849702dc88290bb05264112106c24f05f5067e1f38cc8813f200412b887a812f08b402c8c850389014604b8051013e0c0c17d92e7258e31c4014409f80a2025c312809f2416067c8c4409f8002463c04f8625245d027e1068001058a125a04bc09700a3014404f913b014e027c028913b0496001c01b862b0c5e41bc929819724ad092e04f856e849308b420541b1837a45720a9d027023308b4100409f813e04640a9862f036101fe15a807e83cb0ad4117807e8363384407a808b05f64c8c96381b103bf41ec03590e8836306b47228289035206ac0e18209036202740ef806b0491077e31590e482a718bc21491a708e6380c822409f823201443179147056e0f5c0a980f5028a42a4144809f035505d621b8a8e82a706f40ef41198c66014488d862b0c4a479c70182e320ae052422983030316352c6888118828f0c8c1f1411d8abe185a07ec4530316013c6a540e78a86182c073405181fa01449034109855a084207ec051033a03549c9885f12760262078c2b509d50146315805101e20004904920f0c4a18cc8ea8561021e3e5404e930d26160efc9b08209089210c43cf88db034e246427381e5241a0fac9e6867881e30144065c4292311014606583210ac20c0c985880f25ce0474028886e81970dcc0008366817b217c6f9409f8ec24d52038c37b21bd00a6315920e802310a485d4001802201c42888029062a0004237942101960d041f5400180e200a42888911062a00040088153013d00a603880b10a220044084802908de50841f58341098d00a605e802901e244ea05ec1090c6602f2078c029000218ac31980f1245a48a40d791d881e318bc014863301e20fa492b40f18052477a065c0710a2200442378c2701fa5082014c0cb005210540a981110109032e03880290a220c54488841500020044087809f9dae05d425a4029805206b408480bd013e44ac00092150aca01c420a85110a0e4c3204fc029035a042404f80bd802201c4317851102d200dc12c806f06020b7c1da838b010601ec23480a2813f042401480010c5e18ac17d809f258e451c2499142813f027c17a80d4813f0b8406a832509b900a60148111005218cc19540978c664752014c071000218bc3158b950c66154c8f691e723aa02f48f5400180e214443158625005202c426384cd066e027c3178e630c6644ec92b925323be49549278097045e481c1258000813f032c19b80710162144426384cd0c661894317862b01e2051c04f8111241e482c11783990e05027e088809e828f01c428880b10c5618bc3128633098e133419b80cb01e204448ea40f1816203c42149189233e468c8d291a70e2608bc0a3824b849601d2078c31f23a9032e03880b10a22132c2a986331cc61894317862b04e603c404f80cb02a20d0c1a491471fa20a6c89f43498642047c407881110b2213499a92c324f50d0e88d819d06421b5a078c33700e214443198e63005218bc31580f1010904260388633021103c6078842906c503c68bd871f23d1032e03880b10a22131c3198625019603c41cf84c4813f)) (q (ReplayFast.packedGroup 6 0xbae05480f285030cbc14042e580120b1e1798dda855710c44108eb70e7d0a465448b4884fb0c8c078426586e644ea03ec0a9053a51740e1807d02cd094e04b802e813f027c172402d814a00b20f0c17303c1091e0568264848b00348d4424182060cea119c0371cf9083e052892083d70ebc11141c5844646020bcc41500a1040e0f5848281b71ba413e406d800201b2017c02f0205019e191801d8abe0072017c06706ce00bc0bc406d84e601b2017c0db038a00bc00591ab041e462c11991b30482036c00580fd23550906229822d003e0df435083cb0522241c477868e8467036c0e2820f231618a423991b6838b00bc005820f00b7014402d40e9a7362412017c02f23522a3c0e2804f01a900be017820f23110276552809c805f0904074824923a208cc122803b005d09169aa84d9218d090606d862b049246e206dc06706ce036c0bcc22322f5036e11180db02f2090406a417981660f5c03640db82f2036c009824188a206746a59393009e335a06dc00b016618a406d4179844645ec0bc8249235105e6059862901660f5c1118179082a01b20bcc06702f20dd48ce4179a38e46fc6da91d2824b0fcc15540e984924702036c6210081019e00084af0446019c05991b3048245f411880ab01d246e400591ab00da46dc0bc918b024a0cdc26c837e82f302cc00091b3044645f400591ab08a6091c257834d28e61ee41bf817905f2441a036c0b3000246cc0368473231501b600080e92372002c8d580ab0f722a9c163910700da0912074c0ab000203a2033c22300cd00be017911680cf18a40334185856a1092074c22d081606743eb918a80cf0004033917d236e11cc25f918a80cf019c310917b001600041a1804101b711cc8df40678c42019c000804122f608b4239840b23a5019e0748451095e10e46a58303033a0bfc98685c30b3a4eac97393831e7a512c8bd848f0a5608b402c81c51cbe06dc03382eb04a60d1c1b78185022e036c33e87f31db617f476740e98c4209cc000804122f6114405b80e886ff42fc00090bc86eb10b48cd415985f613cc0ac43658c0a111a0f8c1f121d50d8e1908192865713cc4628e5a859f157c191931e84470b3c195822286c30c8c1c2434381560d0a1aec72d0ec50d5e318925686ab02ac232434989ce10e21a1c451083e10e219ec3f3249d0cae0068863059d0ca622a823107f634d218ac3190fce000c484888108aa08c400f820d192e1a3c477806685cf0b9c83241238e32138409142ef90224c8c17743018c5a1202177d35f02af0c942b1945b02ae09ea029d42d00a6516a173c18b243d074e229823108be082469a81d3109210c4480844d1c310b560c5862d250d0b3e31982c98852466214bc18b22a10a2e188829284d7163c5fb803b1f6204fa0ffc453010d02562b481ff012a2c92132c169026d042603581088497092c903425d8b8a500a12dc4cd04d5095e059919884ab4fb47d28ea08497483c71b9212847f0fd432442298a66484a111c62d016507c686e90e51c3643a20f1c0b32365012e2ec804a83c30b5c11c8396823b08c408e40b181620cda0c4c22f0f8d061e15a818682c302c4a2240eba8021202059c027015602ca073c2b909e60582059d1a3004e039c075919d2312225405984ef220a38d48cd8189234e001416740eb804e039c8ce80eb0312466c1ec882c8313002c1b040eb804e0a2c8d380eb0572029c882832102c320740b08687082d03ae8d3828b233a009c002887f059e38d48cd40e7804e02ac8d18027233a46a407382730166225488284ef0ac60c9ca2d87b526fa22bc3438efc81cf467401380eb0c62029407340eb815203aa0bfc4f303c103ae8ce918923520a2c8d3832303c21e143da887e81d31f5c0f1888104a9027e2568af701d20972013d1a301d6009c04f84232089049620a85530b1a146c190808481d7009c04f80eb0312049411f917a824b04940bf418982fe062431893d52696113c85d91a709ae13cc209887b06521fb49738553009e0b9a0c4c415089e42ec8c4940f010a0c840b08631234d05fe22784152352503c1ba8084824b1054008918922f60ad460882ef1cca0212075c027013e049403585f1020205fc11f88a922f60b4c07581dd059105fe20a806b010a113c8c48d4b009e0dda09ec7850aca08a2092c02708ca027a084c58b0992132c29e85230bbe0492075c2d30e3a374c1ab829703e20cf2013c09f2336042485d813d288a4114118802722f6092c1b2858b0445009ea22904508aa18c456291a7220a03ac013413da3124ea401d8039220a2a84822410980b604f48c49445158a411488282310642105c0848646827b027c1a691a7027a45ec00591a904ae0384822413d85a6097c6e98311027a34ec9dd904509ce191a09ed105235209941bf409fa346027c8ce412190e615aa073d0bb231245ec27782b5176e0bbc8d4800b2335027e073809f07b242ea04fc0e706c6466c85d9105013e0dfa073d19d0242096c20a805b01ce05fc0de84030ac2062444982d5027a2044195417f80b6096c09080e70686411418a835c81cf105407384190379039e169863107ae04040fd8f8b096224f44ae944d0c26039a0abc157023d048602d825b0242113c8c4917b045e0c048828381208a0d541f683490c6e05fa1c0c10102d2096423d84b0862f) (q (ReplayFast.packedGroup 6 0x4e6927925524ae119ca07906e8227004c31086290cfe1cc40d68107022637fc89f91451d56072a089c373228d041e05584e115ee0aa43718d4f1a924bba02fc05f020d02563378094820f004c00082fb033a4b1c9c9810718e2487a083c001033a4e4c17d92c7012e0dcc07a810718e2421c03590f0820f09bc8a840eb9cc644e202fc0130156008e01180eb01ea017c23b920e81d7025c075847720ee01ac87240eb865e01ac86e4023833a4e4c17d92c718e2044c9074013869e004c0119208819b3d74028405f84de48a2011c34f0046017c20a801300fb014426f80d4804701f401140c9840a08240d1402380be004c0d6920501920334083920b0046483c314921301d613b4908809b026a245c15682bf1fda4d8486988db096205a489540238046113c1c981fd1fda3cf498790d3020234ac20184e704b244aa083c621241e113c1c98f3d261e34ac4008403083a139c58490d32256154c09c40cd80262464906405f80be004c066862f069e484c903862b288a483c1b48b08819b017c009802b053a02a414182ad035a06749c1862b029206da02fc0c90026017a064c013069e00aa02fc34f240a481c01c9355035e434a015c09720c5004e02f802b04e6004c0bc82a71ff9017e009802b01924934931862b24be525489e8fb7032e41c2015c01300be033401540d186e63f42066ce0304e605e41b9850501a90326317801280bf004c317834c80ab05ac07b402b819a004c02f810701925084613862f08de154c2c181a107d600ac0c684e70a72034425d8289116a217c13b8e4500a903260d6862b029218bc0644107820e508401c8fb7184e11bc2c18214820f035417d845709ea4b1c54040cd8026017c312827300a2437492781871ff503260c290e521d2065c813405f82be004c02f8013014a001ca22862b158a058c317810701920a2416d914724f6055483d40c9820202943b080cd019216e49c04163835a0294a22862b02922b14317816305e620ec0db82b724da41ec34d900682c7141417a8d4d09e9017e1398051249e3fec00482f31076106c02f415f8c4a004a05ec3050d52214447b815e8027004c05e816280ff18447c5817305bd004e05e923f017a004c03f81ad03662f2c84682a90eda006c10482190dc21334271875d03ea1e647bb874b0aa60c441058387097212c445788b525ce217c314935b04f60ad487841b3817a06cc07a90da83b70abc983818e8367029405e81b3247a511404b906c836701fc05e92410026384417d837320da4b1c89c816901ca3fe420d86292489039605280e509620a24203414f855e069a072c1ab04324f4c08082af01920334970816b05b216e43b884e4817b039402cc059033a03d404b837310be0a2405e827704f243a4200907b228e0ab4188801880b306a40d581c30412012402c40eba11a0aa43b6801b0dc2138c69b81f481cb067407593930365004e0a780131796423413382a900fe039407a83731cf20bb411083bb06b9039684681c317960824154804906e6067407a80e5272618a4843915121e22ca4112415f8cce190c3a987110dc1053e009908d03862f2c1048049029e01660ed907b02ce0bec07a805906e60ab497690e9044e2d348a3414fa11a070c075c16705f603d402c837301ca08bc15692ed0c52089c8a18b4d21c9004e075807f0026067442f923f2482491c924815f1b2e09fc722913905c2436c1448311044903ae03f801301d619fc045935f0e620d340a7803902364d542a981f924b649849318f37039507e60f784ba829f067405e9257123249d2075c07f00260bec075814f040e07e4931414f856e053c9348cd924bd03ae00980eb0676004e314819d2726004c9218ea92489004e101807f0c52004c01c9355033a4e4c17d92c7062e0ad40d78f1f24bd0c5e8718ea921c9004e009925b24be49341ce925c8367070c0d3820903661402101c19d272608bc0e181a7041218a40d68149040508be0d680590c520522112c0370982091a103d27b24ae0fe493a407f8c4201fa0b1c5032491057e1a3906c82671c240f692ea80ff0dbc0999245247e01fc91e8623249252540a1cf5d227101fe117807f21b602940a1913902d2058c0af8ff882c707b41e684b0828708bc2b0832117b2050c0b14139806e04e412c413386de188c099925f24c608bc15b9495036e44f45b9883b106e4c3c9738207288a4932103c22f089e0c7c103841d08ea437a099c1f90266140c93d4133845e31bc18883210266113c03f82250726451c18b90e8848300dc89d41f980724d540f788452706217c05e8d5121d107962b08c3d1bb60c8446d8f9b10264c3c100811f09d2133c35a884325f904ce6378321062244ec09981e521b904ce1e381690aa607e41c988b504d212ec1d18ffa803300dc12381690265004e12082fb00260dcc28080f525da450c15690e5169a05a403784b1044e139c801805900320f7a120c22f18de0c84120806b045e0dd422783f706890dd607a90dc848345041fb913a827305a41e3813906660304120436f8c460d3604b850320f503ae075809706e6067405e903c81d7163c5fb803b130e5204075434788e64922197c097065d0cee19d819d1c224e0c9c98c7120ed0cee0ce8097017a424219bc32109d50cbe137908e84a710a412941e7855e079a17cc04f1041) (ReplayFast.packedGroup 6 0x10540d680410c42044a013c013085246248cc8013085202dc31480268227009c8cc41078026466c8d291a1067246a207ac33303b503c621b93ec81d323bc616404d8eaa0132072c0e50532076c19882d1050d01ee0b6807a81cb0a540f440d1886e0c14181930b11ee4b9c39b4071867a3fea02ec3e100ba33247dd80711ff5025e3838f7680d308241f1405387b624dc1494023839a0fcc1c140198ea2071c09d40138032044400c80010046481400980190002492c1b982492272503c83640238046014c9038013242a00640ce80972726418ca07912b01aa0be47d440538046006405580528047004c072802327a6006407a809701a2503c0348373215101a60558069000d034600980f5003241f4813906f06e60c8c068903705c20552072c0190156511404b837304be40da034c0d1035a0bec9768069055a0b7c0b38173038618444258cde80d33e2c25884e700d20f7c1f68b2481a34d540588513025e02c4972851302ba3b5a026c0e90589012600080d121e1008e0248019009a004c90a90d31fda008c9038001240a0bec13692ed241e18a490981b90c422962011c01901565114011404d8092008c00c80010026058403592051fda485489592070f3e159453e920f0c52484c17d824f0c42482a024c1ad003201342698001033a03d49c1804921c2436c7e090e7024a106c1e490e8809306b400c804d0026067442f8023015601ac024879f15da130a026c013009a03d4875832305c20ef2026c023002601ac3cf8373077e0132015c4f501a9008e0158023012e0dcc81b40238026025c83e832300460b8483d4023812e0064000906d015603d481380b10b1618a401140d18002398203fc2a9098201fa038c45108a6491202fc05f25c10126151830b035100661a78018805313d44314019803200a4904801324ca0c8c024803926aa01c2024d2090026499412490708053006402480d121a606749c19393005600e46388029035e4812068c04900320294029d4450055012600c8049002606749c18053288a03d404ac3730751014e02990eb150241f2029c24901fe0ad481340498032004c052944526aa00ec3cf808b00ea08b483e82ef206d0076184830f06463a5a00cc019075a01249048019179608240a38013003a012604a8019211a070c0298bcb04120124154814720c605d4906821901a201449028dbf1936483c1138629242601641158b0921a6112408083c125c1034600c8bcb0412137c06840958026485400c908d0386014c5e582090092004c83e809501ca004c7ac8f550d920db2072c0131c06442204ac013012a41f2068c2711c0644aa029c019179608240098053244a051c9534053803242340e18bcb05520824009920724b20344191804927a6005435880f120de494415690dd172e0abc258816d064644ec6ed8c3d1026014a068d20724b23fec19180090525014e029913a81930c8c03ec08b033a4c8c9c98938803b4a9c009923306e6384400e909880b30de4219404d8c42450a00cc34f0031007670191628033013403e804d0032029c009879f014a001400e927f24c249548739145056a1e4c24a9078803b029400e8058809b006405380132212032490a920724122c2489584ef08da05bc026804f1bcd032600c80a700261e7c05280f117322e5c87390a91d02079202cc0f102a5006600c805900fb01f490240598032016400e924700a2380c80282e52289007600e923f00a2380c7fe82e52279007604a8323003a004c91e80511c063fec8848290812b004c92580511c061374163914880b30064009805924fe491c83c805106be019e004900480b30064009805924ca41c491f85fd0695016602c8323003a41bc91e835f00a200247fd40598026492c02884dd01a90066009801924fe484493092550abe0c8c53e946b0402046493c90e7044e41e4310926b00b205a41e08449107a4ef41d1900480b3004c93f855f064651ac8739145066e30f41b1945b055a084406840198026006490a9207241200ac17f936100b20aec869405980260bfc9b092152412481c547830325ce485406a8f1b09be013c2738101040a09643cf40198032004c04b809500b2004c932832304fa080486f822705f60dcc07f92ed090e44f202cc013012e025406480670026016406a80f506e61374875914902d20392025c04b078d03260099259064609f410090dd044e0bec1b980ff25da121c89d4095a0fa41bc0339070809700dc0b48247029a16442eb861100950066009801924fe48449309255059e49ca00cc0130032483490a8339240d00660098097012a006492e925100ce49da00cc01305f6084c0ce80f5258e4e4c42f8205058a0c443cf827521d608947b08018812b41f4837907120ea157c1b0405f9e8e171a009c0130222004c02f80ab0bd634ec0ce80972726217c831893b206d017e009805f033a4e4c17d92c7053a1c2c1568e690622032203fc0ab09c2377a02fc0130002017c902805f0026000404b837301ea41b489c806b21b5017e02f8113035a004c3108629020e19fc147920b2422481c70882fb20c64bb448e824f1fda4f4c03f84b307be0afc1f6809521a501fe27384f300fe434a089c1ad0026188431481070226398c273813902aa0adc0af8163071a503c83c4163a81e41ca0afc22d1a7d055670880f503bd)))) (q (q (ReplayFast.packedGroup 6 0x1b9c8f540978036133405691e30172479c22781d305ee415c7f080c323c2163473180970391030e2cf852508f2432a05cc01b099a1db4056847f23c21b9c9a982dd23d502b60568633023e03347ae84fd23bd02b68ee82230172041c1998105035618c40a780ad1d7a18b40638018815b041c19980c31a424f1c1da83b10c621ca40d58cd5081a029c91e803b0b0e02b409f81710a42030406385510951041608380a70172053c199874f0ea204141ca941b0051053e2c7923c820b08243398bf705a9030e9e3810700361db415484e30c4e030a077c01b0eda189c08393c70552138c19980c38dc21d2c3cc872c8173053c11182170412029c08393c7066618c405c811302d603bc07b81050186378456c83968173380c0a782230c62041c3168333005202e40ec943528aa0a2406080190aa6436c0a2930d0572114c94c40b99ff202e4922414f844633547fc8107034e34840a786790c5a0ed4922947b017208cc014414f876a10c43169245029e251c0144115876a19ec33b811526861e743a641679c0600ba0b1c42901650576196833303cd055e9e381be829f4d0c9fc814f00f700dc11c807a823f09cc02083351d9a088c48182890a1608fc8bd41158cf619dc25293a4821701048eb4101a1a6483c90492071c7a4852062c4af013d00fe01f9311104102e611881fe815f16fc0c54055822a047a015c1eb04460764a1a8cd50c5a2c5c0c0863107ca0702012d3b1015e0b4c38e8025050d00a6015802920f2321c1114029844601541eb815700520764a1a8cd50c62515406281010172510c0858656805300a402a415780aa0f5c111802b03b250d40ae829d20fa1d1c83140558c6601520a7c1d70b420abc27c40558c62189c84486c90446420c18187130116203c991935f02b641949e3872900aa40a4221827f05124204a1a8091029d01563168223020e421c05282d700aa0244845831d0f0a139c07b816b280e0e1c81c83251b6d015616b862d210e42040ae908b063a055c27380552071057e2028eb8820f4f1c1578106829f3ef40a7908a82bb41b4318907120f6189c276822320e6074483c819f071a0c0c7dd82ad25ce076466a81c104121f8a0adc15520ae0d3c111415584e601020a9c2b90ff1053e004801c829b515406280d381562d2a048c00120da0244069804f20ed0246048906e81a718b40a64091829a18b40a68091204e17ac111903719960dcc8314091829a18c4055814d0446034c000858916964eec29e80910a4616dc302817d088e19cc66a802a829b009c82b414b859a0a02092d3b10c4e04940a741478002476a083c107034d044e1658112826f07540d340ad815a06fc0c782d702d603bc09b80c1035504e63ba8219054a052c1b5413585fa0c1a097c085013d002e009800a824b075415785a10eea4d3a08cc1d928b9044e16b82ae820f16841578b4281e7335410b862727a6305406dc1d9096e040416b817301dd02de9e382af0355027e04f80b68197004c21491a6817f004c16440b7817e032c314862d23d613b431091e31dc23b9405b86c901b60fc41f7808b05fe1b9c9af8f3d097609741f040db817e18a431691eb14ee032a067c50b01a9032e3158262817f18b48f040b78c5a027c8f0862d013e02dc8f4862d0c5247ac05f91df0196446c01d81af0095032e316862923d618848f180bf23be3b8433f80cb20ae32342b185590aaa0bec27692ed123a3a746f48f530966112c1f88cd2819718b431491eb288a046c01c80a90aa6012c25591d4817f13b417f842d26c2415c46d8e03223502de316809f0c56477204fc62b0c42004c04f848b2331027e314809f002610a401791a709da380c88280b7000e4d549ca808f217646248d482bf1f4502de0178039081e466a04fc01306cd01b6220804080b3004c21491ae80af162400084cb169614f4291860106b1013e055847680974d5486540418852004c8c4804100264e5c017404180460104009804b095a24cc8d182ad06224b3a025c013005e000402580a9234618bc31291a7233e0c141df885306220a1c142837101b6442488280bf2351012e00991a4808318ac011402d92660a84054805709c21c641ad80ce8047008c013c253002600bc013821b20e5009e00981f7005d008e2148013231202a4214802300264622011c429004e008c0208013233a46648d384ed0226466c02c804b00da3f640278287055a00b4499828c809f004c1888335220a158455984bb009e3e9a036c0132336469c8ce806d1266469409a80b680db004c188833503264412025c013233646748cc91a709da46a42af809f1f4e004c036804b064e441204fc55f06223e9c036cf1b009e05ba02cc0132336469c27690bb057e01648d4806d12664694310809b233d01b60098311066a44142b086d9156612ec027c04f0f9d0166009855f00b210cc5428807038622b42f883ed27b629b407c8032804f004c3148112804702ac0368023004e4e5c0d6809e8047008c036c0130195008e01180f3002610540d6806d0225008e01380f30026469c8cc91a50226041c3dc8621233e0bec0118713123a3f6411e856927fe04640b386f7038613cc2c990ba8233004c15682bf0e1642ec144815b041d041e009919b2352041c0ce830327264e84a078085064e15941558fa8816f18848cf40418026) (q (ReplayFast.packedGroup 6 0xc22a8319003e2424074868e8023013c00880132195013e084862d009e4392084c00121b504160869244812f069c68381c3012d040e31381d9002d03f6000919881f300040aa91dc805b0304016842902cd03de02091d4805b00b4060c4e10552423431086290dc60c34060407b86e64752025c001021500b6316802d095e01ec025918922f60c8407ac62905c2469a025c02d095e01ec00080f50a16432c8ee91d511f60c8442e8e5b009503d60cd804081e705548bd40ef82b6418a073c00102b64192021c1bd025e4492002c00500850396002813481b7001406d4057800a015a071c0050211037e00280e480bf001402f40dd800a09aa066c0050771031e0028a94818b00141db40c1800a4db205fc005053102ae00293d481531e1439e40a7800a184c09640a3800a511204ac2130315023e1be8040810b04a404f407b810a01ea041c013220900ce00991de804324cc256824d0445005e0008592800f001c002c01701060014010862f23d5008600b80830066028c055809504fe00848f440338106005c01991e2810718cc0024021812a02ac27880a304b61492002c017000a028c8ee822306e60e9200bc0a3012a0ad400980ab095e10a404780a723520d4c8824005800a00840414005815202fc31880330146025406080051ffe12748024005812a028c15c80ab09de00cc00288e90976154c00b926b01c61124053913f16fe10bc92740178156028c04a84ef11d212ec15c849d07e6029c1958017022e4512060c095015613bc019926d033e401a05fc0ab0446028c04a8005017d02a605582230146025400280a9017f50d40ec862d0c620a2406081af24f60f6492b40a98156025405182ff1e7a1fc40ce8223017e0fcc61d80a8817f02ac04a81fd09de0bfc9b084bb0b8a14942cd8f3d0fe214c424486c91c4e38ac9f340a980662e3a041c0ab170a0254277800518b607f42a98561089210bc8ef40618c423fa2019c62701560184041809509de00cc8f380bf0152477a05fc0ab0106025400281ae8173006488d40a99c6a2e12041c0330c4e3a9a030c0c5015500ce0108625017d00860518095056a0e640db81b505fe070c1138095015613bc05182b5000a3cf43fe83df1002169c06f83ed0892054403080f90042020c0198fba814702e4054920b0082028a05cc0410152475405c8633240902e604a80ab09de0f5c0548f071e1602e48c4804123aa001417d82ff03fa149497693db26c21fc425d83ed05820fbc1f8859b0b8a35942ff80f90c5a18c43ee80df01ba06bca05824b24260af40b240c3854e3fba05cc0410152065411191d4815702ac05c40c1812a13cc6498b4702a502e60618ad3017203040cd8b7a818703040e28ad3017203041b98b7a81832b4c04a817b014e44f205cc0b9013e497a05cc63124c6025405492090c6648fc1d580e6814b13cc649815307da03e46b24095814a0252056c3c3077608849e54095815a025400840ad8152434a050c01302c5025e353815e80f704bc0d8404b8c5247aa021ccdb0a15006e9f686a90cce16a43b3401980b6028400d91e9015a010c4c384490032188c5fb842100f6025c8f5804b0736038a00dc01900b602b4050801a815b0064313811f00b6475204bc05b01423a9c00c407b8032025c313807a812f016c00c811f012e028e31391d4812f00643138096802f06e427980168143189c00c409780b6010c4c384490032188c2f591fd012e029c081815d0b0e04e40a881e7151605ac866409780b6088c03d850b10c501ee02d811f23ba02b40a3405b9c06009a00cc01900f63edc04b811f00b501ee013807a812f004c03dc01907ae02b404b40198032047c03d85eb0142010c8ea40a180f6503c013407b803201ec05f91dc80f7006403d80970086261c22491e10faa07f486540978032047c8ea407b802610a4031c09f01650066053801880bb437c9319261093a496a00cc019130e2fdc21d82230c66018c9e39445037e161c2f383008033088c0778633023e088c31881ad0172030c02e943503b218b4a0694550512030401480f30032154c0509379240e4374221925680bb030c11193c70446025c10c8063031e028c316805d0466128403d40a38446018c051807b0c5a01761f3805c8187088c03181568173088c5e5806301710176111806300ba02e60ab809680bb18c40d68223017200a402e80630412030c2738e6306064b9c0f78d3524bd030e11182191c06044c02e84e701ee05ac2d08243038102e608f80a1815a481204bc6310446022c43580d519aa0bd403384f70356041c38982890da60452031c217026d010e04b91df015a380c82b84510186054405c85530b1a04c420e8139111e1f9c03180a109f6010c8f093d303b623b40b584ef219502e605680c709f64f4c05c813903b60e543a840c3a3be02b4701905708a2025c398810f0186033427d93d301723b8477281390276076c1da810523c632a407e8d4b261a10e41f783f123ce10d42e1883501ea0482082c1ed1bde03043ef40f58c5210b48f540cd815a031e06391e10006220439191eb062a014c1a891e6818f02b41a48e628187477c0568e0320ae11442a9858d083a4da418784fb23c24ebc27384ef0c22432a05cc32d01e9025e8ef917b012e07cc8f440978a16025c00dc623015a006c266847f23c2) (ReplayFast.packedGroup 6 0x88c006807303b2028c701803f002e004201fd2072256084c01f407380ce01fc1718073241501fe7f68055200d01ce00686a90076019c11182e304260a6c093921080cf0d3c0b1403b801a008c01d806700e6478c8f2807f11d6007a03fc02323ca1aa4109829a80e7019c006905700460c0c9738d3504264792033c07f001900ee0068023085202cc00991e923c6479401d88b120ad00ee009803b00ce475201dc01300464794002829f1b42084c145400d804649c4039803b241e0214059800d01990216039803b069e483a01dc30325ce008c9388011007641dc3d9806b228500ee11182ff261e23ec6398007228600ec6f5925280e702848f340578eaa0c8c05440218c62332c011802100ad01be2a980c4805b0bac0594023805a008c175811101e500b6016822280a70abc2d081a6805b0444011c02d0002008c029804b00de004c06491f280df008c029802d0002492c8cc806d23b9014e11180010046481401680230002014c128807c80a70004016802300a607645648e8a80a70044035802900de0004016802300a61374316810480df008c000802d1591013e0ec8e8a804700b40118011009e088c318807300de00a203cc0b51ff501ce027822300460044081804f0c6200b403c862d00e501e61188455010e401c095900880e70a9c801406f820e0b5c3168e0300e605cc9a4404f8046013c016806f0166033c8d4832301e901be009802d019247b2011c0010046475411181270c4e48441118001241618c4909806f0386076405d406fa41618b4907802d060a21440458089242248541118001242608a409587131ea60e9c01484e709e60ab4869808500de07049a4810314b20cfc3cf81c700f210346c58640810b3fb4869807b808a001a027c04f008211040ca802d048a0352027c1950446475401691ed064609848f48123011501160ec804e805b11fc03d802d0c4e18c40008045002202148699213240a482c0ac8fec810b0d3c0534045805a01ec05386270c6202b400c8001015e001c0228141009e070c0588085228e0dcc909408580020214908920b01770b041c14085810a0dcc04740b1a2720dcc9024045800202440168007014e02b40578019007a193c022850d0842120424f867904120f5469a82051b5e483a03dc02d014e00640ec943519aa001c03d814d007901ee05380ad005a02bc00381d90c6200040a0804f00224814903807b241d02be055812480f7434c2049212805b00b40538013015a00048ee8035015d00b605380ad000218d401680130032446c06f807a805b004c000802d23b902be1a791d4815b029c009862d0032446c088807a814f1cc40008223085245ec12b8ed1004619fc310919f0c52469c0e5847f23490216053844f227602147fd40a7a2860214801408fa27e20f47e84073867e384c0f0404f834e11140d481130382013c03980e4810b09a46ed4067806a0154000863480ab019c02a807f8026116c059405580ce004431880b10aa6144c01a91e300fe446c190816123be113c41e841d1fc2224c408805480ff01ac0084067814218c48f3403582c6189c0088013006a1c246f78209051204cc0358d99223500d60098627054e3f82016c0131fc2479c016905702921154043402d8e62004c00f84fb06a90046139802d0446023c008802b815a50d466a802b03020ed49f781dc802300b401a8223010a023c05380af00fe004403382f5093a13da057c6310059029e313802c811f00b4318802d0c4e023c0428009002200b401a8223014a3ffc24e812720090296111943505120292047c02d0446021417a81d9286a335414482090e8e36649408019228d02164318034809f08dc11c818e806b0004016804f002200d4318924907a62d5489c4035805a18c4000804f005a00d407e9249248e00443139241071e0dcc27380ea809f00049258001005a0044318862d2492491419183410f0a139c6ae8804806b00b40ca8222805b00d4016804f01a900b6008802d006a023c0058013010a035c44b837a811f004c2c58085005e046c05940858332218a03ac0a3005d00d60088075005a00d4047825f010a479c88d832302fe264c82b803923d603142be8571014e0362047c035002201d4047802c81330dcc891408f810a0c8c0474085882a007c8f690570bd6446c55091e6806b00b420a801104e6000404c8629015e007c8f685eb01a61624327853d0a4602143cd8471006902be0bb80fe813300b404c91ed0c52004418180ff25ce0ae416291fe81330004069864f0c5214f429180850c020d92047c30325ce012648991e4805b0124016807580024772016c0110026012402782f3011e217401685f901f900b60098001085246d401681e2809f004c00680fc809300440248429002600bc15a82e90642503c041404981aa142c8ef83730686415ca07911a8023004422b80d48023013c000801100ea43c4876825f0c5a012485583e9219501d603a80132196013c31690e480eb088c86580270022067405180990741013e0088001009e43b403a80132196028c0ec9029021a43d4a1a814d19a901d603a8223219501d602784af08b60dfa027c67f01aa013c05780a31eba409c1188075058608ec273864e815f004406a819d18e602ec89d8e03205608c422a80ae809f0034059401fa3be05048f640038462))) (q (ReplayFast.packedGroup 6 0x2a013d3b1015602fc029400f801e004e14e814b016d003e08380010032105400780270c4e0764a1a8cd50c5a036c318800b211a0a24104810100ba07c463b80a52501003e31986270002380c014800b08a2006400780131b6a4822009c0010016007400980091ff9004e228822b0c620bd2007d009107a49ba002c02d000a003c009802f069e03da017c323064202e48f6400f80260d3c03e91d4800b00b401780330026479406a800523aa0c0c97382c500921ecc8f68311001d00be0008415005a004c8f2843726162464023402d806200048ce805b000200b4031800a805b020c01780a300820c84016815500a217c40c48190805b000404f84150166002c0aa80510879009e08c8050804b02dc0a5805e801f007c88d400b859200d40008037001600941a78027243200b400780070c5a18c4011803d243e48848328019023a488a01bc035005a013c1908ac904e6009c31894350512001c005801922aa00f42218045215500d600991dc805b0a9c7fc4027a486481401282a7002647747fc804f12322b22012d23d0017050c1a78373082a030c013802d004a01640058013006a01b403a4035802607dc8dc4025804a00b6000802d23be088c0ec81a9034e027c1448209250e00d490b8d992276380c0c5907e806b00b401091de805b477411181190446028c7ae8cd5286a18b4104828905ce366414b9038804f009c31391dc804f009c313802d0146477a016c0a3004b004c21491aa804701040118223004a475c175917c804b008c11180a300820094016821f230900b611191df09da380c20780428047009402080a3005a477c01a80f700460bfc9b084ed11b60dc488d403580824774016c02d004a028c01a803700723fbc17f93611996404c7e184f111b60dc47e94039806e18b4010921f1c06001c910839d225a48742b080450d76435201bd00b0042485a01ac0a3006a00dc0109206806f00447f840358022009401680351fee10447018fce806b076431680211c0600d489b923b089e100c401888d21b223dc03d81a7247208240784035800e380c010862d082244d41ce9133008a0f64853402d804a028c01680350c5a008431392351c0644c491392371c6e486a01ac041006a00b48ea8df123c500d602080318446033a016c041005a088c7f0402d804a0104051802d1fd6477c7f38fe3000e00dc7e68e3700c100b601280a3005a189c7fa402d805a189c807402d805a03ec316901c805b00b4313901e805b00c471b802d03f6189c7ea403181f6405a016ce1b1c6e0f647df8fc9003224647e340258002010405180251fca3fcc80690150002406c31690190002088c48b8f3d09ae332c7e2402580024824000802123c1008e06591ea80430464111401f80320372008c29d018d003604f80018022009c00680d5000206542854001802200bc009800d000203048f48023004a477c0888021009a007a012c25f0026044401a83730041008e006801300490046214802d0022004c01191a9001624648cd402d80220104191801500470044011801308524682008c02d001a0044010803101e6142c0664011802a0044190806b006b003488d40318062004400680e100d6477c01a80d1003d00d60068023013100c6018829d004100c60768020805b0034012c02323c9008600691d4803f24648f6400d8c5a00060068001006a01040068001006a008400f91d4804300040168111001a007c000803500264752000c00d0c4e000200fc62700190006000801f23e2004c21481e2803f00040108023004a007c009809c803f008c00091ef042610540ce818b2726415c00f80e310424472012c025004600048f78d2723bd0096009802300020272010c623001b00c4012800d0046000401c80e7044600ec3189241248649149248213046208d41c8924b004248f201dc00d004a00049024039801a0004922800d0046000401c92412486492c0a0839d247900e6018800d0072380c0188631001a00049249139094648f201cc631000200e407180c50aa6492424d91388063009400680f90095009600680230002490c006800106064b9c012803f007600c4162929a807f0004920403b86064b9c000839d058a492c0a0923c804b0034012803106064b9c048802300020acc9214031801a008c00092930606246497392870bd61ecc8a84025801a0004922800d004a008c0008303021a4b9c1629084804b008c0009295012a422a006c03b0c62003200bc32900622f7a006c00d002e00fc04884550076088c02a8057122e0d0c1618f3d09ce13cc1ee864f21ba481c012807080af00ec111834f242501564318343058631cc2738e630c9e44ea01fc03b002e088c0068023024e18c4181803f274203bc83c907520fa015c83d403f846211540464017801a008c0338017007e4834905921504260504903843704a900fe01d8067002e00340088223007e0c8402a814100d61e7a02ac0551c0601be89f839d22750156011806b228100fe011803f028200549339251089e20f40279000807f005493b40178076019c111800d0046005c933920d00aa0c8c93a804f200209a40cf893f09ce357467b401780ce003400080170dd200fc9058015073a1e5c0719206807f380c19180170076088c006804f007e01e401c832300de06ea01fc44f027a023a00bc03b00ce) (q (ReplayFast.packedGroup 5 0x43188021053a332c9318ffd2672437c92d8159005d0036000925d000e01f4191891924c9002e00384150c4e18b4035807d0642450c0379140801310dc906400780220034003800900020c0c04592e7264624ec7ae809f228500260008007013e494a003c00d000e189c007925106ae0004926924f060a214417f8f3d0d52004c00a82b90c664374005820d00110056927830511ee3cc479a80ff05d20514189831b051250d47fd8015182e02f200ac6c90386073c0d293f5041217dc00d40138e2a0ac432182f10289003e009800f0646013c01780b5002a4002009c6330016004c0ec9435014633547ae82890412366400b90368027002c05a9001042600541bb8311003e3f42007d2770426062c051907c801b189c905920d001a18c4354830305f6344497686330002484c904800b09da060c664802320c50036000809f241d001e0038627241a4844000920b24120c0c17d92e725da01dc1138631242618cc005809b09da0ab466481c103b23fb2003c007001a18cc00787d506e64502007c00b06064b9c17f87d50f6609a47e881d9014612da006c0070c4e493c928800d24a61aa431983031a22002c0c18009a0de01ac13240078c5a00043138631000e4934927925724aa09fc86e400781164c8c18192e71eba24ec89d91412286028c1599036800700143138005005a003c00386330016004c006802509da13bc01380030c6207ba001c019005218cc0058ccb0c62484c0048002804f18c493d4025800a001c0068633001600940cf9268804b00b4002800f000e00640148633001608c422a941110f64eac03240198c66002c009862701460cf400488f109da0d5a003c001005a001400786330016004c00c81d9000e50d466a809f0c620a241048119004a366401380170052028c1204027a4a63d748a140258016008c9079213005208741064019805a001400c8fed2762041c665829d0762009200cc02d001e3fec0028633002600640518028803300040058027201218c400c90071fa213b419086470039009e00083230102007604f9002802700049268001003a0eb4318802724c2498c9328013227a03ec193925b00d2025a009c013003b0004018801d1ff900c60009209286a33547ae82890412366489e401d8002482400482f3003a499400c8ddb2279003e002802d00620004007913d00660dcc90440338002003c89e8631004e498c93284a30c5a497a018c0050c4e00b400286330c62003c018841500160dcc89f914709da00cc00380a5215201ec01e4033833e3f42018c631001e4f1c08383b10062008414e8ccb00bd00c689592130ac2316c276802f8c66) (ReplayFast.packedGroup 2 0x2148005005a000c1a78001001a001c9068009151e246490a40018c4e0044005800d000e00bc00080d505f64bb417f800f08ae13bc1ec8cc90039004600582730055002e00881d9001612da008c01105fe09a40174011800e024c0649008801f09a47ff400d8002003c0069208801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40354 : (runProg 6 (evenMask 217) (s40354,get4 s40354 0) p40354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h6 h9 h21 h34 h50 h51 h53 h57 h66 h67 h70 h74 h85 h98 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s40354 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3432,(R (R Z6843 u34 34) u98 98),(R u1 Z7 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4511,Z7628,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1853,Z5203,Z1853,Z1853⟩,⟨(R u112 Z2472 112),Z5856,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3651,Z7138,(R Z351 u67 67)⟩,⟨(R Z1301 u81 81),Z4767,(R (R Z7768 u34 34) u98 98),(R Z1301 u81 81)⟩,⟨Z2028,Z5333,Z2028,Z2028⟩,⟨Z2795,(R (R Z6255 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z593 74),Z3820,Z7398,(R u74 Z593 74)⟩,⟨(R u96 Z1445 96),Z4926,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2218,Z5533,Z2218,Z2218⟩,⟨(R u115 Z3033 115),Z6444,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z775,Z4091,Z7494,Z775⟩,⟨(R u32 Z1582 32),Z5100,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2334,Z5702,Z2334,Z2334⟩,⟨Z3210,Z6616,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z161,Z3462,Z7054,Z161⟩,⟨(R (R Z1145 u70 70) u85 85),Z4579,Z7703,(R (R Z1145 u70 70) u85 85)⟩,⟨Z1901,Z5242,Z1901,Z1901⟩,⟨(R u115 (R u113 Z2602 113) 115),Z5970,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨Z404,Z3680,Z7172,Z404⟩,⟨(R u74 Z1343 74),Z4799,Z7799,(R u74 Z1343 74)⟩,⟨(R u112 Z2065 112),Z5374,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u115 Z2832 115),Z6292,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z646,Z3854,Z7417,Z646⟩,⟨(R u21 Z1483 21),Z4996,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2239,Z5560,Z2239,Z2239⟩,⟨Z3080,Z6524,Z3080,Z3080⟩⟩,⟨⟨Z920,Z4211,(R (R Z7526 u34 34) u98 98),Z920⟩,⟨(R u32 Z1632 32),Z5132,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),Z5739,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3255,Z6676,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3512,Z7082,(R u6 Z259 6)⟩,⟨(R Z1197 u85 85),Z4679,(R (R Z7735 u34 34) u98 98),(R Z1197 u85 85)⟩,⟨(R (R Z1973 u70 70) u98 98),Z5267,(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6108,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z497 74),Z3715,Z7314,(R u74 Z497 74)⟩,⟨Z1381,Z4843,Z1381,Z1381⟩,⟨Z2122,Z5407,Z2122,Z2122⟩,⟨Z2888,Z6334,Z2888,Z2888⟩⟩,⟨⟨Z670,Z3872,(R (R Z7448 u34 34) u98 98),Z670⟩,⟨(R Z1518 u85 85),Z5052,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2274 112),Z5581,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6548 u34 34) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4303,Z7545,(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1651 96),Z5151,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,Z5764,Z2401,Z2401⟩,⟨Z3319,(R (R Z6769 u34 34) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z320,Z3564,Z7106,Z320⟩,⟨(R u96 Z1232 96),Z4744,(R (R Z7751 u34 34) u98 98),(R u96 Z1232 96)⟩,⟨Z2003,Z5294,Z2003,Z2003⟩,⟨Z2750,Z6146,Z2750,Z2750⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3764,(R (R Z7356 u34 34) u98 98),(R (R Z538 u3 3) u9 9)⟩,⟨Z1409,Z4881,Z1409,Z1409⟩,⟨(R u74 Z2172 74),Z5473,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6409 u34 34) u98 98),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z746,Z3979,Z7472,Z746⟩,⟨(R u96 Z1557 96),Z5070,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,Z5662,Z2313,Z2313⟩,⟨Z3176,Z6576,Z3176,Z3176⟩⟩,⟨⟨Z1023,Z4387,(R (R Z7590 u34 34) u98 98),Z1023⟩,⟨(R (R Z1791 u3 3) u51 51),Z5179,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2433 112),Z5815,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3352,(R (R Z6808 u34 34) u98 98),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3437,(R (R Z6847 u34 34) u98 98),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1095,Z4527,(R (R Z7690 u34 34) u98 98),Z1095⟩,⟨(R Z1865 u98 98),Z5211,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2476 112),Z5862,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u6 Z357 6),Z3658,Z7143,(R u6 Z357 6)⟩,⟨Z1307,Z4772,Z7774,Z1307⟩,⟨(R u48 Z2035 48),Z5338,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6264,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z605 74),Z3825,Z7403,(R u74 Z605 74)⟩,⟨(R u96 Z1452 96),Z4932,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,Z5538,Z2226,Z2226⟩,⟨(R u115 Z3043 115),(R (R Z6494 u34 34) u98 98),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4131,(R (R Z7512 u34 34) u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z5107,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2338,Z5707,Z2338,Z2338⟩,⟨Z3225,Z6632,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z186,Z3488,Z7059,Z186⟩,⟨(R u21 Z1149 21),Z4607,Z7708,(R u21 Z1149 21)⟩,⟨(R Z1919 u97 97),Z5250,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z5990 u34 34) u98 98),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3686,(R (R Z7297 u34 34) u98 98),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u74 Z1353 74),Z4812,Z7804,(R u74 Z1353 74)⟩,⟨(R u112 Z2073 112),Z5389,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2841,Z6308,Z2841,Z2841⟩⟩,⟨⟨Z654,Z3858,Z7422,Z654⟩,⟨Z1498,Z5008,Z1498,Z1498⟩,⟨(R u48 Z2243 48),Z5564,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3100,(R (R Z6533 u34 34) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4227,(R (R Z7530 u34 34) u98 98),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1638 32),Z5137,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2362 48),Z5743,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3262,Z6688,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3519,Z7087,(R u6 Z263 6)⟩,⟨Z1201,Z4707,(R (R Z7739 u34 34) u98 98),Z1201⟩,⟨Z1977,Z5272,Z1977,Z1977⟩,⟨(R u115 Z2661 115),Z6118,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3724,Z7321,(R u74 (R Z506 u66 66) 74)⟩,⟨Z1389,Z4853,Z1389,Z1389⟩,⟨(R (R Z2134 u97 97) u121 121),Z5420,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z2946,Z6346,Z2946,Z2946⟩⟩,⟨⟨(R Z694 u10 10),Z3876,(R (R Z7452 u34 34) u98 98),(R Z694 u10 10)⟩,⟨(R u32 Z1522 32),Z5058,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z5586,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z6554 u34 34) u98 98),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z993,Z4327,Z7551,Z993⟩,⟨(R u96 Z1655 96),Z5160,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z5770,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3323,Z6778,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z328,Z3613,Z7124,Z328⟩,⟨(R u96 Z1241 96),Z4752,(R (R Z7755 u34 34) u98 98),(R u96 Z1241 96)⟩,⟨Z2010,Z5301,Z2010,Z2010⟩,⟨(R (R Z2757 u50 50) u53 53),Z6156,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z548,Z3771,(R (R Z7360 u34 34) u98 98),Z548⟩,⟨(R u32 Z1414 32),Z4899,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2191,Z5487,Z2191,Z2191⟩,⟨Z2999,Z6414,Z2999,Z2999⟩⟩,⟨⟨Z761,Z3999,Z7476,Z761⟩,⟨(R u96 Z1561 96),Z5077,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2317,Z5670,Z2317,Z2317⟩,⟨Z3182,Z6586,Z3182,Z3182⟩⟩,⟨⟨Z1029,Z4403,(R (R Z7594 u34 34) u98 98),Z1029⟩,⟨(R u115 Z1808 115),Z5184,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2437 112),Z5825,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3385,Z6814,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3446,Z6852,Z152⟩,⟨(R u21 (R u6 Z1103 6) 21),Z4543,(R (R Z7694 u34 34) u98 98),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z1869,Z5224,Z1869,Z1869⟩,⟨(R u112 Z2480 112),Z5872,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z378,Z3665,Z7150,Z378⟩,⟨(R Z1330 u10 10),Z4779,Z7783,(R Z1330 u10 10)⟩,⟨(R u48 Z2044 48),Z5356,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u115 Z2818 115),Z6274,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z621,Z3829,Z7407,Z621⟩,⟨Z1466,Z4942,Z1466,Z1466⟩,⟨Z2230,Z5543,Z2230,Z2230⟩,⟨Z3052,Z6502,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4159,Z7516,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),Z5111,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,Z5720,Z2342,Z2342⟩,⟨Z3235,Z6650,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3496,Z7068,(R (R Z190 u66 66) u67 67)⟩,⟨(R u21 Z1164 21),Z4631,Z7714,(R u21 Z1164 21)⟩,⟨Z1924,Z5258,Z1924,Z1924⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6008,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨(R u65 Z447 65),Z3703,Z7303,(R u65 Z447 65)⟩,⟨Z1364,Z4818,Z7817,Z1364⟩,⟨Z2084,Z5395,Z2084,Z2084⟩,⟨Z2865,Z6314,Z2865,Z2865⟩⟩,⟨⟨Z660,Z3862,Z7438,Z660⟩,⟨Z1505,Z5017,Z1505,Z1505⟩,⟨(R u48 Z2253 48),Z5570,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,(R (R Z6537 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4243,Z7534,(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1643 96),Z5142,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z5747,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6698,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3525,Z7093,(R u6 Z267 6)⟩,⟨(R u32 Z1210 32),Z4727,(R (R Z7743 u34 34) u98 98),(R u32 Z1210 32)⟩,⟨Z1990,Z5280,Z1990,Z1990⟩,⟨Z2671,(R (R Z6130 u34 34) u98 98),Z2671,Z2671⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3741,Z7330,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1399,Z4862,Z1399,Z1399⟩,⟨(R Z2157 u34 34),Z5427,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2965,(R (R Z6361 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z724,Z3880,Z7457,Z724⟩,⟨(R u32 Z1533 32),Z5062,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2292,Z5649,Z2292,Z2292⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z6562 u34 34) u98 98),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z1014,Z4351,Z7563,Z1014⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5167,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2409 48),Z5784,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3327,(R (R Z6783 u34 34) u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z336,Z3617,(R (R Z7130 u34 34) u98 98),Z336⟩,⟨(R u96 Z1247 96),Z4758,(R (R Z7759 u34 34) u98 98),(R u96 Z1247 96)⟩,⟨Z2017,Z5305,Z2017,Z2017⟩,⟨Z2776,Z6168,Z2776,Z2776⟩⟩,⟨⟨(R Z560 u67 67),Z3794,Z7366,(R Z560 u67 67)⟩,⟨(R u32 Z1424 32),Z4906,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,Z5508,Z2205,Z2205⟩,⟨Z3018,Z6422,Z3018,Z3018⟩⟩,⟨⟨Z766,Z4027,Z7482,Z766⟩,⟨(R u32 Z1574 32),Z5082,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2326,Z5685,Z2326,Z2326⟩,⟨Z3191,Z6598,Z3191,Z3191⟩⟩,⟨⟨Z1036,Z4419,Z7601,Z1036⟩,⟨Z1826,Z5189,Z1826,Z1826⟩,⟨(R u48 Z2460 48),Z5836,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3394,Z6831,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3452,Z6865,Z157⟩,⟨Z1139,Z4563,Z7698,Z1139⟩,⟨(R (R Z1894 u5 5) u53 53),Z5230,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨(R u112 Z2484 112),Z5943,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z398,Z3672,Z7157,Z398⟩,⟨Z1338,Z4791,Z7792,Z1338⟩,⟨(R u48 Z2050 48),Z5361,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2822,Z6284,Z2822,Z2822⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3842,Z7412,(R (R Z639 u5 5) u9 9)⟩,⟨Z1476,Z4957,Z1476,Z1476⟩,⟨Z2235,Z5548,Z2235,Z2235⟩,⟨Z3067,Z6512,Z3067,Z3067⟩⟩,⟨⟨Z897,Z4191,(R (R Z7522 u34 34) u98 98),Z897⟩,⟨(R u32 Z1628 32),Z5122,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2348,Z5730,Z2348,Z2348⟩,⟨Z3250,Z6664,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3503,Z7073,(R u65 Z233 65)⟩,⟨Z1191,Z4647,Z7725,Z1191⟩,⟨(R Z1945 u34 34),Z5263,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2645,Z6022,Z2645,Z2645⟩⟩,⟨⟨(R u74 Z488 74),Z3708,Z7309,(R u74 Z488 74)⟩,⟨Z1376,Z4824,Z7851,Z1376⟩,⟨(R (R Z2108 u9 9) u57 57),Z5401,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2870,Z6324,Z2870,Z2870⟩⟩,⟨⟨Z666,Z3868,(R (R Z7444 u34 34) u98 98),Z666⟩,⟨(R Z1514 u85 85),Z5036,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2260 48),Z5575,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3121,(R (R Z6542 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z967,Z4271,Z7538,Z967⟩,⟨(R u96 Z1647 96),Z5146,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z5752,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6712,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z300,Z3557,Z7098,Z300⟩,⟨(R u32 Z1218 32),Z4739,(R (R Z7747 u34 34) u98 98),(R u32 Z1218 32)⟩,⟨Z1999,Z5290,Z1999,Z1999⟩,⟨(R Z2680 u114 114),Z6138,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z522,Z3760,Z7351,Z522⟩,⟨Z1405,Z4868,Z1405,Z1405⟩,⟨Z2165,Z5453,Z2165,Z2165⟩,⟨Z2985,Z6392,Z2985,Z2985⟩⟩,⟨⟨Z738,Z3884,Z7468,Z738⟩,⟨(R u96 Z1547 96),Z5066,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2308,Z5658,Z2308,Z2308⟩,⟨Z3166,(R (R Z6567 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z1018,Z4367,Z7580,Z1018⟩,⟨Z1770,Z5173,Z1770,Z1770⟩,⟨(R u112 Z2429 112),Z5794,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3335,(R (R Z6796 u34 34) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z346,Z3644,(R (R Z7134 u34 34) u98 98),Z346⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4763,(R (R Z7763 u34 34) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2024,Z5312,Z2024,Z2024⟩,⟨(R (R Z2783 u114 114) u117 117),Z6244,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z565,Z3811,Z7375,Z565⟩,⟨(R u32 Z1431 32),Z4914,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2212,Z5528,Z2212,Z2212⟩,⟨(R (R Z3025 u51 51) u57 57),Z6434,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z771,Z4047,Z7490,Z771⟩,⟨(R u32 Z1578 32),Z5088,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,Z5694,Z2330,Z2330⟩,⟨Z3202,Z6606,Z3202,Z3202⟩⟩,⟨⟨Z1040,Z4487,Z7610,Z1040⟩,⟨(R Z1841 u34 34),Z5198,(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u48 Z2466 48),Z5842,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3424,(R (R Z6839 u34 34) u98 98),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z3433,(R (R Z6844 u34 34) u98 98),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4515,Z7629,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1854,Z5204,Z1854,Z1854⟩,⟨(R u112 Z2473 112),Z5857,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3652,Z7139,(R Z352 u67 67)⟩,⟨(R (R Z1304 u81 81) u121 121),Z4768,Z7769,(R (R Z1304 u81 81) u121 121)⟩,⟨Z2029,Z5334,Z2029,Z2029⟩,⟨Z2796,Z6258,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z594 74),Z3821,Z7400,(R u74 Z594 74)⟩,⟨(R u96 Z1446 96),Z4927,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,Z5534,Z2219,Z2219⟩,⟨(R u115 Z3034 115),Z6446,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z777,Z4111,Z7497,Z777⟩,⟨(R u96 Z1599 96),Z5101,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2335,Z5703,Z2335,Z2335⟩,⟨Z3211,Z6622,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3463,Z7055,(R Z163 u3 3)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4583,Z7704,(R (R Z1146 u70 70) u85 85)⟩,⟨Z1906,Z5247,Z1906,Z1906⟩,⟨(R u115 (R u113 Z2603 113) 115),Z5978,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨(R Z405 u70 70),Z3682,Z7293,(R Z405 u70 70)⟩,⟨(R u74 Z1347 74),Z4802,Z7800,(R u74 Z1347 74)⟩,⟨(R u112 Z2067 112),Z5376,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2833,Z6296,Z2833,Z2833⟩⟩,⟨⟨Z650,Z3855,Z7418,Z650⟩,⟨(R u21 Z1484 21),Z5000,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2240,Z5561,Z2240,Z2240⟩,⟨Z3081,Z6526,Z3081,Z3081⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4215,(R (R Z7527 u34 34) u98 98),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1633 32),Z5133,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),Z5740,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3258,Z6680,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3514,Z7084,(R u6 Z260 6)⟩,⟨(R Z1198 u85 85),Z4691,(R (R Z7736 u34 34) u98 98),(R Z1198 u85 85)⟩,⟨(R Z1974 u70 70),Z5269,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6110,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z498 74),Z3716,Z7316,(R u74 Z498 74)⟩,⟨Z1383,Z4847,Z1383,Z1383⟩,⟨(R (R Z2130 u97 97) u121 121),Z5413,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2890,Z6336,Z2890,Z2890⟩⟩,⟨⟨Z671,Z3873,(R (R Z7449 u34 34) u98 98),Z671⟩,⟨Z1519,Z5053,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z5582,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3134,(R (R Z6549 u34 34) u98 98),Z3134,Z3134⟩⟩,⟨⟨Z989,Z4307,Z7546,Z989⟩,⟨(R u96 Z1652 96),Z5152,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z5766,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3320,Z6770,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3566,(R (R Z7118 u34 34) u98 98),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z4745,(R (R Z7752 u34 34) u98 98),(R u96 Z1235 96)⟩,⟨Z2004,Z5296,Z2004,Z2004⟩,⟨Z2754,Z6148,Z2754,Z2754⟩⟩,⟨⟨Z541,Z3765,(R (R Z7357 u34 34) u98 98),Z541⟩,⟨Z1410,Z4885,Z1410,Z1410⟩,⟨(R u74 Z2178 74),Z5476,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6410 u34 34) u98 98),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z747,Z3983,Z7473,Z747⟩,⟨(R u96 Z1558 96),Z5071,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,Z5666,Z2314,Z2314⟩,⟨Z3179,Z6580,Z3179,Z3179⟩⟩,⟨⟨Z1025,Z4391,(R (R Z7591 u34 34) u98 98),Z1025⟩,⟨Z1796,Z5181,Z1796,Z1796⟩,⟨(R u112 Z2434 112),Z5816,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3375,Z6809,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3439,Z6848,(R u1 Z38 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4531,(R (R Z7691 u34 34) u98 98),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R Z1866 u98 98),Z5213,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2477 112),Z5865,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u6 Z365 6),Z3660,Z7144,(R u6 Z365 6)⟩,⟨Z1311,Z4773,Z7776,Z1311⟩,⟨(R u48 Z2038 48),Z5339,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6268,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z606 74),Z3826,Z7404,(R u74 Z606 74)⟩,⟨(R u96 Z1456 96),Z4935,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2227,Z5539,Z2227,Z2227⟩,⟨Z3044,(R (R Z6495 u34 34) u98 98),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4135,Z7513,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),Z5108,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2339,Z5709,Z2339,Z2339⟩,⟨Z3228,Z6636,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z187,Z3489,Z7060,Z187⟩,⟨Z1155,Z4615,Z7710,Z1155⟩,⟨(R (R Z1920 u97 97) u117 117),Z5252,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2613 113) 115),(R (R Z5991 u34 34) u98 98),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3688,Z7298,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1355,Z4815,Z7806,Z1355⟩,⟨(R u112 Z2074 112),Z5390,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2843,(R (R Z6309 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨Z657,Z3859,(R (R Z7434 u34 34) u98 98),Z657⟩,⟨Z1499,Z5013,Z1499,Z1499⟩,⟨(R u48 Z2247 48),Z5565,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,(R (R Z6534 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4231,Z7531,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1639 32),Z5138,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2364 48),Z5744,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,Z6692,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u6 Z264 6),Z3521,Z7088,(R u6 Z264 6)⟩,⟨(R u32 Z1203 32),Z4711,(R (R Z7740 u34 34) u98 98),(R u32 Z1203 32)⟩,⟨Z1984,Z5273,Z1984,Z1984⟩,⟨(R u115 Z2662 115),Z6120,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3733,(R (R Z7322 u34 34) u98 98),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1394,Z4854,Z1394,Z1394⟩,⟨(R (R Z2135 u97 97) u121 121),Z5422,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z2958,Z6348,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z703 74),Z3877,Z7454,(R u74 Z703 74)⟩,⟨(R u32 Z1523 32),Z5059,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z5597,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z6556 u34 34) u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z996,Z4331,Z7553,Z996⟩,⟨(R u96 Z1656 96),Z5164,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),Z5772,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3324,Z6779,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z329,Z3614,Z7126,Z329⟩,⟨(R u96 Z1242 96),Z4754,(R (R Z7756 u34 34) u98 98),(R u96 Z1242 96)⟩,⟨Z2014,Z5302,Z2014,Z2014⟩,⟨(R (R Z2759 u50 50) u53 53),Z6160,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z554,Z3773,(R (R Z7361 u34 34) u98 98),Z554⟩,⟨(R u32 Z1418 32),Z4900,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2200,Z5488,Z2200,Z2200⟩,⟨Z3005,Z6416,Z3005,Z3005⟩⟩,⟨⟨Z762,Z4007,Z7477,Z762⟩,⟨Z1570,Z5078,Z1570,Z1570⟩,⟨Z2318,Z5671,Z2318,Z2318⟩,⟨Z3184,Z6588,Z3184,Z3184⟩⟩,⟨⟨Z1030,Z4407,(R (R Z7595 u34 34) u98 98),Z1030⟩,⟨(R (R Z1813 u67 67) u97 97),Z5185,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2456 48),Z5827,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3388,Z6816,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3447,Z6854,Z153⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4547,(R (R Z7695 u34 34) u98 98),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R Z1870 u98 98),Z5225,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u112 Z2481 112),Z5883,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z385,Z3666,Z7151,Z385⟩,⟨(R Z1333 u10 10),Z4782,Z7787,(R Z1333 u10 10)⟩,⟨(R u48 Z2045 48),Z5357,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u115 Z2819 115),Z6278,(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z622,Z3830,Z7408,Z622⟩,⟨(R u21 Z1471 21),Z4948,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2231,Z5544,Z2231,Z2231⟩,⟨Z3054,Z6504,Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4171,Z7518,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),Z5113,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2343,Z5723,Z2343,Z2343⟩,⟨Z3236,Z6652,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3498,Z7069,(R (R Z191 u66 66) u67 67)⟩,⟨Z1167,Z4635,Z7717,Z1167⟩,⟨(R u6 Z1928 6),Z5259,(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6014,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨(R u65 Z449 65),Z3704,Z7305,(R u65 Z449 65)⟩,⟨Z1371,Z4820,Z7819,Z1371⟩,⟨(R Z2104 u57 57),Z5396,(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨Z2866,Z6316,Z2866,Z2866⟩⟩,⟨⟨Z663,Z3863,Z7439,Z663⟩,⟨Z1508,Z5019,Z1508,Z1508⟩,⟨(R u48 Z2254 48),Z5571,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3108,(R (R Z6538 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4251,Z7535,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1644 96),Z5143,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z5748,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6700,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u6 (R Z268 u5 5) 6),Z3536,Z7094,(R u6 (R Z268 u5 5) 6)⟩,⟨(R u32 Z1212 32),Z4731,(R (R Z7744 u34 34) u98 98),(R u32 Z1212 32)⟩,⟨Z1993,Z5286,Z1993,Z1993⟩,⟨Z2672,(R (R Z6132 u34 34) u98 98),Z2672,Z2672⟩⟩,⟨⟨Z512,Z3756,(R (R Z7343 u34 34) u98 98),Z512⟩,⟨Z1400,Z4863,Z1400,Z1400⟩,⟨(R (R Z2158 u10 10) u34 34),Z5429,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6362 u34 34) u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z735,Z3881,Z7458,Z735⟩,⟨(R u32 Z1534 32),Z5063,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z5653,Z2295,Z2295⟩,⟨Z3158,(R (R Z6564 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z1015,Z4355,Z7566,Z1015⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5168,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2410 48),Z5788,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,Z6784,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z340,Z3618,(R (R Z7131 u34 34) u98 98),Z340⟩,⟨Z1254,Z4760,(R (R Z7760 u34 34) u98 98),Z1254⟩,⟨Z2018,Z5306,Z2018,Z2018⟩,⟨Z2780,Z6234,Z2780,Z2780⟩⟩,⟨⟨(R Z562 u67 67),Z3799,Z7368,(R Z562 u67 67)⟩,⟨(R u32 Z1425 32),Z4909,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,Z5521,Z2209,Z2209⟩,⟨(R (R Z3020 u51 51) u57 57),Z6424,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z767,Z4031,Z7484,Z767⟩,⟨(R u32 Z1575 32),Z5083,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2327,Z5689,Z2327,Z2327⟩,⟨Z3192,Z6600,Z3192,Z3192⟩⟩,⟨⟨Z1037,Z4423,Z7604,Z1037⟩,⟨Z1828,Z5192,Z1828,Z1828⟩,⟨(R u48 Z2461 48),Z5837,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3395,Z6832,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3454,Z6867,Z158⟩,⟨(R (R Z1142 u70 70) u85 85),Z4567,Z7699,(R (R Z1142 u70 70) u85 85)⟩,⟨(R (R Z1896 u5 5) u53 53),Z5231,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨(R u112 Z2485 112),Z5951,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z400 u70 70),Z3674,Z7159,(R Z400 u70 70)⟩,⟨(R u74 Z1339 74),Z4793,Z7793,(R u74 Z1339 74)⟩,⟨(R u112 Z2058 112),Z5362,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2823,Z6286,Z2823,Z2823⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3847,(R (R Z7413 u34 34) u98 98),(R (R Z640 u5 5) u9 9)⟩,⟨(R u21 Z1477 21),Z4971,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2236,Z5549,Z2236,Z2236⟩,⟨Z3075,Z6516,Z3075,Z3075⟩⟩,⟨⟨Z900,Z4195,(R (R Z7523 u34 34) u98 98),Z900⟩,⟨(R u32 Z1629 32),Z5127,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),Z5731,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3251,Z6668,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3505,Z7078,(R u65 Z238 65)⟩,⟨Z1193,Z4659,Z7728,Z1193⟩,⟨Z1953,Z5264,Z1953,Z1953⟩,⟨Z2646,Z6024,Z2646,Z2646⟩⟩,⟨⟨(R u74 Z489 74),Z3710,(R (R Z7310 u34 34) u98 98),(R u74 Z489 74)⟩,⟨Z1378,Z4825,Z1378,Z1378⟩,⟨(R (R Z2109 u9 9) u57 57),Z5402,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2879,Z6325,Z2879,Z2879⟩⟩,⟨⟨Z667,Z3869,(R (R Z7445 u34 34) u98 98),Z667⟩,⟨Z1515,Z5038,Z1515,Z1515⟩,⟨(R u48 Z2261 48),Z5576,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6543 u34 34) u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u115 Z969 115),Z4275,Z7539,(R u115 Z969 115)⟩,⟨(R u96 Z1648 96),Z5147,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z5760,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6738 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z308,Z3559,Z7099,Z308⟩,⟨(R u32 Z1219 32),Z4741,(R (R Z7748 u34 34) u98 98),(R u32 Z1219 32)⟩,⟨Z2000,Z5291,Z2000,Z2000⟩,⟨Z2734,Z6140,Z2734,Z2734⟩⟩,⟨⟨Z531,Z3761,(R (R Z7353 u34 34) u98 98),Z531⟩,⟨Z1406,Z4871,Z1406,Z1406⟩,⟨(R u74 Z2166 74),Z5455,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2988,Z6395,Z2988,Z2988⟩⟩,⟨⟨Z739,Z3885,Z7469,Z739⟩,⟨(R u96 Z1548 96),Z5067,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,Z5659,Z2310,Z2310⟩,⟨Z3167,Z6570,Z3167,Z3167⟩⟩,⟨⟨Z1019,Z4375,Z7581,Z1019⟩,⟨(R Z1786 u51 51),Z5174,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2430 112),Z5801,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3337,Z6797,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3645,(R (R Z7135 u34 34) u98 98),(R Z347 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4764,(R (R Z7764 u34 34) u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2025,Z5328,Z2025,Z2025⟩,⟨(R (R Z2785 u114 114) u117 117),Z6250,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R Z588 u10 10),Z3813,Z7377,(R Z588 u10 10)⟩,⟨(R u32 Z1432 32),Z4916,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2214,Z5529,Z2214,Z2214⟩,⟨(R u115 Z3030 115),Z6436,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z772,Z4055,(R (R Z7491 u34 34) u98 98),Z772⟩,⟨(R u32 Z1579 32),Z5091,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2331,Z5695,Z2331,Z2331⟩,⟨Z3206,Z6608,Z3206,Z3206⟩⟩,⟨⟨Z1041,Z4499,Z7611,Z1041⟩,⟨Z1843,Z5200,Z1843,Z1843⟩,⟨(R u48 Z2468 48),Z5848,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3427,(R (R Z6840 u34 34) u98 98),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R (R Z6845 u34 34) u98 98),(R u65 Z28 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4519,(R (R Z7688 u34 34) u98 98),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1863,Z5206,Z1863,Z1863⟩,⟨(R u112 Z2474 112),Z5858,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z353,Z3654,Z7140,Z353⟩,⟨(R (R Z1305 u81 81) u121 121),Z4769,Z7770,(R (R Z1305 u81 81) u121 121)⟩,⟨Z2030,Z5336,Z2030,Z2030⟩,⟨Z2797,Z6260,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z595 74),Z3823,(R (R Z7401 u34 34) u98 98),(R u74 Z595 74)⟩,⟨(R u96 Z1450 96),Z4929,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,Z5536,Z2223,Z2223⟩,⟨Z3035,Z6448,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4119,Z7499,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),Z5104,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2336,Z5704,Z2336,Z2336⟩,⟨Z3222,Z6624,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z184,Z3465,Z7057,Z184⟩,⟨(R Z1147 u70 70),Z4587,Z7705,(R Z1147 u70 70)⟩,⟨Z1912,Z5248,Z1912,Z1912⟩,⟨(R u115 (R u113 Z2604 113) 115),Z5986,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3683,Z7294,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1350 74),Z4804,Z7801,(R u74 Z1350 74)⟩,⟨(R u112 Z2070 112),Z5378,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2837 u117 117),Z6298,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z652,Z3856,Z7419,Z652⟩,⟨Z1485,Z5001,Z1485,Z1485⟩,⟨Z2241,Z5562,Z2241,Z2241⟩,⟨Z3092,Z6528,Z3092,Z3092⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4219,(R (R Z7528 u34 34) u98 98),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1635 32),Z5134,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2360 48),Z5741,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3260,Z6684,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3515,(R (R Z7085 u34 34) u98 98),(R u6 Z261 6)⟩,⟨Z1199,Z4695,(R (R Z7737 u34 34) u98 98),Z1199⟩,⟨(R (R Z1975 u70 70) u98 98),Z5270,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6112,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z501 74),Z3719,Z7318,(R u74 Z501 74)⟩,⟨Z1385,Z4848,Z1385,Z1385⟩,⟨(R Z2131 u97 97),Z5414,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2891,Z6340,Z2891,Z2891⟩⟩,⟨⟨(R u6 Z679 6),Z3874,(R (R Z7450 u34 34) u98 98),(R u6 Z679 6)⟩,⟨(R u32 Z1520 32),Z5056,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z5583,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,(R (R Z6550 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z990,Z4311,Z7548,Z990⟩,⟨(R u96 Z1653 96),Z5153,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),Z5767,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3321,Z6772,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3572,Z7119,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z4749,(R (R Z7753 u34 34) u98 98),(R u96 Z1236 96)⟩,⟨Z2006,Z5298,Z2006,Z2006⟩,⟨(R (R Z2755 u50 50) u53 53),Z6152,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z544,Z3767,(R (R Z7358 u34 34) u98 98),Z544⟩,⟨Z1411,Z4887,Z1411,Z1411⟩,⟨(R Z2183 u98 98),Z5480,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6411 u34 34) u98 98),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z748,Z3991,Z7474,Z748⟩,⟨(R u96 Z1559 96),Z5072,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z5668,Z2315,Z2315⟩,⟨Z3180,Z6582,Z3180,Z3180⟩⟩,⟨⟨Z1027,Z4395,(R (R Z7592 u34 34) u98 98),Z1027⟩,⟨(R u115 Z1797 115),Z5182,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2435 112),Z5819,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3378,Z6811,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3443,Z6849,(R u6 (R u1 Z41 1) 6)⟩,⟨(R u21 (R u6 Z1101 6) 21),Z4535,(R (R Z7692 u34 34) u98 98),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R Z1867 u98 98),Z5217,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u112 Z2478 112),Z5870,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u6 Z366 6),Z3661,Z7146,(R u6 Z366 6)⟩,⟨Z1314,Z4774,Z7778,Z1314⟩,⟨(R u48 Z2039 48),Z5352,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6270,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z616,Z3827,Z7405,Z616⟩,⟨(R u96 Z1457 96),Z4936,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2228,Z5540,Z2228,Z2228⟩,⟨(R u115 Z3045 115),Z6498,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4147,Z7514,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),Z5109,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2340,Z5712,Z2340,Z2340⟩,⟨Z3233,Z6640,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3491,Z7066,(R (R Z188 u66 66) u67 67)⟩,⟨(R u21 Z1160 21),Z4619,Z7711,(R u21 Z1160 21)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5253,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z5994,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨(R u65 Z443 65),Z3699,Z7300,(R u65 Z443 65)⟩,⟨Z1360,Z4816,Z7813,Z1360⟩,⟨(R u112 Z2076 112),Z5391,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2846,(R (R Z6310 u34 34) u98 98),Z2846,Z2846⟩⟩,⟨⟨Z658,Z3860,Z7435,Z658⟩,⟨Z1502,Z5014,Z1502,Z1502⟩,⟨(R u48 Z2248 48),Z5566,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,(R (R Z6535 u34 34) u98 98),Z3103,Z3103⟩⟩,⟨⟨Z936,Z4235,Z7532,Z936⟩,⟨(R u32 Z1640 32),Z5139,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2375 112),Z5745,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6694,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u6 Z265 6),Z3522,Z7089,(R u6 Z265 6)⟩,⟨(R u32 Z1206 32),Z4715,(R (R Z7741 u34 34) u98 98),(R u32 Z1206 32)⟩,⟨Z1988,Z5275,Z1988,Z1988⟩,⟨(R u115 Z2663 115),Z6126,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3735,Z7325,(R u74 (R Z509 u66 66) 74)⟩,⟨Z1397,Z4860,Z1397,Z1397⟩,⟨Z2136,Z5423,Z2136,Z2136⟩,⟨Z2959,Z6352,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z704 74),Z3878,Z7455,(R u74 Z704 74)⟩,⟨(R u32 Z1531 32),Z5060,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z5603,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3155 u117 117),(R (R Z6558 u34 34) u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z999,Z4335,Z7555,Z999⟩,⟨(R u96 Z1657 96),Z5165,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z5775,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3325,Z6780,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z330,Z3615,(R (R Z7128 u34 34) u98 98),Z330⟩,⟨(R u96 Z1244 96),Z4756,(R (R Z7757 u34 34) u98 98),(R u96 Z1244 96)⟩,⟨Z2015,Z5303,Z2015,Z2015⟩,⟨Z2774,Z6162,Z2774,Z2774⟩⟩,⟨⟨Z557,Z3774,Z7362,Z557⟩,⟨(R u32 Z1419 32),Z4903,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,Z5501,Z2203,Z2203⟩,⟨Z3006,Z6418,Z3006,Z3006⟩⟩,⟨⟨Z764,Z4011,Z7478,Z764⟩,⟨Z1572,Z5080,Z1572,Z1572⟩,⟨Z2319,Z5679,Z2319,Z2319⟩,⟨Z3189,Z6594,Z3189,Z3189⟩⟩,⟨⟨Z1031,Z4411,(R (R Z7596 u34 34) u98 98),Z1031⟩,⟨Z1818,Z5186,Z1818,Z1818⟩,⟨(R u48 Z2457 48),Z5833,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3390,(R (R Z6829 u34 34) u98 98),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3449,Z6856,Z154⟩,⟨(R u6 Z1114 6),Z4551,(R (R Z7696 u34 34) u98 98),(R u6 Z1114 6)⟩,⟨Z1871,Z5227,Z1871,Z1871⟩,⟨(R u112 Z2482 112),(R (R Z5915 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z386,Z3668,Z7152,Z386⟩,⟨Z1335,Z4787,Z7790,Z1335⟩,⟨(R u48 Z2047 48),Z5359,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u115 Z2820 115),Z6280,(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨Z628,Z3831,Z7409,Z628⟩,⟨Z1472,Z4950,Z1472,Z1472⟩,⟨Z2232,Z5545,Z2232,Z2232⟩,⟨Z3061,Z6508,Z3061,Z3061⟩⟩,⟨⟨Z883,Z4175,Z7520,Z883⟩,⟨(R u96 Z1608 96),Z5114,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2344,Z5727,Z2344,Z2344⟩,⟨Z3248,Z6656,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3500,Z7071,(R Z192 u67 67)⟩,⟨Z1173,Z4639,Z7719,Z1173⟩,⟨(R u6 Z1933 6),Z5260,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u115 Z2626 115),Z6018,(R u115 Z2626 115),(R u115 Z2626 115)⟩⟩,⟨⟨(R u65 Z450 65),Z3706,Z7306,(R u65 Z450 65)⟩,⟨Z1374,Z4821,Z7821,Z1374⟩,⟨(R Z2105 u9 9),Z5397,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2867,Z6318,Z2867,Z2867⟩⟩,⟨⟨Z664,Z3864,Z7440,Z664⟩,⟨Z1511,Z5029,Z1511,Z1511⟩,⟨(R u48 Z2255 48),Z5573,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3109,(R (R Z6539 u34 34) u98 98),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4255,Z7536,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z5144,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z5749,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6708,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u6 (R Z269 u5 5) 6),Z3553,Z7096,(R u6 (R Z269 u5 5) 6)⟩,⟨(R u32 Z1215 32),Z4733,(R (R Z7745 u34 34) u98 98),(R u32 Z1215 32)⟩,⟨Z1996,Z5287,Z1996,Z1996⟩,⟨Z2673,Z6134,Z2673,Z2673⟩⟩,⟨⟨Z518,Z3758,Z7344,Z518⟩,⟨Z1402,Z4864,Z1402,Z1402⟩,⟨(R Z2159 u10 10),Z5430,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6374,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z736,Z3882,Z7459,Z736⟩,⟨(R u32 Z1535 32),Z5064,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2302,Z5655,Z2302,Z2302⟩,⟨Z3163,(R (R Z6565 u34 34) u98 98),Z3163,Z3163⟩⟩,⟨⟨Z1016,Z4359,(R (R Z7578 u34 34) u98 98),Z1016⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5170,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2411 48),Z5791,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,Z6787,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z341,Z3619,(R (R Z7132 u34 34) u98 98),Z341⟩,⟨Z1255,Z4761,(R (R Z7761 u34 34) u98 98),Z1255⟩,⟨Z2019,Z5308,Z2019,Z2019⟩,⟨(R (R Z2781 u114 114) u117 117),Z6238,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R Z563 u67 67),Z3800,Z7369,(R Z563 u67 67)⟩,⟨(R u32 Z1426 32),Z4910,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2210,Z5524,Z2210,Z2210⟩,⟨(R (R Z3021 u51 51) u57 57),Z6428,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z768,Z4035,Z7485,Z768⟩,⟨(R u32 Z1576 32),Z5086,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2328,Z5691,Z2328,Z2328⟩,⟨Z3193,Z6602,Z3193,Z3193⟩⟩,⟨⟨Z1038,Z4471,Z7605,Z1038⟩,⟨(R Z1839 u34 34),Z5194,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u48 Z2462 48),Z5839,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3397,Z6833,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3456,Z6870,Z159⟩,⟨(R Z1143 u85 85),Z4571,Z7700,(R Z1143 u85 85)⟩,⟨(R (R Z1897 u5 5) u53 53),Z5233,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨(R u112 Z2487 112),Z5958,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z401 u70 70),Z3675,Z7168,(R Z401 u70 70)⟩,⟨(R u74 Z1341 74),Z4795,Z7797,(R u74 Z1341 74)⟩,⟨(R u112 Z2061 112),Z5368,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u115 Z2830 115),Z6288,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3852,Z7414,(R (R Z643 u5 5) u9 9)⟩,⟨(R u21 Z1480 21),Z4992,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2237,Z5557,Z2237,Z2237⟩,⟨Z3077,Z6518,Z3077,Z3077⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4199,(R (R Z7524 u34 34) u98 98),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1630 32),Z5130,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2350 48),Z5733,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3252,Z6670,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3506,Z7080,(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1195 u85 85),Z4663,(R (R Z7733 u34 34) u98 98),(R Z1195 u85 85)⟩,⟨Z1958,Z5265,Z1958,Z1958⟩,⟨Z2647,Z6026,Z2647,Z2647⟩⟩,⟨⟨(R u74 Z491 74),Z3712,Z7311,(R u74 Z491 74)⟩,⟨Z1379,Z4839,Z1379,Z1379⟩,⟨Z2110,Z5404,Z2110,Z2110⟩,⟨Z2882,Z6328,Z2882,Z2882⟩⟩,⟨⟨Z668,Z3870,(R (R Z7446 u34 34) u98 98),Z668⟩,⟨(R Z1516 u85 85),Z5040,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2269 112),Z5577,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6544 u34 34) u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u115 Z971 115),Z4295,Z7542,(R u115 Z971 115)⟩,⟨(R u96 Z1649 96),Z5149,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z5761,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3317,Z6739,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z309,Z3560,Z7103,Z309⟩,⟨(R u32 Z1221 32),Z4742,(R (R Z7749 u34 34) u98 98),(R u32 Z1221 32)⟩,⟨Z2001,Z5292,Z2001,Z2001⟩,⟨Z2748,Z6142,Z2748,Z2748⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3762,(R (R Z7354 u34 34) u98 98),(R (R Z534 u3 3) u9 9)⟩,⟨Z1407,Z4875,Z1407,Z1407⟩,⟨Z2168,Z5459,Z2168,Z2168⟩,⟨Z2991,Z6406,Z2991,Z2991⟩⟩,⟨⟨Z740,Z3886,Z7470,Z740⟩,⟨(R u96 Z1549 96),Z5068,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,Z5660,Z2311,Z2311⟩,⟨Z3168,Z6572,Z3168,Z3168⟩⟩,⟨⟨Z1021,Z4379,(R (R Z7588 u34 34) u98 98),Z1021⟩,⟨(R (R Z1788 u3 3) u51 51),Z5177,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2431 112),Z5807,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3339,Z6799,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3647,(R (R Z7136 u34 34) u98 98),(R Z348 u67 67)⟩,⟨Z1281,Z4765,(R (R Z7765 u34 34) u98 98),Z1281⟩,⟨Z2026,Z5330,Z2026,Z2026⟩,⟨(R Z2786 u114 114),Z6252,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z590,Z3817,Z7379,Z590⟩,⟨(R u96 Z1440 96),Z4917,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2215,Z5530,Z2215,Z2215⟩,⟨Z3031,Z6440,Z3031,Z3031⟩⟩,⟨⟨Z773,Z4067,Z7492,Z773⟩,⟨(R u32 Z1580 32),Z5093,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2332,Z5696,Z2332,Z2332⟩,⟨Z3207,Z6612,Z3207,Z3207⟩⟩,⟨⟨(R u21 Z1044 21),Z4503,Z7616,(R u21 Z1044 21)⟩,⟨(R Z1844 u34 34),Z5201,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u48 Z2469 48),Z5849,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3428,(R (R Z6841 u34 34) u98 98),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3436,(R (R Z6846 u34 34) u98 98),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4523,(R (R Z7689 u34 34) u98 98),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1864,Z5208,Z1864,Z1864⟩,⟨(R u112 Z2475 112),Z5859,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u6 Z354 6),Z3656,Z7141,(R u6 Z354 6)⟩,⟨(R (R Z1306 u81 81) u121 121),Z4770,Z7772,(R (R Z1306 u81 81) u121 121)⟩,⟨(R u48 Z2032 48),Z5337,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2807,Z6262,Z2807,Z2807⟩⟩,⟨⟨Z600,Z3824,Z7402,Z600⟩,⟨(R u96 Z1451 96),Z4930,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2224,Z5537,Z2224,Z2224⟩,⟨(R u115 Z3042 115),(R (R Z6493 u34 34) u98 98),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4123,Z7500,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),Z5106,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2337,Z5706,Z2337,Z2337⟩,⟨Z3223,Z6628,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z185,Z3467,(R (R Z7058 u34 34) u98 98),Z185⟩,⟨Z1148,Z4603,Z7706,Z1148⟩,⟨(R (R Z1918 u97 97) u117 117),Z5249,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R Z5989 u34 34) u98 98),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3684,Z7296,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1352 74),Z4805,Z7802,(R u74 Z1352 74)⟩,⟨(R u112 Z2071 112),Z5380,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,Z6300,Z2840,Z2840⟩⟩,⟨⟨Z653,Z3857,Z7421,Z653⟩,⟨(R u21 Z1486 21),Z5007,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2242,Z5563,Z2242,Z2242⟩,⟨Z3099,Z6532,Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4223,(R (R Z7529 u34 34) u98 98),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5136,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),Z5742,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3261,Z6686,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3517,Z7086,(R u6 Z262 6)⟩,⟨(R Z1200 u85 85),Z4699,(R (R Z7738 u34 34) u98 98),(R Z1200 u85 85)⟩,⟨(R (R Z1976 u70 70) u98 98),Z5271,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨(R u115 Z2659 115),Z6116,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u74 Z504 74),Z3721,Z7319,(R u74 Z504 74)⟩,⟨Z1388,Z4850,Z1388,Z1388⟩,⟨(R (R Z2133 u97 97) u121 121),Z5417,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z2892,Z6344,Z2892,Z2892⟩⟩,⟨⟨(R u6 Z680 6),Z3875,(R (R Z7451 u34 34) u98 98),(R u6 Z680 6)⟩,⟨(R u32 Z1521 32),Z5057,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z5585,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,(R (R Z6552 u34 34) u98 98),Z3147,Z3147⟩⟩,⟨⟨Z992,Z4315,Z7550,Z992⟩,⟨(R u96 Z1654 96),Z5155,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),Z5768,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3322,Z6774,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3575,Z7120,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z4751,(R (R Z7754 u34 34) u98 98),(R u96 Z1238 96)⟩,⟨Z2007,Z5299,Z2007,Z2007⟩,⟨(R (R Z2756 u50 50) u53 53),Z6154,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z545,Z3769,(R (R Z7359 u34 34) u98 98),Z545⟩,⟨Z1412,Z4892,Z1412,Z1412⟩,⟨Z2189,Z5484,Z2189,Z2189⟩,⟨(R Z2998 u114 114),(R (R Z6412 u34 34) u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z749,Z3995,Z7475,Z749⟩,⟨(R u96 Z1560 96),Z5076,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2316,Z5669,Z2316,Z2316⟩,⟨Z3181,Z6584,Z3181,Z3181⟩⟩,⟨⟨Z1028,Z4399,(R (R Z7593 u34 34) u98 98),Z1028⟩,⟨(R u115 Z1799 115),Z5183,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2436 112),Z5824,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3384,Z6812,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3445,Z6850,Z141⟩,⟨(R u21 Z1102 21),Z4539,(R (R Z7693 u34 34) u98 98),(R u21 Z1102 21)⟩,⟨(R Z1868 u98 98),Z5223,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u112 Z2479 112),Z5871,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z372,Z3663,Z7148,Z372⟩,⟨Z1316,Z4775,Z7780,Z1316⟩,⟨(R u48 Z2041 48),Z5353,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6272,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z618,Z3828,Z7406,Z618⟩,⟨(R u96 Z1458 96),Z4940,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2229,Z5541,Z2229,Z2229⟩,⟨(R Z3048 u121 121),Z6500,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4151,Z7515,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z5110,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2341,Z5716,Z2341,Z2341⟩,⟨Z3234,Z6648,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3495,Z7067,(R (R Z189 u66 66) u67 67)⟩,⟨(R u21 Z1161 21),Z4627,Z7712,(R u21 Z1161 21)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5256,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2615 113) 115),Z5998,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨(R u65 Z446 65),Z3701,Z7301,(R u65 Z446 65)⟩,⟨Z1362,Z4817,Z7814,Z1362⟩,⟨Z2083,Z5393,Z2083,Z2083⟩,⟨Z2864,(R (R Z6312 u34 34) u98 98),Z2864,Z2864⟩⟩,⟨⟨Z659,Z3861,Z7437,Z659⟩,⟨Z1504,Z5015,Z1504,Z1504⟩,⟨(R u48 Z2249 48),Z5568,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,(R (R Z6536 u34 34) u98 98),Z3104,Z3104⟩⟩,⟨⟨Z941,Z4239,Z7533,Z941⟩,⟨(R u32 Z1642 32),Z5140,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),Z5746,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6696,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u6 Z266 6),Z3524,Z7091,(R u6 Z266 6)⟩,⟨(R u32 Z1209 32),Z4719,(R (R Z7742 u34 34) u98 98),(R u32 Z1209 32)⟩,⟨Z1989,Z5277,Z1989,Z1989⟩,⟨(R u115 Z2664 115),Z6128,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3737,Z7328,(R u74 (R Z510 u66 66) 74)⟩,⟨Z1398,Z4861,Z1398,Z1398⟩,⟨Z2142,Z5426,Z2142,Z2142⟩,⟨Z2962,Z6359,Z2962,Z2962⟩⟩,⟨⟨(R Z721 u70 70),Z3879,Z7456,(R Z721 u70 70)⟩,⟨(R u32 Z1532 32),Z5061,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z5624,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z6560 u34 34) u98 98),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z1008,Z4339,Z7562,Z1008⟩,⟨(R u96 Z1658 96),Z5166,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z5777,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3326,Z6782,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z335,Z3616,(R (R Z7129 u34 34) u98 98),Z335⟩,⟨(R u96 Z1245 96),Z4757,(R (R Z7758 u34 34) u98 98),(R u96 Z1245 96)⟩,⟨Z2016,Z5304,Z2016,Z2016⟩,⟨Z2775,Z6164,Z2775,Z2775⟩⟩,⟨⟨(R Z559 u67 67),Z3793,Z7363,(R Z559 u67 67)⟩,⟨(R u32 Z1420 32),Z4904,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,Z5505,Z2204,Z2204⟩,⟨Z3009,Z6420,Z3009,Z3009⟩⟩,⟨⟨Z765,Z4019,Z7479,Z765⟩,⟨(R u32 Z1573 32),Z5081,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2321,Z5681,Z2321,Z2321⟩,⟨Z3190,Z6596,Z3190,Z3190⟩⟩,⟨⟨Z1034,Z4415,Z7600,Z1034⟩,⟨Z1824,Z5188,Z1824,Z1824⟩,⟨(R u48 Z2458 48),Z5834,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3392,Z6830,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3451,Z6857,Z155⟩,⟨Z1134,Z4559,Z7697,Z1134⟩,⟨Z1873,Z5229,Z1873,Z1873⟩,⟨(R u112 Z2483 112),Z5930,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z389,Z3670,Z7154,Z389⟩,⟨(R u74 Z1336 74),Z4789,Z7791,(R u74 Z1336 74)⟩,⟨(R u48 Z2048 48),Z5360,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2821,Z6282,Z2821,Z2821⟩⟩,⟨⟨Z634,Z3832,Z7410,Z634⟩,⟨(R u21 Z1474 21),Z4955,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2233,Z5547,Z2233,Z2233⟩,⟨Z3066,Z6510,Z3066,Z3066⟩⟩,⟨⟨Z895,Z4179,Z7521,Z895⟩,⟨Z1624,Z5116,Z1624,Z1624⟩,⟨Z2345,Z5728,Z2345,Z2345⟩,⟨Z3249,Z6660,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3501,(R (R Z7072 u34 34) u98 98),(R u65 Z231 65)⟩,⟨Z1180,Z4643,Z7721,Z1180⟩,⟨(R u6 Z1934 6),Z5262,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2628,Z6020,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z452 65),Z3707,Z7307,(R u65 Z452 65)⟩,⟨Z1375,Z4822,Z7828,Z1375⟩,⟨(R (R Z2107 u9 9) u57 57),Z5399,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2869,Z6320,Z2869,Z2869⟩⟩,⟨⟨Z665,Z3866,Z7442,Z665⟩,⟨(R Z1513 u85 85),Z5032,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2259 48),Z5574,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3115,(R (R Z6541 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4259,Z7537,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5145,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z5751,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6710,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u6 (R Z270 u5 5) 6),Z3555,(R (R Z7097 u34 34) u98 98),(R u6 (R Z270 u5 5) 6)⟩,⟨(R u32 Z1216 32),Z4737,(R (R Z7746 u34 34) u98 98),(R u32 Z1216 32)⟩,⟨Z1998,Z5288,Z1998,Z1998⟩,⟨Z2674,Z6136,Z2674,Z2674⟩⟩,⟨⟨Z519,Z3759,Z7347,Z519⟩,⟨Z1403,Z4866,Z1403,Z1403⟩,⟨(R (R Z2162 u10 10) u34 34),Z5448,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z2984,Z6384,Z2984,Z2984⟩⟩,⟨⟨Z737,Z3883,Z7460,Z737⟩,⟨(R u96 Z1546 96),Z5065,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,Z5657,Z2305,Z2305⟩,⟨Z3165,(R (R Z6566 u34 34) u98 98),Z3165,Z3165⟩⟩,⟨⟨Z1017,Z4363,Z7579,Z1017⟩,⟨Z1765,Z5172,Z1765,Z1765⟩,⟨(R u112 Z2428 112),Z5792,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3333,Z6795,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z342,Z3620,(R (R Z7133 u34 34) u98 98),Z342⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4762,(R (R Z7762 u34 34) u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2021,Z5309,Z2021,Z2021⟩,⟨(R (R Z2782 u114 114) u117 117),Z6242,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R Z564 u67 67),Z3810,Z7370,(R Z564 u67 67)⟩,⟨(R u32 Z1430 32),Z4912,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2211,Z5526,Z2211,Z2211⟩,⟨(R (R Z3023 u51 51) u57 57),Z6432,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z770,Z4043,Z7488,Z770⟩,⟨(R u32 Z1577 32),Z5087,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2329,Z5692,Z2329,Z2329⟩,⟨Z3201,Z6604,Z3201,Z3201⟩⟩,⟨⟨Z1039,Z4475,Z7608,Z1039⟩,⟨(R Z1840 u34 34),Z5197,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u48 Z2465 48),Z5841,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3399,Z6837,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3460,Z6872,Z160⟩,⟨(R (R Z1144 u70 70) u85 85),Z4575,Z7701,(R (R Z1144 u70 70) u85 85)⟩,⟨Z1899,Z5234,Z1899,Z1899⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z5966,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨(R Z403 u70 70),Z3679,Z7169,(R Z403 u70 70)⟩,⟨Z1342,Z4797,Z7798,Z1342⟩,⟨(R u112 Z2064 112),Z5372,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u115 Z2831 115),Z6290,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3853,Z7416,(R (R Z644 u5 5) u9 9)⟩,⟨Z1482,Z4994,Z1482,Z1482⟩,⟨Z2238,Z5558,Z2238,Z2238⟩,⟨Z3078,Z6520,Z3078,Z3078⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4207,(R (R Z7525 u34 34) u98 98),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1631 32),Z5131,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2351 48),Z5738,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3253,Z6672,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3510,Z7081,(R u6 Z258 6)⟩,⟨(R Z1196 u85 85),Z4671,(R (R Z7734 u34 34) u98 98),(R Z1196 u85 85)⟩,⟨(R (R Z1972 u70 70) u98 98),Z5266,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2648,Z6106,Z2648,Z2648⟩⟩,⟨⟨(R u74 Z495 74),Z3713,Z7313,(R u74 Z495 74)⟩,⟨Z1380,Z4841,Z1380,Z1380⟩,⟨Z2113,Z5406,Z2113,Z2113⟩,⟨Z2887,Z6332,Z2887,Z2887⟩⟩,⟨⟨Z669,Z3871,(R (R Z7447 u34 34) u98 98),Z669⟩,⟨(R Z1517 u85 85),Z5043,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2273 112),Z5580,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6546 u34 34) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u115 Z980 115),Z4299,Z7544,(R u115 Z980 115)⟩,⟨(R u96 Z1650 96),Z5150,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z5762,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3318,Z6764,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z310,Z3561,Z7105,Z310⟩,⟨(R u96 Z1229 96),Z4743,(R (R Z7750 u34 34) u98 98),(R u96 Z1229 96)⟩,⟨Z2002,Z5293,Z2002,Z2002⟩,⟨Z2749,Z6144,Z2749,Z2749⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3763,(R (R Z7355 u34 34) u98 98),(R (R Z536 u3 3) u9 9)⟩,⟨Z1408,Z4878,Z1408,Z1408⟩,⟨(R u74 Z2169 74),Z5462,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6408,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z742,Z3975,Z7471,Z742⟩,⟨(R u96 Z1556 96),Z5069,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,Z5661,Z2312,Z2312⟩,⟨Z3175,Z6574,Z3175,Z3175⟩⟩,⟨⟨Z1022,Z4383,(R (R Z7589 u34 34) u98 98),Z1022⟩,⟨(R (R Z1789 u3 3) u51 51),Z5178,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2432 112),Z5813,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3341,Z6800,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3649,Z7137,(R Z349 u67 67)⟩,⟨Z1286,Z4766,(R (R Z7767 u34 34) u98 98),Z1286⟩,⟨Z2027,Z5332,Z2027,Z2027⟩,⟨Z2787,(R (R Z6254 u34 34) u98 98),Z2787,Z2787⟩⟩,⟨⟨(R Z591 u10 10),Z3818,Z7393,(R Z591 u10 10)⟩,⟨(R u96 Z1444 96),Z4923,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,Z5531,Z2217,Z2217⟩,⟨Z3032,Z6442,Z3032,Z3032⟩⟩,⟨⟨Z774,Z4079,Z7493,Z774⟩,⟨(R u32 Z1581 32),Z5097,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2333,Z5697,Z2333,Z2333⟩,⟨Z3208,Z6614,Z3208,Z3208⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4507,Z7625,(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1851,Z5202,Z1851,Z1851⟩,⟨(R u48 Z2471 48),Z5855,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3430,(R (R Z6842 u34 34) u98 98),Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40354 ok40354)
