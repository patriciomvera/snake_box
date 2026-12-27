import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s42083 : Store4 := (node (node (node (node (node (node (lf 1597573) (lf 3522833) (lf 9076680874462378754074) (lf 1597573)) (node (lf 11142328850567662002190) (lf 9150404802561591132190) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 15638143177) (lf 88520216551438) (lf 15638143177) (lf 15638143177)) (node (lf 1056857) (lf 9002677717688710758412) (lf 1056857) (lf 1056857))) (node (node (lf 113261375783055) (lf 3473791) (lf 8781596025174830497828) (lf 113261375783055)) (node (lf 134702322573477) (lf 9372026945722454507560) (lf 134702322573477) (lf 134702322573477)) (node (lf 8781587041621250719886) (lf 891794094777704468) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8322416684) (lf 7305577264003856629774) (lf 8322416684) (lf 8322416684))) (node (node (lf 49481915793435) (lf 7379382255796850196496) (lf 9224263847445717893170) (lf 49481915793435)) (node (lf 67624193450035) (lf 8855392017465150701620) (lf 67624193450035) (lf 67624193450035)) (node (lf 9002984002601856041108) (lf 882796797234806822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028021) (lf 9224263827654508593166) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 125906229502117) (lf 8043537106642709839900) (lf 9076870052035007725642) (lf 125906229502117)) (node (lf 1564833) (lf 8855401035659521736776) (lf 1564833) (lf 1564833)) (node (lf 138003542139091) (lf 1071965573770756166) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140467) (lf 8781532965983954173972) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 11342585989) (lf 3457321) (lf 8781596019677272358938) (lf 11342585989)) (node (lf 8781505959783715618958) (lf 8043708244528061857822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448843) (lf 1157516373094875148) (lf 5436448843) (lf 5436448843)) (node (lf 1712289) (lf 7748371178268217606156) (lf 1712289) (lf 1712289))) (node (node (lf 7674638256168252850316) (lf 878297595452440606) (lf 9224173768856100552742) (lf 7674638256168252850316)) (node (lf 65424767508531) (lf 7896134299634698403884) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432137) (lf 738678859909857306) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735727) (lf 8781343811501069385742) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 85837127663781805736280084) (lf 7527082309176361648144) (lf 9224443991430813040690) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 9150512902146787754038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976631495) (lf 1157555957258895398) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440148023) (lf 9076897040647423164430) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1384489) (lf 7527109337371195686940) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 9371900864724097204300) (lf 1728707) (lf 1728707)) (node (lf 8191345281055680184474) (lf 1107996569813041226) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615709) (lf 8560235087493820203028) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 42333143965709) (lf 3457353) (lf 7453232293481722200100) (lf 42333143965709)) (node (lf 16174686353) (lf 8855247895680004816936) (lf 16174686353) (lf 16174686353)) (node (lf 8117504253868195217548) (lf 747686058359308302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 7305712370893166362636) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670533) (lf 954870335466537012) (lf 7748542329347709157414) (lf 117108525670533)) (node (lf 12282388647) (lf 9371765740242601426990) (lf 12282388647) (lf 12282388647)) (node (lf 1089988771796639938) (lf 1157540563290570778) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 111225898279995991730552880) (lf 7231871352502177021966) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 52228882915343) (lf 8043483061248158040088) (lf 9076743947946906239044) (lf 52228882915343)) (node (lf 16980091061) (lf 8855337977568157040698) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 1157536166854606898) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371592886) (lf 6567779561946705330196) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12416524453) (lf 8043744272225569259548) (lf 12416524453) (lf 12416524453)) (node (lf 8412670170696942895236) (lf 9298122896727891165262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353243) (lf 1126027460996972648) (lf 16980353243) (lf 16980353243)) (node (lf 69827243663455) (lf 7305649328194964455450) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 918828891648401540) (lf 3375481) (lf 9002893903664964468772) (lf 918828891648401540)) (node (lf 1482805) (lf 9298077839840896450600) (lf 1482805) (lf 1482805)) (node (lf 114912858300559) (lf 1098966829294845966) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117024664621449416) (lf 9002902897670079692812) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1253401) (lf 1135020368882270286) (lf 9224471006431507546150) (lf 1253401)) (node (lf 8120639513) (lf 8855419035764380090414) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 1157533966891794468) (lf 134704738771155) (lf 134704738771155)) (node (lf 16309182643) (lf 9076599803072016171022) (lf 16309182643) (lf 16309182643))) (node (node (lf 270353) (lf 6198817663272125448220) (lf 9076743949046417866822) (lf 270353)) (node (lf 12819325087) (lf 9371909862027747311674) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 1157555959272161348) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 9002758786880050085908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3288703013) (lf 7600842271570151194654) (lf 3288703013) (lf 3288703013)) (node (lf 57730333745221) (lf 9150566962934502342742) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523604047) (lf 7305550241306580729868) (lf 8523604047) (lf 8523604047)) (node (lf 1056895) (lf 9076545766473557393434) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 1351813) (lf 3473689) (lf 8560181047596826542106) (lf 1351813)) (node (lf 16040468655) (lf 7600896314765679738910) (lf 16040468655) (lf 16040468655)) (node (lf 49483258363979) (lf 141300800765985) (lf 49483258363979) (lf 49483258363979)) (node (lf 1827033) (lf 6567734521552385032204) (lf 1827033) (lf 1827033))) (node (node (lf 44531361898509) (lf 918841536031588368) (lf 8781695104366632828964) (lf 44531361898509)) (node (lf 134702591025301) (lf 8855220876281263800364) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 945837291111456788) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 8781316789903305113614) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120409073885339) (lf 7526974222785304559632) (lf 9002920932959310135346) (lf 120409073885339)) (node (lf 11585104751533025091610) (lf 9298140896832749518900) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 48934106587207) (lf 891803996489564198) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461525) (lf 9002920913168100835342) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1026915284316102788) (lf 8043555121041219354652) (lf 8781695129655400267858) (lf 1026915284316102788)) (node (lf 1548449) (lf 9298239987019668127816) (lf 1548449) (lf 1548449)) (node (lf 138003542139035) (lf 1107994370789785670) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578791611) (lf 7748524305053594992660) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 13490266245) (lf 3391797) (lf 8781695098869074690074) (lf 13490266245)) (node (lf 3288702993) (lf 9371873817837565493278) (lf 3288702993) (lf 3288702993)) (node (lf 5167996941) (lf 891801246301208588) (lf 5167996941) (lf 5167996941)) (node (lf 1876163) (lf 9224110704167666089996) (lf 1876163) (lf 1876163))) (node (node (lf 46732801155093) (lf 1080971123556745246) (lf 8560172046994641551398) (lf 46732801155093)) (node (lf 65425170161703) (lf 8043744281021662281772) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027399313) (lf 1157516374034399258) (lf 14027399313) (lf 14027399313)) (node (lf 140203773255855) (lf 6125057700878335901710) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 121506572230805) (lf 7527172381168909221904) (lf 8781541999571487998020) (lf 121506572230805)) (node (lf 8389107771) (lf 9298122883533751631926) (lf 8389107771) (lf 8389107771)) (node (lf 14430134471) (lf 1107976778603741222) (lf 14430134471) (lf 14430134471)) (node (lf 65978684325942) (lf 6125012668180596998164) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 10920940896786848227364) (lf 8043618171436002656284) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5100863557) (lf 9150566957436944203852) (lf 5100863557) (lf 5100863557)) (node (lf 9224371956382669815962) (lf 1157552661676752978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 9003056024455457079316) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 41784394776589) (lf 3391835) (lf 9002758795676143108132) (lf 41784394776589)) (node (lf 31889461510195) (lf 7379535391378320605224) (lf 31889461510195) (lf 31889461510195)) (node (lf 990906280989720716) (lf 882794047180668942) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66527500509225) (lf 8781451896792614846476) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 954862087519273109) (lf 1135014320561684532) (lf 9076707902657212792870) (lf 954862087519273109)) (node (lf 135802505322663) (lf 7600959373956556062766) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972369477) (lf 1157555956453589018) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011731804336) (lf 8560036925811680657422) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10551960982613844549646) (lf 7600770210677578252312) (lf 9076897070334237114436) (lf 10551960982613844549646)) (node (lf 4228341815) (lf 9298077849736501100602) (lf 4228341815) (lf 4228341815)) (node (lf 8120901657) (lf 1157555958064201778) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393817) (lf 7748371182666264117268) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 15637881001) (lf 9150566931048665137180) (lf 15637881001) (lf 15637881001)) (node (lf 5302198343) (lf 9298140911126400680014) (lf 5302198343) (lf 5302198343)) (node (lf 14832803997) (lf 1126030759531855982) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634616894) (lf 8781388854094412939290) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2080514063) (lf 3473785) (lf 7748524313849688014884) (lf 2080514063)) (node (lf 64324987412517) (lf 8855364989270316662824) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609439695047) (lf 1125988427059118094) (lf 122609439695047) (lf 122609439695047)) (node (lf 1117024664621220008) (lf 8560199054298754662412) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 1253525) (lf 1117009268907638868) (lf 7748515314347014651954) (lf 1253525)) (node (lf 16711622839) (lf 9298276001523035996206) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785941) (lf 945846090358997028) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867061) (lf 7748515294555805351950) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1319057) (lf 6715326497336932417564) (lf 9224444002425929318470) (lf 1319057)) (node (lf 17114325175) (lf 9371927876426256826426) (lf 17114325175) (lf 17114325175)) (node (lf 52232909905995) (lf 1126007669787672644) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854497302812229816) (lf 7305712375291212873748) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11879686309) (lf 9297942726354516951070) (lf 11879686309) (lf 11879686309)) (node (lf 114912455614661) (lf 9298239994716249522262) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967070927) (lf 8781289767206029213708) (lf 14967070927) (lf 14967070927)) (node (lf 2105599) (lf 7453286331179692605466) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 13221601413) (lf 3391773) (lf 9224263834251578359834) (lf 13221601413)) (node (lf 16040452263) (lf 8855274911780210950174) (lf 16040452263) (lf 16040452263)) (node (lf 120410416455883) (lf 725157614727577612) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810649) (lf 7748326142271943819276) (lf 1810649) (lf 1810649))) (node (node (lf 10035389090458612408332) (lf 878300893584719896) (lf 7231925408891845099558) (lf 10035389090458612408332)) (node (lf 6936804533563976614036) (lf 9297969755648862617644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 1071945231933227028) (lf 5436448841) (lf 5436448841)) (node (lf 69276749652046) (lf 6051225688587089690638) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 981886983952629915) (lf 6641539514444890226704) (lf 8781596032871411892274) (lf 981886983952629915)) (node (lf 138001394393243) (lf 9372062981116543303732) (lf 138001394393243) (lf 138001394393243)) (node (lf 12617996333166656897094) (lf 909818394999078950) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9298276040563618513076) (lf 8781596013080202592270) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 30239724216359) (lf 6862999529118679597084) (lf 9224480037820018114642) (lf 30239724216359)) (node (lf 2105529) (lf 9372081006510169096264) (lf 2105529) (lf 2105529)) (node (lf 138003676356811) (lf 945866983227408458) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501134010) (lf 9076689878363098628116) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 13490266265) (lf 3375425) (lf 9076870025646728658970) (lf 13490266265)) (node (lf 11879702697) (lf 8855419026968287068190) (lf 11879702697) (lf 11879702697)) (node (lf 51132458639373) (lf 1157552656979132428) (lf 51132458639373) (lf 51132458639373)) (node (lf 133056612303042) (lf 7453232280287582666764) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 46182978224149) (lf 1116999921246863400) (lf 9224254833649393369126) (lf 46182978224149)) (node (lf 12416639155) (lf 9150666019036560490540) (lf 12416639155) (lf 12416639155)) (node (lf 49483795300435) (lf 1157532866709061658) (lf 49483795300435) (lf 49483795300435)) (node (lf 1144046262788145326) (lf 7453223274187839537166) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 121508719730837) (lf 9298077826646756917264) (lf 7748542345840383574084) (lf 121508719730837)) (node (lf 8389107757) (lf 9371927874227233570870) (lf 8389107757) (lf 8389107757)) (node (lf 16577716439) (lf 1157562554328760358) (lf 16577716439) (lf 16577716439)) (node (lf 140204444672183) (lf 7453178241490100633620) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 128104447402149) (lf 9371783744745506291740) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840344261) (lf 9298239989218691383372) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241869853) (lf 1157559258746617938) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975676) (lf 9076870022348193775636) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 95118293082253) (lf 3473761) (lf 7305712384087305895972) (lf 95118293082253)) (node (lf 102816619602099) (lf 9150422822457658785832) (lf 102816619602099) (lf 102816619602099)) (node (lf 61028197556295) (lf 909805195020738574) (lf 61028197556295) (lf 61028197556295)) (node (lf 65977744687144) (lf 7453367388276404027404) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 14429708441) (lf 1144021519950659638) (lf 9076743931454231822374) (lf 14429708441)) (node (lf 1515577) (lf 7896134300734210031662) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 1157560354500165658) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 9224119712466432475150) (lf 16846332147) (lf 16846332147))) (node (node (lf 122606218076303) (lf 9297870665461944008728) (lf 8560199086184591867974) (lf 122606218076303)) (node (lf 4228309039) (lf 9298086856935755857978) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 891820483057057825) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445145505848) (lf 9224110708565712601108) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15772115117) (lf 9372062967922403770396) (lf 15772115117) (lf 15772115117)) (node (lf 118211393167559) (lf 9298276019115222040654) (lf 118211393167559) (lf 118211393167559)) (node (lf 9298154428528259072156) (lf 1157562559563251828) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140204578824383) (lf 6567788572444494970906) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 43433863553039) (lf 3416479) (lf 9224263839749136498724) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 9298113868637915480104) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609439694991) (lf 747678904554364948) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846250187) (lf 8781596011980690964492) (lf 16846250187) (lf 16846250187))) (node (node (lf 12416393365) (lf 1117012567442522202) (lf 9076680887656518287410) (lf 12416393365)) (node (lf 12416524441) (lf 8043618184630142189620) (lf 12416524441) (lf 12416524441)) (node (lf 134704738771141) (lf 1098968479837356068) (lf 134704738771141) (lf 134704738771141)) (node (lf 68177774944308) (lf 9076680867865308987406) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 3489988645) (lf 7600770212876601507868) (lf 8560235117180634153034) (lf 3489988645)) (node (lf 516153) (lf 8855355999663247949896) (lf 516153) (lf 516153)) (node (lf 52232909840411) (lf 909835985037639750) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827377979483) (lf 8781451901190661357588) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12684992653) (lf 7822230222052832739358) (lf 12684992653) (lf 12684992653)) (node (lf 14027399367) (lf 9298239996915272777818) (lf 14027399367) (lf 14027399367)) (node (lf 17114587351) (lf 6124985642184786214924) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 9002812833374113513498) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 319503) (lf 3359007) (lf 9002920919765170602010) (lf 319503)) (node (lf 105015105872015) (lf 8043681222930297585694) (lf 105015105872015) (lf 105015105872015)) (node (lf 1053955576194228418) (lf 1157509776025010188) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1777873) (lf 6567779557548658819084) (lf 1777873) (lf 1777873))) (node (node (lf 114910844559503) (lf 878304192388087836) (lf 8560090982201348735014) (lf 114910844559503)) (node (lf 9002857884217955877012) (lf 7527172396562072010796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027448525) (lf 1157559254585868308) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735787) (lf 7305604285601620901902) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 15944730714125) (lf 8855148803294062952464) (lf 8781695112063214223410) (lf 15944730714125)) (node (lf 12550824091) (lf 8855337975369133785142) (lf 12550824091) (lf 12550824091)) (node (lf 14564384979) (lf 1157540564095877158) (lf 14564384979) (lf 14564384979)) (node (lf 9298276040562678857908) (lf 8781695092272004923406) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 100067236446375) (lf 8043591149838238384156) (lf 100067236446375) (lf 100067236446375)) (node (lf 9445588753034933305504) (lf 8043735291414593568844) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 120410684874907) (lf 1157552661139882058) (lf 120410684874907) (lf 120410684874907)) (node (lf 9372076526007534436538) (lf 8781559987581718446100) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 109962438312068) (lf 3506497) (lf 9224480007033692536858) (lf 109962438312068)) (node (lf 11879686289) (lf 9150666011339979096094) (lf 11879686289) (lf 11879686289)) (node (lf 121509793849541) (lf 1157562552583929868) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443547845) (lf 9002758782482003574796) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525703317) (lf 981891932828155950) (lf 8781541983078813581350) (lf 117108525703317)) (node (lf 16577405111) (lf 9372062976718496792620) (lf 16577405111) (lf 16577405111)) (node (lf 120410953392339) (lf 909815645750247450) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211025) (lf 9002749776382260445198) (lf 7584211025) (lf 7584211025))) (node (node (lf 8117414157133615939724) (lf 9372080975723843518480) (lf 9076707919149887209540) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 9298276005921082507318) (lf 12685107357) (lf 12685107357)) (node (lf 5973401673) (lf 1157533967831318578) (lf 5973401673) (lf 5973401673)) (node (lf 140204310192311) (lf 9002704743684521541652) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 128105521160359) (lf 9298077833243826683932) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840311429) (lf 9372081008709192351820) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241755165) (lf 1157562557281550418) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 9224480003735157653524) (lf 2089087) (lf 2089087)))) (node (node (node (lf 112711552835717) (lf 3457393) (lf 7453367401470543560740) (lf 112711552835717)) (node (lf 1089973376620331187) (lf 9298059825442386935848) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 61028197523471) (lf 945844441963970574) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905372803273) (lf 7453376395475658784780) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14362591384) (lf 954875284275494988) (lf 9003083055948826001446) (lf 14362591384)) (node (lf 3825639449) (lf 9371873826633658515502) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 801730904430362660) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 7748434229762512535566) (lf 16577880275) (lf 16577880275))) (node (node (lf 1318945) (lf 9371864807339775852568) (lf 9224281872839343685702) (lf 1318945)) (node (lf 8523341871) (lf 8043744288718243676218) (lf 8523341871) (lf 8523341871)) (node (lf 16711885001) (lf 1157536168062566468) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456473) (lf 7453232284685629177876) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15704899756) (lf 6862963501421172195358) (lf 15704899756) (lf 15704899756)) (node (lf 117661570228418) (lf 9298276022413756923988) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376087583) (lf 6051171644292049518604) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099733975230) (lf 7748380193164053757978) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 113811198713999) (lf 3359103) (lf 9002920925262728740900) (lf 113811198713999)) (node (lf 103915996995749) (lf 8855419032465845207080) (lf 103915996995749) (lf 103915996995749)) (node (lf 131405532684431) (lf 1157522970701611028) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389533741) (lf 6051198666989325418510) (lf 8389533741) (lf 8389533741))) (node (node (lf 50031738724379) (lf 1135039060579942512) (lf 8560181060790966075442) (lf 50031738724379)) (node (lf 1531963) (lf 9150503893848021368884) (lf 1531963) (lf 1531963)) (node (lf 134704470204565) (lf 1157562554194542628) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 8560181040999756775438) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125905692598437) (lf 8855148809891132719132) (lf 9224317903835385970762) (lf 125905692598437)) (node (lf 96718788214909369626001440) (lf 8855365006862502707272) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694811) (lf 945864782056669254) (lf 67626072694811) (lf 67626072694811)) (node (lf 69277555056730) (lf 7305793440084505690132) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 1433647) (lf 9297969747952281223198) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 9372081016405773746266) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114587295) (lf 7453151215494289850380) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 7748515301152875118618) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1589380) (lf 3375385) (lf 9224254827052323602458) (lf 1589380)) (node (lf 91277957943850287122137102) (lf 9297978755151535980574) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443769540) (lf 88520619204628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 729121) (lf 9224038646573628030988) (lf 729121) (lf 729121))) (node (node (lf 927837191354318991) (lf 3506559) (lf 9002956954059747770404) (lf 927837191354318991)) (node (lf 134702322573461) (lf 9298275998224501112872) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092566125297806) (lf 891801246838079508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7516815404) (lf 7453151216593801478158) (lf 7516815404) (lf 7516815404))) (node (node (lf 49481915809819) (lf 5829873768000938803216) (lf 7748542335944778924082) (lf 49481915809819)) (node (lf 67624193450011) (lf 9298113875234985246772) (lf 67624193450011) (lf 67624193450011)) (node (lf 9003002017000365523092) (lf 882796795087323174) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 7748542316153569624078) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 125905692565637) (lf 6862963500321660567580) (lf 9076897073632771997770) (lf 125905692565637)) (node (lf 2105535) (lf 9150548940839411433544) (lf 2105535) (lf 2105535)) (node (lf 121510733439131) (lf 1157555959406379078) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204713140459) (lf 9002893894868871446548) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 13490069637) (lf 3506473) (lf 9002956948562189631514) (lf 13490069637)) (node (lf 3288719401) (lf 8855364983772758523934) (lf 3288719401) (lf 3288719401)) (node (lf 5167996997) (lf 1157522970164740108) (lf 5167996997) (lf 5167996997)) (node (lf 9445732885817342951584) (lf 8560027917512914272268) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1220629) (lf 878304192522305566) (lf 7305793449980110340134) (lf 1220629)) (node (lf 65424767508519) (lf 9371873825534146887724) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948557) (lf 1157515274522755098) (lf 16174948557) (lf 16174948557)) (node (lf 132507191861423) (lf 9002704740385986658318) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 85837127663781805736280076) (lf 9297969740255699828752) (lf 7453376426261984362564) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 9371873831031705026614) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068499) (lf 1098969579348983846) (lf 135804653068499) (lf 135804653068499)) (node (lf 69826975031351) (lf 9224470993237368012814) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 57727112241189) (lf 7600896313666168111132) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 8855401037858544992332) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675162) (lf 1157560357721391178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615677) (lf 8781596016378737475604) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 42334217707533) (lf 3539279) (lf 7748380198661611896868) (lf 42334217707533)) (node (lf 8855234388183685070992) (lf 7379517376979811090472) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 936861435992506508) (lf 1157516373229092878) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528037642313) (lf 7453286323483111211020) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117110136283269) (lf 981891933230809140) (lf 8560199068592405823526) (lf 117110136283269)) (node (lf 135801968418983) (lf 8043618181331607306286) (lf 135801968418983) (lf 135801968418983)) (node (lf 1089990970819895490) (lf 1044923634571608090) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 132507192074417) (lf 7305658328797149446158) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52231030431771) (lf 6420178589958019465240) (lf 9224317900536851087428) (lf 52231030431771)) (node (lf 12684992669) (lf 9150485882748046737466) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 945853789087875122) (lf 5973385241) (lf 5973385241)) (node (lf 1144050111280234678) (lf 7231862348601457147924) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 128105521160357) (lf 8855401011470265925660) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172895966150788) (lf 9371909873022863589454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832853149) (lf 1157562558757945448) (lf 14832853149) (lf 14832853149)) (node (lf 69826975227999) (lf 7453223280784909303834) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 918828892453732493) (lf 3408249) (lf 9076680879959936892964) (lf 918828892453732493)) (node (lf 64325255864371) (lf 9371864816135868874792) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967751) (lf 1157559254183215118) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117024664621449384) (lf 9076689873965052117004) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 10330573028833030774804) (lf 1144027568137027662) (lf 9224480013630762303526) (lf 10330573028833030774804)) (node (lf 12416639157) (lf 9371927869829187059758) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530389) (lf 1157536165915082788) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056519836713138) (lf 9224173755661961019406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319071) (lf 6346391615862070296604) (lf 9224317901636362715206) (lf 1319071)) (node (lf 17114325179) (lf 8855419042361449857082) (lf 17114325179) (lf 17114325179)) (node (lf 51133398278219) (lf 1098986069003108385) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641107641) (lf 9076545763175022510100) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33538124849165) (lf 8043564129339985739806) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485877828) (lf 9298140915524447191126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6375989279) (lf 7453124193896525578252) (lf 6375989279) (lf 6375989279)) (node (lf 1056893) (lf 9224119719063502241818) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1613957) (lf 3490073) (lf 8781541976481743814682) (lf 1613957)) (node (lf 131403519221927) (lf 7822257243650597011486) (lf 131403519221927) (lf 131403519221927)) (node (lf 5235114059) (lf 141302814277665) (lf 5235114059) (lf 5235114059)) (node (lf 1827025) (lf 7231817308207136849932) (lf 1827025) (lf 1827025))) (node (node (lf 10035389081661512728588) (lf 981891930814890000) (lf 9076843009546522525732) (lf 10035389081661512728588)) (node (lf 103915996881045) (lf 9297942734051098345516) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465229) (lf 945844442366623764) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574767) (lf 9002677718788222386190) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120409073901723) (lf 8043483056850111528976) (lf 9076707909254282559538) (lf 120409073901723)) (node (lf 12685107379) (lf 9150666023434607001652) (lf 12685107379) (lf 12685107379)) (node (lf 52232641470535) (lf 891803994342080550) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104664461493) (lf 9076707889463073259534) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1026919682362613892) (lf 6715398554930970476572) (lf 9076843034835289964626) (lf 1026919682362613892)) (node (lf 2105533) (lf 9372026963314640552008) (lf 2105533) (lf 2105533)) (node (lf 122610245066955) (lf 1157560357452955718) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578660539) (lf 8560181044298291658772) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 11342651537) (lf 3359031) (lf 9003056027753991962650) (lf 11342651537)) (node (lf 3288670225) (lf 8043735266125826129950) (lf 3288670225) (lf 3288670225)) (node (lf 5436448837) (lf 1157536164304470028) (lf 5436448837) (lf 5436448837)) (node (lf 1990891) (lf 6567788564747913576460) (lf 1990891) (lf 1990891))) (node (node (lf 46732801187861) (lf 1135014319085289502) (lf 8781532975879558823974) (lf 46732801187861)) (node (lf 11437512784544570728498) (lf 8855419034664868462636) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16174948497) (lf 801729254693158938) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788374734) (lf 6567779558648170446862) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 121506572230797) (lf 9150485859658302554128) (lf 9002902928456405270596) (lf 121506572230797)) (node (lf 4094074909) (lf 8855419040162426601526) (lf 4094074909) (lf 4094074909)) (node (lf 16577650899) (lf 1107976776456257574) (lf 16577650899) (lf 16577650899)) (node (lf 69277219209270) (lf 6567734525950431543316) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 97318121824421) (lf 8855274910680699322396) (lf 97318121824421) (lf 97318121824421)) (node (lf 5637734469) (lf 9298140910026889052236) (lf 5637734469) (lf 5637734469)) (node (lf 6241869909) (lf 1071972170840522834) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245789) (lf 9076843000750429503508) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 41784394874893) (lf 3375457) (lf 9076545771971115532324) (lf 41784394874893)) (node (lf 3624304691) (lf 7527109343968265453608) (lf 3624304691) (lf 3624304691)) (node (lf 1695823) (lf 1157532865903755278) (lf 1695823) (lf 1695823)) (node (lf 65978214719560) (lf 9002812825677532119052) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 954862087250813060) (lf 918841538581725238) (lf 9224281855247157641254) (lf 954862087250813060)) (node (lf 16577454263) (lf 8855355985369596788782) (lf 16577454263) (lf 16577454263)) (node (lf 64327403610195) (lf 1098966830100152346) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731607728) (lf 8781397854696597929998) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10671579279) (lf 8043492068447412797464) (lf 9224471022924181962820) (lf 10671579279)) (node (lf 4228341807) (lf 9371864826031473524794) (lf 4228341807) (lf 4228341807)) (node (lf 14564384981) (lf 1157559256599134258) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393785) (lf 8560027921910960783380) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8560118009301034123428) (lf 9298140883638609985564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839069255) (lf 9371927887421373104206) (lf 5839069255) (lf 5839069255)) (node (lf 16980353229) (lf 1157562559160598638) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186097745982) (lf 9002749782979330211866) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 5301739535) (lf 3506553) (lf 8781541981979301953572) (lf 5301739535)) (node (lf 64324987412501) (lf 9150512894450206359592) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532717255) (lf 1157562552718147598) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846282987) (lf 8781559983183671934988) (lf 16846282987) (lf 16846282987))) (node (node (lf 12416393365) (lf 1135023667417153620) (lf 8560172053591711318066) (lf 12416393365)) (node (lf 12416622761) (lf 9372062977818008420398) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 1157540563961659428) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 8560172033800502018062) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1351717) (lf 6862900449926877265948) (lf 9076897071433748742214) (lf 1351717)) (node (lf 12819226783) (lf 9150666026733141884986) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195859) (lf 1157562556342026308) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302006923448) (lf 7453286327881157722132) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11879686285) (lf 6862999530218191224862) (lf 11879686285) (lf 11879686285)) (node (lf 119310502125765) (lf 9298276023513268551766) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587355) (lf 9076437672385918910476) (lf 17114587355) (lf 17114587355)) (node (lf 2105597) (lf 7748434236359582302234) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 11074183301) (lf 3440925) (lf 7748542322750639390746) (lf 11074183301)) (node (lf 12819226767) (lf 9150422816960100646942) (lf 12819226767) (lf 12819226767)) (node (lf 129206509478091) (lf 725160913262510092) (lf 129206509478091) (lf 129206509478091)) (node (lf 1810641) (lf 8559982881516640485388) (lf 1810641) (lf 1810641))) (node (node (lf 9731956877) (lf 954870333587488792) (lf 7305712385186817523750) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 9371765739143089799212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965257) (lf 1157555956050935828) (lf 7583965257) (lf 7583965257)) (node (lf 69276749652014) (lf 6125012664882062114830) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 119859250954395) (lf 6862900443329807499280) (lf 9002956961756329164850) (lf 119859250954395)) (node (lf 12819325107) (lf 9372080995515052818484) (lf 12819325107) (lf 12819325107)) (node (lf 12618104422856315822150) (lf 909818392851595302) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9298276040563618382004) (lf 9002956941965119864846) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3691323431) (lf 7527082315773431414812) (lf 3691323431) (lf 3691323431)) (node (lf 1450145) (lf 8855365009061525962828) (lf 1450145) (lf 1450145)) (node (lf 122610245001371) (lf 1157540566511796298) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372081034555501002938) (lf 9224263830953043476500) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 92369178460292) (lf 3408193) (lf 9224443978236673507354) (lf 92369178460292)) (node (lf 11879702673) (lf 9150566932148176764958) (lf 11879702673) (lf 11879702673)) (node (lf 5167947789) (lf 1157555955514064908) (lf 5167947789) (lf 5167947789)) (node (lf 16443580645) (lf 7748380185467472363532) (lf 16443580645) (lf 16443580645))) (node (node (lf 46182978256917) (lf 954870334929666092) (lf 7453376409769309945894) (lf 46182978256917)) (node (lf 135802102669491) (lf 9298239971626505338924) (lf 135802102669491) (lf 135802102669491)) (node (lf 5772050515) (lf 891801247240732698) (lf 5772050515) (lf 5772050515)) (node (lf 1144045712696787118) (lf 7748371179367729233934) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 6936696433977169445004) (lf 9371864802941729341456) (lf 8560199085085080240196) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 9150666024534118629430) (lf 8389107741) (lf 8389107741)) (node (lf 16577650887) (lf 882803394304573490) (lf 16577650887) (lf 16577650887)) (node (lf 136905775308983) (lf 7748326146669990330388) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11879653543) (lf 7527172387765978988572) (lf 11879653543) (lf 11879653543)) (node (lf 112713432342661) (lf 9372026965513663807564) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820749) (lf 1108000967859552338) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 9224443974938138624020) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 112711552868493) (lf 3490145) (lf 7453286336677250744356) (lf 112711552868493)) (node (lf 133602945179827) (lf 7600959370658021179432) (lf 133602945179827) (lf 133602945179827)) (node (lf 43435743043599) (lf 909815644944941070) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835899593) (lf 7748515293456293724172) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14429905049) (lf 918841538850160698) (lf 9224317884044176670758) (lf 14429905049)) (node (lf 3825655849) (lf 8043708253324154880046) (lf 3825655849) (lf 3825655849)) (node (lf 46734814781461) (lf 1125988427864424474) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 7231925395697705566222) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819095695) (lf 7379481339386699038744) (lf 8781560015069509140550) (lf 12819095695)) (node (lf 4228309023) (lf 9371873833230728282170) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 891820489163980868) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955257345633878072) (lf 6567788569145960087572) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 15772115119) (lf 9372080982320913285148) (lf 15772115119) (lf 15772115119)) (node (lf 963883583378350274) (lf 9372062995410194464846) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376087639) (lf 1126035157578367094) (lf 6376087639) (lf 6376087639)) (node (lf 140204310388927) (lf 7231871359099246788634) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 3154370575) (lf 3473789) (lf 7748542328248197529636) (lf 3154370575)) (node (lf 101716973740197) (lf 8855401018067335692328) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405532717199) (lf 747686058761961492) (lf 131405532717199) (lf 131405532717199)) (node (lf 2056427) (lf 9224317869750525509644) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 1135026965952036954) (lf 9224254840246463135794) (lf 1269787)) (node (lf 16711622825) (lf 7600977391653600460852) (lf 16711622825) (lf 16711622825)) (node (lf 119311307415701) (lf 1157559255659610148) (lf 119311307415701) (lf 119311307415701)) (node (lf 65978550091828) (lf 9224254820455253835790) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 3490021413) (lf 7822131141761518780444) (lf 8781596046065551425610) (lf 3490021413)) (node (lf 516145) (lf 9150503904843137646664) (lf 516145) (lf 516145)) (node (lf 67626341195803) (lf 1157536168196784198) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827377979451) (lf 9002812830075578630164) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 97318390243469) (lf 8043591150937750011934) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906183) (lf 9372026973210245202010) (lf 128107668906183) (lf 128107668906183)) (node (lf 14967038111) (lf 6567707499954620760076) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 9076599809669085937690) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 581647) (lf 3490079) (lf 9076707896060143026202) (lf 581647)) (node (lf 131404458746023) (lf 9150485867354883948574) (lf 131404458746023) (lf 131404458746023)) (node (lf 1053962173263995074) (lf 738678858970333196) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2105561) (lf 7231862344203410636812) (lf 2105561) (lf 2105561))) (node (node (lf 11879456909) (lf 954870333855924252) (lf 8781451911086266007590) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 8043699245025388494892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027448521) (lf 1157560354097512468) (lf 14027448521) (lf 14027448521)) (node (lf 132507192090831) (lf 7453178238191565750286) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 33537051025429) (lf 9150296708473952649232) (lf 9003056040948131495986) (lf 33537051025429)) (node (lf 16845856947) (lf 9150485880549023481910) (lf 16845856947) (lf 16845856947)) (node (lf 135804250415303) (lf 1044926383820439590) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 9003056021156922195982) (lf 2023543) (lf 2023543))) (node (node (lf 11678318759) (lf 6863008536317934354460) (lf 11678318759) (lf 11678318759)) (node (lf 1614019) (lf 8855392030659290234956) (lf 1614019) (lf 1614019)) (node (lf 138003407855771) (lf 1071967772794011722) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 9002920916466635718676) (lf 2072701) (lf 2072701)))) (node (node (node (lf 109962438312080) (lf 3522881) (lf 6567788577942053109796) (lf 109962438312080)) (node (lf 16174686381) (lf 9298239963929923944478) (lf 16174686381) (lf 16174686381)) (node (lf 112713566560397) (lf 725160913396727822) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443547813) (lf 9076545758776975998988) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190661) (lf 878304193998700596) (lf 9002902911963730853926) (lf 99516071190661)) (node (lf 105015642841255) (lf 9372080991117006307372) (lf 105015642841255) (lf 105015642841255)) (node (lf 133605361361107) (lf 909811795781828634) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584210993) (lf 9076536752677232869390) (lf 7584210993) (lf 7584210993))) (node (node (lf 8117414157133615890572) (lf 5829873772398985314328) (lf 9224281871739832057924) (lf 8117414157133615890572)) (node (lf 16980091067) (lf 9372062982216054931510) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 909824986230177825) (lf 8120901719) (lf 8120901719)) (node (lf 1144050661371822294) (lf 9076491719979493965844) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 15637749927) (lf 9371864809538799108124) (lf 15637749927) (lf 15637749927)) (node (lf 8412670172896167502018) (lf 8043744299713359953998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369885) (lf 1157555961688080488) (lf 8389369885) (lf 8389369885)) (node (lf 69827243729007) (lf 6125057707475405668378) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 112711552966797) (lf 3482023) (lf 7748515306650433257508) (lf 112711552966797)) (node (lf 133053122248883) (lf 9371846801737359360040) (lf 133053122248883) (lf 133053122248883)) (node (lf 100949364644900102929432590) (lf 1157540562485264398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803241) (lf 7748524300655548481548) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14362787992) (lf 981896882039767116) (lf 9076870032243798425638) (lf 14362787992)) (node (lf 8120639541) (lf 8043744282121173909550) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 1157522971775352868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 8560090969007209201678) (lf 16577880243) (lf 16577880243))) (node (node (lf 270367) (lf 8855419023669752184856) (lf 8560235114981610897478) (lf 270367)) (node (lf 8523341855) (lf 8855401027962940342330) (lf 8523341855) (lf 8523341855)) (node (lf 14564270233) (lf 945863679390810145) (lf 14564270233) (lf 14564270233)) (node (lf 136905775456441) (lf 7748380189865518874644) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15704998060) (lf 8043555122140730982430) (lf 15704998060) (lf 15704998060)) (node (lf 1646665) (lf 9372062998708729348180) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 6124958620587021942796) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099197104318) (lf 8560036932408750424090) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 113811198828687) (lf 3383707) (lf 9076707901557701165092) (lf 113811198828687)) (node (lf 103915996995733) (lf 9150566937645734903848) (lf 103915996995733) (lf 103915996995733)) (node (lf 131406606491791) (lf 882786895388745748) (lf 131406606491791) (lf 131406606491791)) (node (lf 7583932461) (lf 6124985643284297842702) (lf 7583932461) (lf 7583932461))) (node (node (lf 50031738740763) (lf 1144046259834699888) (lf 8781541989675883348018) (lf 50031738740763)) (node (lf 67624059232307) (lf 9371864822732938641460) (lf 67624059232307) (lf 67624059232307)) (node (lf 9003002018649834406084) (lf 801732003941990438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 8781541969884674048014) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125906229469349) (lf 9150296715071022415900) (lf 9076843030437243453514) (lf 125906229469349)) (node (lf 1564861) (lf 9150512912042392404040) (lf 1564861) (lf 1564861)) (node (lf 67626072629275) (lf 1157540566243360838) (lf 67626072629275) (lf 67626072629275)) (node (lf 69277555056698) (lf 7453367392674450538516) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 61026049777679) (lf 6863008537417445982238) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564270277) (lf 9298276037806919712880) (lf 14564270277) (lf 14564270277)) (node (lf 778329) (lf 7748299120674179547148) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 8560172040397571784730) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1155205) (lf 3408153) (lf 7453376403172240179226) (lf 1155205)) (node (lf 11879702695) (lf 7379535385880762466334) (lf 11879702695) (lf 11879702695)) (node (lf 1663051) (lf 88521021857818) (lf 1663051) (lf 1663051)) (node (lf 106390194915959185433296928) (lf 6051225687487578062860) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113261375897743) (lf 3539327) (lf 9076743930354720194596) (lf 113261375897743)) (node (lf 101716973625493) (lf 9372062974519473537064) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125265038) (lf 891794098737430548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8322121772) (lf 7748299121773691174926) (lf 8322121772) (lf 8322121772))) (node (node (lf 102815008792731) (lf 6862891436130552741904) (lf 8560199075189475590194) (lf 102815008792731)) (node (lf 67623924949019) (lf 9150548929844295155764) (lf 67623924949019) (lf 67623924949019)) (node (lf 9003002018649834291348) (lf 1157532867514368038) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641205941) (lf 8560199055398266290190) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 810742502202318980) (lf 7379472334386467536924) (lf 9224471026222716846154) (lf 810742502202318980)) (node (lf 1548473) (lf 9298122893429356281928) (lf 1548473) (lf 1548473)) (node (lf 138003542139083) (lf 1098987171535028294) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067032763) (lf 9224254823753788719124) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 11342651525) (lf 3359023) (lf 9076743924857162055706) (lf 11342651525)) (node (lf 3288719377) (lf 9150512888952648220702) (lf 3288719377) (lf 3288719377)) (node (lf 42336231399437) (lf 882794047046451212) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925349) (lf 8781388846397831544844) (lf 1925349) (lf 1925349))) (node (node (lf 29139004497941) (lf 927848736225869854) (lf 7453367402570055188518) (lf 29139004497941)) (node (lf 65425170161715) (lf 8855392013067104190508) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027432081) (lf 747682203089248282) (lf 14027432081) (lf 14027432081)) (node (lf 140203773485263) (lf 9076491716680959082510) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 85837127663781805736230924) (lf 7527109330774125920272) (lf 7748524331441874059332) (lf 85837127663781805736230924)) (node (lf 4094124077) (lf 9371900852629469298742) (lf 4094124077) (lf 4094124077)) (node (lf 14967038163) (lf 1157559255793827878) (lf 14967038163) (lf 14967038163)) (node (lf 69277286588502) (lf 9224480000436622770190) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 57727649128485) (lf 7822257242551085383708) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 9298122895628379537484) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029609626) (lf 1126010968322555978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389566557) (lf 9224317874148572020756) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 42334217805837) (lf 3391829) (lf 8560036937906308562980) (lf 42334217805837)) (node (lf 1466419) (lf 8855256902879259574312) (lf 1466419) (lf 1466419)) (node (lf 990906280989769868) (lf 801729253887852558) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66528037642281) (lf 7748434228663000907788) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 810733705035423876) (lf 1080971125033140276) (lf 8781559997477323096102) (lf 810733705035423876)) (node (lf 16577388723) (lf 9297996778346138517550) (lf 16577388723) (lf 16577388723)) (node (lf 1089990970954113218) (lf 1157552657918656538) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 132506789224625) (lf 7453232281387094294542) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613844549658) (lf 6862900447727854010392) (lf 9076843027138708570180) (lf 10551960982613844549658)) (node (lf 16980091053) (lf 8043699252721969889338) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 1157540564901183538) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 7305649324896429572116) (lf 2039929) (lf 2039929))) (node (node (lf 15637749925) (lf 9150548916650155622428) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 8855419053356566134862) (lf 1630279) (lf 1630279)) (node (lf 14832804045) (lf 1157559260625666158) (lf 14832804045) (lf 14832804045)) (node (lf 69826975227967) (lf 7748371185964799000602) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 918828892453707908) (lf 3424633) (lf 9224254832549881741348) (lf 918828892453707908)) (node (lf 33538661834789) (lf 7896134297435675148328) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858267791) (lf 1107974028549603342) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080992018976014504) (lf 9224263826554996965388) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1261056277933719577) (lf 981901280086278228) (lf 7305793456577180106802) (lf 1261056277933719577)) (node (lf 12416639145) (lf 9298239972726016966702) (lf 12416639145) (lf 12416639145)) (node (lf 121510330785989) (lf 945846087204503585) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 7305793436785970806798) (lf 2007157) (lf 2007157))) (node (node (lf 1319069) (lf 6420178592157042720796) (lf 9076843028238220197958) (lf 1319069)) (node (lf 12819292335) (lf 9150566947541339553850) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978123) (lf 1157559257807093828) (lf 67626206978123) (lf 67626206978123)) (node (lf 136904835801273) (lf 9224119715764967358484) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4094009381) (lf 8855220868584682405918) (lf 4094009381) (lf 4094009381)) (node (lf 12101532535098593321030) (lf 9371927891819419615318) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8523603999) (lf 7748272099076415275020) (lf 8523603999) (lf 8523603999)) (node (lf 1056889) (lf 7231925402294775332890) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 10000375941) (lf 3522841) (lf 9002902905366661087258) (lf 10000375941)) (node (lf 12819226791) (lf 7896044219945569435678) (lf 12819226791) (lf 12819226791)) (node (lf 6040420427) (lf 141303619682337) (lf 6040420427) (lf 6040420427)) (node (lf 2105567) (lf 7305604284502109274124) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849072140) (lf 878294296514854936) (lf 9076870031144286797860) (lf 82209907429036952849072140)) (node (lf 134702859460757) (lf 7822230229749414133804) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436465225) (lf 1157540562887917588) (lf 5436465225) (lf 5436465225)) (node (lf 62129856700463) (lf 9076464695083194810382) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 102265185861787) (lf 9371648630159615164432) (lf 9224281861844227407922) (lf 102265185861787)) (node (lf 12685107355) (lf 9298239976024551850036) (lf 12685107355) (lf 12685107355)) (node (lf 65427317907539) (lf 1157533967026012198) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104664330421) (lf 9224281842053018107918) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1026919682631049348) (lf 6862972507520915324956) (lf 9224416987425234813010) (lf 1026919682631049348)) (node (lf 1515697) (lf 9298276015816687157320) (lf 1515697) (lf 1515697)) (node (lf 138003676356819) (lf 1126008769299300422) (lf 138003676356819) (lf 138003676356819)) (node (lf 138005018534075) (lf 8781541973183208931348) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 13490135185) (lf 3359035) (lf 9076843004048964386842) (lf 13490135185)) (node (lf 7583703057) (lf 8855392005370522796062) (lf 7583703057) (lf 7583703057)) (node (lf 44535388872717) (lf 945844441829752844) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925315) (lf 7231871351402665394188) (lf 1925315) (lf 1925315))) (node (node (lf 28589181566997) (lf 954870334661230632) (lf 9002893904764476096550) (lf 28589181566997)) (node (lf 11437512784544570728486) (lf 9150566939844758159404) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1728595) (lf 1157522971104264218) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374702) (lf 7231862345302922264590) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 103914386137229) (lf 8043699229632225706000) (lf 9076689904751377694788) (lf 103914386137229)) (node (lf 8389107765) (lf 9150566945342316298294) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 1157560355305472038) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775538391) (lf 7231817312605183361044) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 101716168335525) (lf 9150422815860589019164) (lf 101716168335525) (lf 101716168335525)) (node (lf 5637767237) (lf 9371927886321861476428) (lf 5637767237) (lf 5637767237)) (node (lf 6241869901) (lf 1157555960211685458) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245757) (lf 9224416953340374351892) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 86321394720901) (lf 3408225) (lf 9224119724561060380708) (lf 86321394720901)) (node (lf 3892740147) (lf 8043618178033072422952) (lf 3892740147) (lf 3892740147)) (node (lf 61028331806795) (lf 891801246435426318) (lf 61028331806795) (lf 61028331806795)) (node (lf 65978214719528) (lf 9224173754562449391628) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 954862087519248516) (lf 963877534855512118) (lf 8781596026274342125606) (lf 954862087519248516)) (node (lf 16577388711) (lf 9298077843139431333934) (lf 16577388711) (lf 16577388711)) (node (lf 51132995625029) (lf 1157559254988521498) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011328954544) (lf 9002758783581515202574) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 12819095707) (lf 8855148807692109463576) (lf 9224480030123436720196) (lf 12819095707)) (node (lf 4228341791) (lf 7896134307331279798330) (lf 4228341791) (lf 4228341791)) (node (lf 14564384969) (lf 1157560356110778418) (lf 14564384969) (lf 14564384969)) (node (lf 66528306077785) (lf 8781388850795878055956) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550791341) (lf 9371927859933582409756) (lf 12550791341) (lf 12550791341)) (node (lf 5839118407) (lf 9150666037728258162766) (lf 5839118407) (lf 5839118407)) (node (lf 14832738461) (lf 1108019659557224564) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711701987074490430) (lf 9076536759274302636058) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 25840603766799) (lf 3539321) (lf 9002902910864219226148) (lf 25840603766799)) (node (lf 31339638464533) (lf 9371873823335123632168) (lf 31339638464533) (lf 31339638464533)) (node (lf 113813078204559) (lf 725164212334313492) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943819) (lf 9002920912068589207564) (lf 16040943819) (lf 16040943819))) (node (node (lf 1515673) (lf 981902379597906006) (lf 8781532982476628590642) (lf 1515673)) (node (lf 12416622745) (lf 9372080992216517935150) (lf 12416622745) (lf 12416622745)) (node (lf 117112149942421) (lf 1157552658589745188) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 8781532962685419290638) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078370853) (lf 7379409283991684235292) (lf 9224471024023693590598) (lf 29140078370853)) (node (lf 17114325167) (lf 9298239979323086733370) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905947) (lf 909835981346619425) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854496202495295672) (lf 7748434233061047418900) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12684992677) (lf 7527082316872943042590) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147973) (lf 9372062999808240975958) (lf 128106595147973) (lf 128106595147973)) (node (lf 14967070879) (lf 9224011624975863758860) (lf 14967070879) (lf 14967070879)) (node (lf 2105593) (lf 8560090975604278968346) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 13221666949) (lf 3473693) (lf 8560199061995336056858) (lf 13221666949)) (node (lf 16040583343) (lf 9297996769550045495326) (lf 16040583343) (lf 16040583343)) (node (lf 8634058124478226456770) (lf 1157506477490077708) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105565) (lf 9076491715581447454732) (lf 2105565) (lf 2105565))) (node (node (lf 11879456911) (lf 981891931351760920) (lf 7453286337776762372134) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 7527109346167288709164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436416017) (lf 1098959680723755028) (lf 5436416017) (lf 5436416017)) (node (lf 61580100878382) (lf 6567734522651896659982) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 119859250970779) (lf 7600770206279531741200) (lf 9076743938051301589042) (lf 119859250970779)) (node (lf 12819325083) (lf 8043618185729653817398) (lf 12819325083) (lf 12819325083)) (node (lf 119311441748167) (lf 1157536166049300518) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150688575524852891828) (lf 9076743918260092289038) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 29689901285415) (lf 7600869292068403839004) (lf 29689901285415) (lf 29689901285415)) (node (lf 2105521) (lf 9298086866831360507980) (lf 2105521) (lf 2105521)) (node (lf 138003676356763) (lf 1044946171204288545) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372081034554964132026) (lf 7748542319452104507412) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 109961364504708) (lf 3440961) (lf 9076897047244492931098) (lf 109961364504708)) (node (lf 16174686383) (lf 9298140884738121613342) (lf 16174686383) (lf 16174686383)) (node (lf 114912724082885) (lf 1157559254048997388) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241477) (lf 8560036924712169029644) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657349) (lf 981891932693938220) (lf 7748524314949199642662) (lf 86321931657349)) (node (lf 12416639143) (lf 9372026947921477763116) (lf 12416639143) (lf 12416639143)) (node (lf 6040485971) (lf 1157533966220705818) (lf 6040485971) (lf 6040485971)) (node (lf 1974385) (lf 8560027918612425900046) (lf 1974385) (lf 1974385))) (node (node (lf 8117288054694580748428) (lf 9371873810140984098832) (lf 8781560013969997512772) (lf 8117288054694580748428)) (node (lf 12685107381) (lf 9298239977124063477814) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 1157532868319674418) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421719) (lf 8559982885914686996500) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 128104984289447) (lf 8043681221830785957916) (lf 128104984289447) (lf 128104984289447)) (node (lf 125907571875973) (lf 9298276018015710412876) (lf 125907571875973) (lf 125907571875973)) (node (lf 8389369941) (lf 1157560358258262098) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606779068) (lf 9076897043945958047764) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 95118293049477) (lf 3514795) (lf 7748434241857140441124) (lf 95118293049477)) (node (lf 133603213631667) (lf 7896107275837910876200) (lf 133603213631667) (lf 133603213631667)) (node (lf 61029271330891) (lf 909805198712061966) (lf 61029271330891) (lf 61029271330891)) (node (lf 136904835899561) (lf 8781532961585907662860) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14429905055) (lf 981891933633462330) (lf 8781695105466144456742) (lf 14429905055)) (node (lf 3825655833) (lf 8855364992568851546158) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158293) (lf 1157562553523453978) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 7305712371992677990414) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579343) (lf 7379517368183718068248) (lf 9002920943954426413126) (lf 14966579343)) (node (lf 8523341879) (lf 8043735281518988918842) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 891820487016497220) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554793) (lf 7231871355800711905300) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12483674284) (lf 6862945487022662680606) (lf 12483674284) (lf 12483674284)) (node (lf 113263121064130) (lf 9150666041026793046100) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087631) (lf 1157562559697469558) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099734106334) (lf 7305658335394219212826) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 5301854223) (lf 3506557) (lf 8560199067492894195748) (lf 5301854223)) (node (lf 101716973740181) (lf 9150548923247225389096) (lf 101716973740181) (lf 101716973740181)) (node (lf 131406606491847) (lf 1157516373631746068) (lf 131406606491847) (lf 131406606491847)) (node (lf 1925323) (lf 9076842996352382992396) (lf 1925323) (lf 1925323))) (node (node (lf 32437673631771) (lf 1144034165206794330) (lf 7453376416366379712562) (lf 32437673631771)) (node (lf 16711622809) (lf 7822338320538517733428) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206597) (lf 1157560355171254308) (lf 134705007206597) (lf 134705007206597)) (node (lf 68177573347380) (lf 7453376396575170412558) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 99517413531813) (lf 7895918118056491204636) (lf 9002956974950468698186) (lf 99517413531813)) (node (lf 1056831) (lf 9298077857433082495048) (lf 1056831) (lf 1056831)) (node (lf 67626072694859) (lf 945864778902454305) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727731871803) (lf 9076599806370551054356) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 103915460010125) (lf 8855247890182446678046) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270279) (lf 9298276025712291807322) (lf 14564270279) (lf 14564270279)) (node (lf 17114587343) (lf 7231790286609372577804) (lf 17114587343) (lf 17114587343)) (node (lf 3482023) (lf 7305793443383040573466) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 581671) (lf 3522847) (lf 9224281848650087874586) (lf 581671)) (node (lf 131403384938639) (lf 8043699237328807100446) (lf 131403384938639) (lf 131403384938639)) (node (lf 1053962173398212802) (lf 1157515273583230988) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1777825) (lf 7305649320498383061004) (lf 1777825) (lf 1777825))) (node (node (lf 14026940557) (lf 981891931620196380) (lf 9002812839971183280166) (lf 14026940557)) (node (lf 1499191) (lf 9150503889449974857772) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 1125988427461771284) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090799) (lf 7748326143371455447054) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 51129237069845) (lf 9297870661063897497616) (lf 9076843017243103920178) (lf 51129237069845)) (node (lf 138001260109979) (lf 9371864823832450269238) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384967) (lf 1157552658723962918) (lf 14564384967) (lf 14564384967)) (node (lf 69827109511255) (lf 9003083042754686468110) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12215189671) (lf 8043600157037493141532) (lf 12215189671) (lf 12215189671)) (node (lf 1630403) (lf 9150539935839179931724) (lf 1630403) (lf 1630403)) (node (lf 138003407790235) (lf 1157555959674814538) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615733) (lf 9076707892761608142868) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 1155085) (lf 3547567) (lf 7231871364596804927524) (lf 1155085)) (node (lf 11879653521) (lf 9298275992726942973982) (lf 11879653521) (lf 11879653521)) (node (lf 121509793849485) (lf 725164211931660302) (lf 121509793849485) (lf 121509793849485)) (node (lf 15369543845) (lf 9224119711366920847372) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235077) (lf 900827139937992756) (lf 9076689888258703278118) (lf 117108257235077)) (node (lf 12819292339) (lf 7896026214343152943150) (lf 12819292339) (lf 12819292339)) (node (lf 133605361377491) (lf 1157536165243994138) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584161873) (lf 9224110705267177717774) (lf 7584161873) (lf 7584161873))) (node (node (lf 1302559) (lf 6862891440528599253016) (lf 8781596042767016542276) (lf 1302559)) (node (lf 12685058221) (lf 9372080996614564446262) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 909824992068845618) (lf 5973401625) (lf 5973401625)) (node (lf 1144050661371822262) (lf 9224065672569438814228) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 11879653541) (lf 8043708243428550230044) (lf 11879653541) (lf 11879653541)) (node (lf 7822338331541218279556) (lf 8855401038958056620110) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832853205) (lf 1157559260223012968) (lf 14832853205) (lf 14832853205)) (node (lf 69827243728991) (lf 6567779565245240213530) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 774704907479523460) (lf 3506545) (lf 8560172045895129923620) (lf 774704907479523460)) (node (lf 133053390684339) (lf 8855355982071061905448) (lf 133053390684339) (lf 133053390684339)) (node (lf 114912858300615) (lf 1157552657113350158) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789159081) (lf 8560181039900245147660) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117659959279768) (lf 1144026468625399884) (lf 9224443984833743274022) (lf 117659959279768)) (node (lf 3825541145) (lf 9150548926545760272430) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 882795697723179044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315731) (lf 8781451897892126474254) (lf 16846315731) (lf 16846315731))) (node (node (lf 270365) (lf 9298239960631389061144) (lf 8781596043866528170054) (lf 270365)) (node (lf 12819325111) (lf 9150548933142830039098) (lf 12819325111) (lf 12819325111)) (node (lf 16711884953) (lf 1157540566109143108) (lf 16711884953) (lf 16711884953)) (node (lf 136905775325369) (lf 8560036929110215540756) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15704998062) (lf 6641611579735509680158) (lf 15704998062) (lf 15704998062)) (node (lf 57729259987013) (lf 9372081013107238862932) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523604055) (lf 6567680478356856487948) (lf 8523604055) (lf 8523604055)) (node (lf 9445881518900173848766) (lf 8781397861293667696666) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 95668115996815) (lf 3408255) (lf 9224281854147646013476) (lf 95668115996815)) (node (lf 134702859460787) (lf 9150666016837537234984) (lf 134702859460787) (lf 134702859460787)) (node (lf 8781650092566125297862) (lf 882794047583322132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389238829) (lf 6567707501054132387854) (lf 8389238829) (lf 8389238829))) (node (node (lf 31887850700827) (lf 1135043458626453624) (lf 9002902918560800620594) (lf 31887850700827)) (node (lf 67624059232283) (lf 8855364995867386429492) (lf 67624059232283) (lf 67624059232283)) (node (lf 8117540287063797563540) (lf 1157522971909570598) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028069) (lf 9002902898769591320590) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125905424130181) (lf 9297870667660967264284) (lf 9224416983027188301898) (lf 125905424130181)) (node (lf 1564857) (lf 9371873840927309676616) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357895706) (lf 1044943976006484038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68177976049722) (lf 7748515297854340235284) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 11142112670088899641358) (lf 8043600158137004769310) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 15638012101) (lf 9372081028500401651824) (lf 15638012101) (lf 15638012101)) (node (lf 778321) (lf 8559955859918876213260) (lf 778321) (lf 778321)) (node (lf 3457297) (lf 8781532969282489057306) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1220741) (lf 3424537) (lf 7748524308352129875994) (lf 1220741)) (node (lf 11879702671) (lf 7527109338470707314718) (lf 11879702671) (lf 11879702671)) (node (lf 50033081294923) (lf 141300398063649) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827037) (lf 6125012663782550487052) (lf 1827037) (lf 1827037))) (node (node (lf 1187857) (lf 878288798419763216) (lf 9224317882944665042980) (lf 1187857)) (node (lf 134702591025317) (lf 9372080988917983051816) (lf 134702591025317) (lf 134702591025317)) (node (lf 8781650092016033906830) (lf 1157533965818052628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 8559955861018387841038) (lf 1957999) (lf 1957999))) (node (node (lf 120407194837147) (lf 7379400270195359711248) (lf 8781560004074392862770) (lf 120407194837147)) (node (lf 11585104751533025091634) (lf 8855419039062914973748) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1761367) (lf 891803990382395425) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 8781559984283183562766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1026919682631073957) (lf 7527046286976412385308) (lf 9224480033421971603530) (lf 1026919682631073957)) (node (lf 1548465) (lf 8855419050058031251528) (lf 1548465) (lf 1548465)) (node (lf 121510733373595) (lf 1157559257941311558) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578791643) (lf 7453376399873705295892) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 13490135173) (lf 3506479) (lf 9224317877447106904090) (lf 13490135173)) (node (lf 3288703017) (lf 9298086841542593069086) (lf 3288703017) (lf 3288703017)) (node (lf 6241755211) (lf 1157532865769537548) (lf 6241755211) (lf 6241755211)) (node (lf 1990885) (lf 9002749775282748817420) (lf 1990885) (lf 1990885))) (node (node (lf 46731190542357) (lf 981891931754414110) (lf 7748515307749944885286) (lf 46731190542357)) (node (lf 65424633258023) (lf 9298113870836938735660) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948553) (lf 747686059164614682) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485231) (lf 9224065669270903930894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86322065875085) (lf 8043618164838932889616) (lf 8560181070686570725444) (lf 86322065875085)) (node (lf 4094124061) (lf 8855401025763917086774) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164807) (lf 1107976775717404705) (lf 135804116164807) (lf 135804116164807)) (node (lf 69277286588470) (lf 6051225691885624573972) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 10920940896786848227366) (lf 7896044218846057807900) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 46184589230149) (lf 8855419052257054507084) (lf 46184589230149) (lf 46184589230149)) (node (lf 9224362949183415074970) (lf 1157562556744679498) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8389566525) (lf 8781695095570539806740) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 41783321034765) (lf 3359063) (lf 8781397866791225835556) (lf 41783321034765)) (node (lf 32439284441139) (lf 9150404808059149271080) (lf 32439284441139) (lf 32439284441139)) (node (lf 990904631520952460) (lf 1157522970298957838) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129453998121) (lf 8560090967907697573900) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 954848893111279748) (lf 1116999922052169780) (lf 9002920926362240368678) (lf 954848893111279748)) (node (lf 12819292327) (lf 9371783754641110941742) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 1071945232335880218) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804368) (lf 7748380186566983991310) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 86441664369572614550798350) (lf 7379409281792660979736) (lf 9224416979728653418564) (lf 86441664369572614550798350)) (node (lf 16980091037) (lf 9150503897146556252218) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 1157552659529269298) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393833) (lf 7453223277486374420500) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15637815465) (lf 8855419025868775440412) (lf 15637815465) (lf 15637815465)) (node (lf 47834058006599) (lf 9150566958536455831630) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353237) (lf 1157560360137310318) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634747966) (lf 8560027925209495666714) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1171471) (lf 3449251) (lf 7453376408669798318116) (lf 1171471)) (node (lf 29140480991253) (lf 8043708250025619996712) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967695) (lf 1157560353694859278) (lf 131405666967695) (lf 131405666967695)) (node (lf 1117020815994978472) (lf 7748542315054057996300) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10330573028833030774804) (lf 1080980471888609364) (lf 7453367409167124955186) (lf 10330573028833030774804)) (node (lf 12416639129) (lf 9372026949020989390894) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206611) (lf 945846092506480676) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 7453367389375915655182) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319065) (lf 6641539521041959993372) (lf 9003083073541012045894) (lf 1319065)) (node (lf 12819292319) (lf 9298140900131284402234) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978075) (lf 1157560357318737988) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445854497302812360920) (lf 7231925398996240449556) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3020201997) (lf 9150368773764572102686) (lf 3020201997) (lf 3020201997)) (node (lf 12101532535098593321028) (lf 9150666042126304673878) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 14967070935) (lf 8559928838321111941132) (lf 14967070935) (lf 14967070935)) (node (lf 1056881) (lf 7305712378589747757082) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 11074117765) (lf 3375389) (lf 9076689881661633511450) (lf 11074117765)) (node (lf 11745419407) (lf 8043618172535514284062) (lf 11745419407) (lf 11745419407)) (node (lf 6040436811) (lf 137449759055994) (lf 6040436811) (lf 6040436811)) (node (lf 1826977) (lf 7453178237092054122508) (lf 1826977) (lf 1826977))) (node (node (lf 10035389090458612408334) (lf 878296495538143256) (lf 9224443983734231646244) (lf 10035389090458612408334)) (node (lf 134702322458773) (lf 9150395803058917769260) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465169) (lf 1157552657516003348) (lf 5436465169) (lf 5436465169)) (node (lf 69826438094895) (lf 9224038647673139658766) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119857371906203) (lf 6420178585559972954128) (lf 8560235103986494619698) (lf 119857371906203)) (node (lf 16845873339) (lf 9298276004821570879540) (lf 16845873339) (lf 16845873339)) (node (lf 65426781003847) (lf 909818389160312865) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513108) (lf 8560235084195285319694) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368103) (lf 8043564128240474112028) (lf 9076870056433054236754) (lf 1368103)) (node (lf 1515681) (lf 9372062992111659581512) (lf 1515681) (lf 1515681)) (node (lf 122610245066907) (lf 1157562556476244038) (lf 122610245066907) (lf 122610245066907)) (node (lf 9372081034555501134042) (lf 9002902902068126203924) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 13490266257) (lf 3506491) (lf 9224416956638909235226) (lf 13490266257)) (node (lf 11879702701) (lf 8043744273325080887326) (lf 11879702701) (lf 11879702701)) (node (lf 6241755205) (lf 1157540562351046668) (lf 6241755205) (lf 6241755205)) (node (lf 1990851) (lf 7305658327697637818380) (lf 1990851) (lf 1990851))) (node (node (lf 46181367611413) (lf 981891932425502760) (lf 9076680881059448520742) (lf 46181367611413)) (node (lf 101717107957927) (lf 9298140892434703007788) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033618231379) (lf 882794047985975322) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080995317913600174) (lf 7305649321597894688782) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 121506572181645) (lf 9150503874056812068880) (lf 9224263857341322543172) (lf 121506572181645)) (node (lf 4094009373) (lf 9298140897932261146678) (lf 4094009373) (lf 4094009373)) (node (lf 14967038151) (lf 1125991177113255974) (lf 14967038151) (lf 14967038151)) (node (lf 140204444672215) (lf 7305604288900155785236) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11342766245) (lf 9297996768450533867548) (lf 11342766245) (lf 11342766245)) (node (lf 117111747322053) (lf 9150666036628746534988) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369947) (lf 1098993765584617505) (lf 8389369947) (lf 8389369947)) (node (lf 139105067049149) (lf 9003083046053221351444) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 95117487743109) (lf 3440993) (lf 7231925407792333471780) (lf 95117487743109)) (node (lf 3892756531) (lf 8855274917277769089064) (lf 3892756531) (lf 3892756531)) (node (lf 52232104534087) (lf 1157533965415399438) (lf 52232104534087) (lf 52232104534087)) (node (lf 61579698176040) (lf 7305793435686459179020) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 12282224793) (lf 981891933365026870) (lf 9002956955159259398182) (lf 12282224793)) (node (lf 9076653869361651925158) (lf 9371864819434403758126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045651) (lf 1107974029354909722) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896691) (lf 9076545759876487626766) (lf 16577896691) (lf 16577896691))) (node (node (lf 14966579355) (lf 9150296712871999160344) (lf 7748542346939895201862) (lf 14966579355)) (node (lf 8523341883) (lf 8043708259921224646714) (lf 8523341883) (lf 8523341883)) (node (lf 16711885015) (lf 1157562555134066738) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950812216) (lf 9002749779680795328532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15772016813) (lf 9298239962830412316700) (lf 15772016813) (lf 15772016813)) (node (lf 47284235075655) (lf 9298239990318203011150) (lf 47284235075655) (lf 47284235075655)) (node (lf 16980353181) (lf 1157560360539963508) (lf 16980353181) (lf 16980353181)) (node (lf 140204578889967) (lf 9224110711864247484442) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 43432789811215) (lf 3391869) (lf 9076689887159191650340) (lf 43432789811215)) (node (lf 64324987297813) (lf 8855392010868080934952) (lf 64324987297813) (lf 64324987297813)) (node (lf 131406606491851) (lf 738678859507204116) (lf 131406606491851) (lf 131406606491851)) (node (lf 1958123) (lf 9076707888363561631756) (lf 1958123) (lf 1958123))) (node (node (lf 1777817) (lf 1080983770423492698) (lf 9002893911361545863218) (lf 1777817)) (node (lf 16711622837) (lf 9371765743541136310324) (lf 16711622837) (lf 16711622837)) (node (lf 134704470319253) (lf 1157555957124677668) (lf 134704470319253) (lf 134704470319253)) (node (lf 68177774944340) (lf 9002893891570336563214) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 2953117733) (lf 7526983236581629083676) (lf 9224480031222948347974) (lf 2953117733)) (node (lf 17114325151) (lf 9372080998813587701818) (lf 17114325151) (lf 17114325151)) (node (lf 67626341195851) (lf 909835987185123398) (lf 67626341195851) (lf 67626341195851)) (node (lf 2056315) (lf 8560090972305744085012) (lf 2056315) (lf 2056315))) (node (node (lf 11611185293) (lf 7600869293167915466782) (lf 11611185293) (lf 11611185293)) (node (lf 13490512069) (lf 9150666044325327929434) (lf 13490512069) (lf 13490512069)) (node (lf 14967038159) (lf 6051198665889813790732) (lf 14967038159) (lf 14967038159)) (node (lf 2105585) (lf 8781451904489196240922) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 13221798021) (lf 3490077) (lf 8781559990880253329434) (lf 13221798021)) (node (lf 16040452239) (lf 9371783745845017919518) (lf 16040452239) (lf 16040452239)) (node (lf 981897982156300482) (lf 725164211797442572) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1810593) (lf 6125057699778824273932) (lf 1810593) (lf 1810593))) (node (node (lf 14026940559) (lf 878288799225069596) (lf 7748434242956652068902) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 8043618180232095678508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965201) (lf 1098966829697499156) (lf 7583965201) (lf 7583965201)) (node (lf 69276682272814) (lf 7231817309306648477710) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 1286173) (lf 8043492064049366286352) (lf 9224317890641246437426) (lf 1286173)) (node (lf 16845889723) (lf 9297996782744185028662) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415315) (lf 945847192018108454) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298262528114529304756) (lf 9224317870850037137422) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100617059377319) (lf 7822230220953321111580) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 9371873843126332932172) (lf 2105505) (lf 2105505)) (node (lf 138003407855819) (lf 1044946172882255946) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 8560199058696801173524) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 109962438246532) (lf 3473729) (lf 9224470999834437779482) (lf 109962438246532)) (node (lf 11879686313) (lf 9371927861033094037534) (lf 11879686313) (lf 11879686313)) (node (lf 114912724082829) (lf 1157560353560641548) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241445) (lf 8781397853597086302220) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339658901) (lf 1116999921515298860) (lf 8560181054193896308774) (lf 99516339658901)) (node (lf 135802102669479) (lf 9298276000423524368428) (lf 135802102669479) (lf 135802102669479)) (node (lf 6040502355) (lf 909811792090505242) (lf 6040502355) (lf 6040502355)) (node (lf 7584211049) (lf 8781388847497343172622) (lf 7584211049) (lf 7584211049))) (node (node (lf 8117414157133615939732) (lf 9298239956233342550032) (lf 9002920942854914785348) (lf 8117414157133615939732)) (node (lf 12685107373) (lf 9372026953419035902006) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 891810593559330866) (lf 5973401685) (lf 5973401685)) (node (lf 135805995245751) (lf 8781343814799604269076) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12416524455) (lf 8043699236229295472668) (lf 12416524455) (lf 12416524455)) (node (lf 117111747289221) (lf 9372062994310682837068) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241820701) (lf 1126015366369067090) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609204125884) (lf 9224470996535902896148) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 112710479093893) (lf 3539297) (lf 7305793448880598712356) (lf 112710479093893)) (node (lf 102266796671155) (lf 8043681228427855724584) (lf 102266796671155) (lf 102266796671155)) (node (lf 61028197556239) (lf 1157536164438687758) (lf 61028197556239) (lf 61028197556239)) (node (lf 128108474212521) (lf 9224254819355742208012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12215107736) (lf 981894683016511560) (lf 9224416963235979001894) (lf 12215107736)) (node (lf 8120639543) (lf 9150512897748741242926) (lf 8120639543) (lf 8120639543)) (node (lf 64327403610181) (lf 1157516374705487908) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846348531) (lf 7453286324582622838798) (lf 16846348531) (lf 16846348531))) (node (node (lf 8191210140627843104910) (lf 8043618169236979400728) (lf 9076707920249398837318) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 8855392020763685584954) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 1157533969039278148) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554777) (lf 7305658332095684329492) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128655344124076) (lf 8043537107742221467678) (lf 128655344124076) (lf 128655344124076)) (node (lf 117661167575234) (lf 9298239993616737894484) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604059) (lf 5460875833932270125068) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106302) (lf 7453232287984164061210) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 96217938927759) (lf 3539325) (lf 8781559996377811468324) (lf 96217938927759)) (node (lf 134702591025331) (lf 9371909852132142661672) (lf 134702591025331) (lf 134702591025331)) (node (lf 122609439662223) (lf 801729254290505748) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389533773) (lf 5682263785514463297550) (lf 8389533773) (lf 8389533773))) (node (node (lf 50029859676187) (lf 1117024662070427760) (lf 7748524321546269409330) (lf 50029859676187)) (node (lf 9150418326558640242840) (lf 8855355988668131672116) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 121510330671253) (lf 1125990077601628196) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 7748524301755060109326) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95119098552453) (lf 8043492070646436053020) (lf 9076743951245441122378) (lf 95119098552453)) (node (lf 466993) (lf 9371864833728054919240) (lf 466993) (lf 466993)) (node (lf 50033349713947) (lf 945864784204152902) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243499579) (lf 9224173758960495902740) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 846773498580074636) (lf 9150395795362336374814) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15638012103) (lf 9372063002007264231514) (lf 15638012103) (lf 15638012103)) (node (lf 14966972575) (lf 7305577262904345001996) (lf 14966972575) (lf 14966972575)) (node (lf 3514795) (lf 7453367395972985421850) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 10268844165) (lf 3424553) (lf 8560235090792355086362) (lf 10268844165)) (node (lf 131404458745999) (lf 9298077834343338311710) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 747686058225090572) (lf 1679437) (lf 1679437)) (node (lf 2105553) (lf 7453223273088327909388) (lf 2105553) (lf 2105553))) (node (node (lf 14027202705) (lf 1080971123422527516) (lf 9076599816266155704358) (lf 14027202705)) (node (lf 31339772796967) (lf 9371864818334892130348) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448465) (lf 1157562553120800788) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735759) (lf 8559982882616152113166) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 33537051025421) (lf 7379472327789397770256) (lf 9076870038840868192306) (lf 33537051025421)) (node (lf 16845856923) (lf 7896134305132256542774) (lf 16845856923) (lf 16845856923)) (node (lf 16577667287) (lf 1071947981584711718) (lf 16577667287) (lf 16577667287)) (node (lf 69827109511223) (lf 9224443971639603740686) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12215238823) (lf 9150404801462079504412) (lf 12215238823) (lf 12215238823)) (node (lf 1663171) (lf 9298113888429124780108) (lf 1663171) (lf 1663171)) (node (lf 9224371956933029675210) (lf 1157559258209747018) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084797) (lf 9224281845351552991252) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 24740957921293) (lf 3424585) (lf 7305658340891777351716) (lf 24740957921293)) (node (lf 16174686377) (lf 9372080983420424912926) (lf 16174686377) (lf 16174686377)) (node (lf 990906280989769924) (lf 738678859104550926) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1099005867796758692) (lf 7231925394598193938444) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 99516339626117) (lf 927848737702264884) (lf 9224263840848648126502) (lf 99516339626117)) (node (lf 135802505322675) (lf 9150404811357684154414) (lf 135802505322675) (lf 135802505322675)) (node (lf 981902380739748034) (lf 945844442769276954) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 7584161841) (lf 6567788565847425204238) (lf 7584161841) (lf 7584161841))) (node (node (lf 34636696870927) (lf 7379400274593406222360) (lf 9002956971651933814852) (lf 34636696870927)) (node (lf 12685058205) (lf 8043681238323460374586) (lf 12685058205) (lf 12685058205)) (node (lf 5973385289) (lf 909824989921361970) (lf 5973385289) (lf 5973385289)) (node (lf 1117028513516011702) (lf 6125057704176870785044) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 128104984289445) (lf 8043735265026314502172) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 9150548944137946316878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832853197) (lf 1157560359734657128) (lf 14832853197) (lf 14832853197)) (node (lf 69827243728959) (lf 7231862351899992031258) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 918820095555379332) (lf 3539313) (lf 8781532974780047196196) (lf 918820095555379332)) (node (lf 133053390700723) (lf 9150503887250951602216) (lf 133053390700723) (lf 133053390700723)) (node (lf 131405666967755) (lf 1157555955648282638) (lf 131405666967755) (lf 131405666967755)) (node (lf 136904835670185) (lf 8781541968785162420236) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14362787998) (lf 981897981551394894) (lf 9076897053841562697766) (lf 14362787998)) (node (lf 8120639529) (lf 9371909855430677545006) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 1157532867380150308) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315699) (lf 9002812826777043746830) (lf 16846315699) (lf 16846315699))) (node (node (lf 270361) (lf 9372080980121890029592) (lf 9002956972751445442630) (lf 270361)) (node (lf 12819325103) (lf 9298122885732774887482) (lf 12819325103) (lf 12819325103)) (node (lf 9150562459341049888920) (lf 1157552660737228868) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905641238745) (lf 8781397857995132813332) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1417261) (lf 6862972508620426952734) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 8855419057754612645974) (lf 57729796874309) (lf 57729796874309)) (node (lf 6376054815) (lf 7231763265011608305676) (lf 6376054815) (lf 6376054815)) (node (lf 2105473) (lf 9002758790178584969242) (lf 2105473) (lf 2105473)))) (node (node (node (lf 113260302041231) (lf 3441023) (lf 8560235096289913225252) (lf 113260302041231)) (node (lf 99517816152213) (lf 9298239969427482083368) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191291231262545068174) (lf 1157532866306408468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8322416716) (lf 7231790287708884205582) (lf 8322416716) (lf 8322416716))) (node (node (lf 49480036745243) (lf 1144052856904466556) (lf 9076689894855773044786) (lf 49480036745243)) (node (lf 34638576115739) (lf 9298086853637220974644) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003002018649834406036) (lf 882796790993436705) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028053) (lf 9076689875064563744782) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99517413499013) (lf 9371657643955939688476) (lf 9003083075740035301450) (lf 99517413499013)) (node (lf 1564849) (lf 9150539933640156676168) (lf 1564849) (lf 1564849)) (node (lf 121510733439179) (lf 1157552660871446598) (lf 121510733439179) (lf 121510733439179)) (node (lf 69277487677498) (lf 8560172037099036901396) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 11142328850567662002214) (lf 8855256897381701435422) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15638077641) (lf 9372081032898448162936) (lf 15638077641) (lf 15638077641)) (node (lf 761945) (lf 8781316788803793485836) (lf 761945) (lf 761945)) (node (lf 3490065) (lf 9002893898167406329882) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p42083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ce4198378a4671adc34a522f893648bc311523187360f02911d22306f148be1f5847ea45b0e74001522b8c5e000a914c7f910ad1fce3f98864a44f18144088871109948960b285cd00b604e2429c84d108b21c442247f78fee214c3025223906221e643d8878a443421c2bb907ca43f21c44144cdd99be33741cc521d8c6a0f0260ec65f0ed9306e60e8c1b0731486e1d784fa99ef33dc67c8398a4331b5c31852178ce618c290ac17524270cf41495211867a08dc1cc520f8c7a10fa63acc7318ea0e628fec39b23f9483636f8630a41719bc3185209873e19d420e52078f9e1d0a902c673240920b643d882ca40b0c6c0ee43d3873a0f4a3e6c7e10f99480e3f185bb06f20494419920190e220428ffc7e70d820de442c885b106d47f627684c2a3f707bc02e51f98c7618c2576c6db0c61211e43d884695cf0a3c0c64a898fd62a245664acf8fde1fac3f48aed15ce19dc56751f78c3e1854001800b23e300142244a51872a0e2c00b801103ed293e30f8397072a014c0504a498fde1fb45288a490c86293a8d7c6d9235d2dfe3f6861b0c2a1b9428284d916fd4726225840e96471fbc3f691c8933f2c8c4cf866b23db1fac3f491ec9647267c33587ef0fda1fac3f48b230dae1e3c8d786ad0e7615842838217096e006462d4b23933e19ac0c787ef0fd61fa41c88383059e2c8c31386ab0d5a1e3c10b860d07060e5c0ab899f0c2a47d48f885a0a3eb187c306859708fe47ce29480de9647267c33587ef0fd22c8c35551bf88a6103a591cb23133e19ac3f787eb0fd246fc3ca82f90d5a085c8e1801918cd46fe4cf91bf08e647c623591c4a3df1b4438751bf933e19ac30a860d237e16828edc00b00052cce3f787ed0c8e192459951c98c8e19245f351bf87421b743184cdb8fde1fa43554b23933e19ac3f787e90d5a085c00c8c46933f1fac3f4867319b61e543c786270c5e1b4436b86dd0dbe267c5918d4b1a9a351469a84d1096a12cc54985070a1e106c69c841f074e0f6c1eb4b238c2a186c27d838b05f20e5c59191c3237e326c12691c104c233d48e48013027247660f7818c9647373c1538b24933f0be44cf8d45238636d24cfc2f923b6267c5918d4b054e373a591cb23054e46fc8ec51b1a38233d2591c7ed0fd235345918a93096e1c843918bf6964710742258b230e46143c34b8d3903f611b46234b23896613548eb8c78933f0be48ed8383031e0e441678a01133e12dc25984c7164610742258b2509aa093c63c801507820f6c00c83cf188e11b469c4b25849e352a591c24f152735042bb8cac9403093c6a6499f87160be40c78615072e2a4c20d841d087604e4500899f049e32b2500c7ed0fd22cb438e8b30933f1fbc3f68395070612bc591871d1666267c34580f7157e280403d822096471fa45928ac1876e000a549c7ef0fd61fa48d88b3b0e3a2cdc5918b3d0d1a2b040e68679152546c6283861f0c1a46c423e51db9a92472e8e18dc6a3630fbc1eb4cdb8ce61fac3f485612362472c8ed91f10c4e1e4418d86271a8a47bc319863b1a8e336c0d187ed0fd605c425a8261098e1c4a8f8d1db2396185430691b10b420e7c2b086730c621b4436f91ef9a8a352c8f58d34a3b719cc30a860d236216848f8839f239647bc2b0818f072a0e0c31886d70dbe1e346a681dd044212dc283850f23b634e28f8c6732362472c8f78561031e1fbc3f587e9072a0e441c586270c7a18e431a879103960c6c6a48cdb0526352c6a386b7034629048ea8a7ea3df1fac3f48d4523db1b7c18d8790a3d7134425a51e982320402061c0c30005479e28384b6a3cb143c25b51e38026000a8f0c6e90499475637684b4a39746c430a860d0b4219cc8ea86d10dae1e348e58db123c200746bd51e19b5a063c1c1839f072a4784236822103b947866da82a7031e09141c18391059e0f5459d874707ee36a259dc7ef0fda1fa459d8b330d122c828efc3ed0cc1472e30a860d0b4215848e58dcf031e0e0c1cf839503ba088425b85070a1e361c8edc46d07b1472e30a860d0b42476c0c7824507060e4416785612395477626883aca3971fb43f5824b239612d28edc39f0ac20a9c6e784b509a213546b391d99936475e00a8002a3ab46c430a860d0b420e7c2b086730fda1fac3f4879105f218c4127829d054e1cf46da87ed0fd6093425a8261098e1c4c6e791c109a233d431e8d66a3a709a48e7c1a302e147366e784d11acd46c62b08673031e1fac3f4839107060e8436e85970f220be418d91af059e47348d891cf23a300746b951cf881e470c6e384511b1547366a083a10ac210342148c23081a108c8dc8d34a3971bac3768b38a393004c06651c788521032059c1190165471600c801d189d470e153824ea38309a412651bf84d60932575c72315d546f63908bd295cb1fb43f582810e212a263f787eb15ca2a228ddcce3034636628dcc011000546de211840ca36b1fb43f485270e7546ce0498080a36314a41eb80db004e000a8d7c7ed0fd246b6295873a95cb1fbc3f5867b0cfa2b92545c1a103292a265458677151146ae0f384292353046402551a7800a46963168002a347001400151a1999236742bb8daca33f2f2c3458bc4a33b14a4262519b8cf619f45f851998fde1fa410886aca32f11442075195872a0e440cb81caa327187c30d83d10805) (ReplayFast.packedGroup 6 0xe2c9658615072e038c09d85b98fd61fa447f91a285ff05d414840e38fd21fac0718b1311fe49e446e91f71771038e3f587e913a64ad496586e50fda2ffc47d87df04c20b6c13883a301c6257c2dc82ff172116e624986430a8a49ca17fd2b5259609c400587eb0fda1c4c1d7802d00622a7c57d929481c74ad43f687eb04c21c4436886d5259609c4389832b0fd22ffc16d815d11f61f7c2a480a5191e31e464f864317220ebc5dc85b90d7e038c405880710aa219c41c881306f2048417f877aa56b1fac3f488ff234618e495a92c525294b2e3f587e911fe496a964c6cf176f18cc3184ae78c762b9a560c20f010905fe1ce817f176e475c962417f82fe0e745609294a58f14a406c4ac1a58a1fb43f5839107162b0400183b7002e0a443894ac18c721fb43f586d515821c3a95bc39d00164ada962c61f0c2a112294fc639253d05fe1ce925b02fd4b0e0af82e10a92038c9428752a58321d440bc855102d4aae367863082ff4ad41ce92ab000605fc00b8270a57f1b5431852bd8296088295dc3b708914ae631c8630a55b4ad44d8c1d10c6125fe95689cd136203ec4bf52ada55a285c07b8b68a56f0fbc1df52b5872a0e2c31d81f6a5671fac3f486d10ce61e42958c39d0c6146761d78448903b0e74369919c8ff31fe440e52af87de00da956c0f901ea28da955c395071607da945cd1d1b7e0a9c6a343c1873a0fbc1e0528987de00d247dc7e90fde4a2447d91f6a5134a2494583950716073c0fb88dca553108c91e52898fd21fbc0049288a54f009400152a582be16ec0528124a54733143a38cd090b71fb43f482c30db61cf2410c85b10414a8600281ef0311487e0af921ea53f1fb43f584eb253b1b4c387529b90ce201a94cccf31932099c6a55297906a0de294ac8dd039d4a4e31a8660a46b1fbc3f49234a52311e4358528f82be039c048928d900e219c3fd528b800a1fbc3f4928991f6000a415c87b10554a1e0ae80f70bb2489e9138122a50b21ac941c85510154a061ee8d670a1e357293fc7ef0fd208743564b8b9afe36642288dba95030b3439e41258666049252dc7ef0fd2296c3218a8094b71fbc3f48a5b17151ff640c884a8feb1fd43fe481990f6206293ec0150785214e00a8852a43f039c4088124976f073c3f787eb0fd2496c47d867711fd2ece182824e96ef1fb43f485330e752bee1ca838b00be07da4ddc0e901b50f2e1e583aa91bb1fbc3f587e911ba26ec5fe4ab58fda1fac36a82830e212a063248a80953f18ec0c54a639ace108c6d14a5b8c8a296a4ddc67b157523763f787e90cee19f455a41cf8fd223740e7800292b30c840ee4933859a1d02414c3fd077d20163f787ed0376198a0e7c1cf0fd21fac5dc87ef17660e541c5800503ee2a7a400c021004619a23f8c7f91001073e3f487eb17721fbc5d98a9f03de073a138c7ed0fd6186c30a87110e261b4c27e41cf82d61fb43f48bb70fd62ee43f78bb30c2a0e5c1c581cf0c8619145bb8a63005e24cc93e816124fe05d457d832d0fe204ec4dd82db006225642a480a501ce09c490f88048fe31fb43f48bb705b61fac5dc832d0fde2ecc3228a630c862ddc051827110521fc4402803112b2152407351998cde466293fc7e90fde2ecc3f58a9f177149f63f487ed176e1fbc5d981cf0c8a298c3f58bb90dd22bec0ba8a9f8cf22a7a93dc791175b0c7c4cf4ba18c6e1fbc3f681b10cc52b3e15388d0839f1fb40e786370fde071433141cf8fda1fa45db87eb17721fbc5d98679153e073c31d81811b7a1ba457d41cf8fd21fac5dc87ed176e073c6de86e90f3a1b9c6e18acf0dba1b7c36b8da91a8e36fc125872109652b3e33987eb0fd21e4417c831b049a351a0e7c7e90fd62ee43f68ae51a8e073c56787110e1e09842638bad1b5213ac5d04bad8fd61fa412684b505f21dd43c88dc2959f1fa43f78bb30fd62ee433c8a9f11ba1fb430a839707162b3c57d8713175a13e4528813b191e062c1df89bb014a00c44ac4bad898e2e861d68d5e959f1b4c6d487e911ba0a3c64786fb166e2e842698d5e839f1fa43f78bb30fd62ee433c8a9f039e19bc33a8acf1b763664346840a90232044438880490b31fd442c4b4b96961dd45d65279872a0e2c001817f24ef00140fb52758fde1fb433180310cc149ce3a983e7108321a438cc85b10811c4e38c86270e2549c60078002a4df0e541c881cb24db0024001526b8146141259eca5100052cde3f687eb07220e2c31c87190e1e0f0c36a8015002e0a4258ec00d000523463f487ef166e1fac59e88d10cee47dc58e5269845a125c04852678af6364a932c15f01cd21be438886ea4c7136c4228862a4c3007463a480d8ff2203292fc029000549761d48d64a4b7001c001525981d2035a92bc31904ad49561c58383133e0c82925c6dd2495494e36f831d04bd49466c784511b952b9631d86d515c92ea63f787ed175219dc5f7524f8296043a926c4250819492e3f587e90f1e166c4cf52498a52490a923c26f02e549163f485f50c45490e1ce83d8a4830e0c306815690a718d41e144dd8c0a214c26e52398c0a48e43e4523f8c0a1f3491cc879109548be0b2833906ba0e62208c39b093617a491c922f0c4610442a983c28d9b1fbc25386cca47b30946138398a4771fbc36652398b7a16fc1e15237882211fa91ac66f0d59)) (q (ReplayFast.packedGroup 6 0x1fa45e18bc1157e36b49818dcaa663183430a85a30c3614d43f787ed0fd207e49969325165e2f1c5e28bcb0e3a1a2c6e3532d957e4cb46e54a538fde1fb4529532f80ce0e0c1ca82210c1a187c242861b0a6a4c045948459157d4ca62ce878e96871fb45a18a48a64b363c9928dd494e729cc6964aa18fde1fac5de8bc10cf22a82991cd7f1b7e143c6d44a578fda295a53dd3292646360a52bca7914f6190c52b532d8fd61fa430a860d17862f045b087730b460c645a64a739a1a143c68c4a558fda29cc52a532b80363432994c45708b235ca993c79d1b0d4c962878db89647183430f8067090a372c6c18d9d14ea114c5b04a759b06143c6d64a738fda29cc5918a74a647114c6ce53219b8e360c8f28daca63f052c98ec0d9003e01f25c1c26702e5013e02781f694ab29cc5c1864514a94c6e0a5807f003e035a596c7bb1a4235246d68d9d054e2cb298cc3b30891499e0038504965f2cbc9338cc0965f15e42ba8cbc96372c6c6354b17962e4bc459753178fda1fa43dd872117ed2cbe3f588d1162e1dcc5974b2d91a21fb42ba8b2d0e3a12da98ac7ef0fd623ec5f8877316c54bde3f787eb11f61dc45e74bbb8f3a1df25b0c7eb0fd22f045e1877117752d7e3f587e925ee4bc45b0877116bd4c362bb8bbaa52b187c30a8445252a4c32989c7bb0af21dfa8cfc7ef0fd2371c6d18db508a215d48cf52bb8c3e185495d53118f761dfa987c677039d4a563dd9294a61b185430685a50fde1fac6ce92e125ce4b62985c3db034219a2984c57b081d467e8cf8ad2a5ef1fac3f492f716b14c1e17c824ea60b2ecc65a40b5800a0e5c30a838b01692e1e2bc84b694f31fbc3f68b8717de192453c4b438c8a2d0a594c38307220b3c3f58dcb1a42371c6a48dad054e143c4688b2926071dc425b530187060e441678d831b1e362c6868acf1a712cce1c18391059e234459987bb25dd2f9e085808495a31a2c5e64abf8fde1fa455f8ad0963f2c7c38f8bbe964f1fbc3f68be70e3e2c9a539c7ef14e54bce27e870e971f0b0406f4b4194b61fbc3f68a850ee629245b5864916812a163f787ed0fd64bca539ca7316462e0252dc7ed0fd223ec52d8a850c8e2e3a599c01d1a592c6e1c18391059e317c6218c67188e2b3e3dd8ace9633052c06f4a778fda1fa447d8bed0c8a29da56fc14b022902d605a813a94d71c7c1274a47853a093a521c7ef0fda290c5998b190c8a2c6a522d1c51885290e3f787ed148a291c3218a4294d300746904a5394d229ac3218a52950b1fb43f48a5b15092b563dd8696957b1fb43f48abc95931fbc3f68ad715aa190c5644abf97861a2c5de4abd957e2b7c38f871d15792b7e3f487ed157e23443908adea5ff052c04252fd87220e0c167928b11a129d63218a74a5f70a9c6a252f99b9e36d494f8d66a5ef2f8c3b98be4a5eb1c8c3bf52f397f629fc3248b88962f1fac4688b150ee22c5a978c7770eea038a5a9cb5117961dcc5e44b518fd61fa45a78b530ee22d42658c42319614bbe00e8d30a5db00746c752eba3a23452974c3dd07514b9e2148c32a5cb2a5c3b98aaea5c710a461c468d8d1e1a3447d52e1999215ec6e552df8032345296ec06f00e2278a571c8fb0d1a2b8a96dc57b08194b665d58ba70cf22a6a073c15d014e0b7407346f78dee1c2431852d781820d0c5c84aeb8472028256ec5eb0fb92afe55f8aeb15b94b5634986450e4d4b4e07880caa5a30d1c3da5237893248da966c4a10b7e188a360c7e70d814b2e25480a08f671c342e387b297bb1fac17787010ed12e460b2813a950f1b6c2624829801618d441448ff8c0e182c22247fd8c0a1ff40a448dd82ba0c9c07c8120900f09a41378f688b731b4c1d084ef0985038e1c583910c2a186c1cb87e90fd623fc0718807259614142dc88dd17ba04ec4e980ab162649b414d48dd900e038c3f587e911fe3264001800911b9257e36b8790900f257c1fe895f0c6a201a4afc7eb0fd21fb45ff88ff11f6257c32186451722497c543495f8fd61fa447f92cd12be4b3e00b8002a59b1fac3f488ff23ad4b1622283bca56b083c0ee52938fde1fb41f6929292bf038c6de8ced0fd61fa41c8838b12bd49ce6318c5d0e8e319a934c2df035146d636c91b4957710ec02f495f991e0a6c1378b1291bb038c3f587e90fda2ffc30d861507220e2c14d850516261bac5ee4865a3ee106a3ffc8550ffd202e11684970119038e0718641256a4b2c37287eb0fd21fb45ff87ef0fbe0e5c30a838b1576202c934813b13a649cc4af82e10a921d4c43288670ff62bec0ae88fb0fd61fa41ca838b127200cc1168497038a2372939c0e3256a49d2934c0e3256a1fac3f4926924ea257a934c03d01c6190437287eb0fd21fb45ff88fb0fbe057c17085490ea6219443387fb24e649a449c52738fda038c40592b50fde2bee0178662900f1fb44034abb81c6190495a92cb0dca1fac3f487ed17fe23fc47d87ef0fbe0e5c30a838b00160014138813b13a6057457d8b910cd2124c2a280250042257c49c82e1045a1d4c43288670ff6024401f927915752bee3f587e907164b2c30a8397000a04ec4e9815d0012038c32086e50fda2ffc47d87df072a009c011895f12720b842a4822d092e1d4c43288670ff62376048803f03ee2aea409c6cf0e75202e3f680e3256a201e3f7866081c7) (q (ReplayFast.packedGroup 6 0x29dc5ae839f05822e125f0c2c104bd2e1606d92a703392e06107819e96bb186c30685350ede0e5c30a859f0582067c06f80db041e490418c811304be02d49154a778c36183429a813b072a0e4468e8d2d14e61eec5ae8a770e8e072c5728d2491db186c3068535027629143f787eb0c3e34846dd8dc7266e2d743a38dc50daa23b431c84031ac20f745c28b810cee0ea2476c8ed073e18c25aec76f0fda1fac3f486150c1a2fac5f687730ee22d745f0927b8632168a476ca451b5a1dbc30a860d0b3e36745af8b230aea317c4768b53841e18c412a819e82771fac3f4813b0c4a189c5a9801d24f6363a5bcd34b133d2d4e09d86270fda1fa400e8b530e7a1cec14e850716f234e48d78d7b25db093c97884b696f31fb409d86270fd200745bc8b53948a1dbc53a4b51948a29a209dc13b16a219d41cf8b530c621b5c9764b5382762d4433a839f0c621b3c5a98a45003a35fc6c393310832107c52a879d0cfd4cc65228d8308964bf40ee81f914aa1a5297ecd3905f209348e0826b25f733848f18c86a57b000c03f801f0e6f035c39b80d896a32d4495e867325d94af65a8813b003a363c955c99f252b0c7c4af528b872a0e0c95e495f8fd61fa44af4b51827646bc3f687e9003a35ec6b9857516a218ac5bdd1e70e752d4600e8d73027646bc6bd85751afe291430a860d0ede167c5a88a5526292d4600e8d73027646bc6bd8575148a35fc30a860d0ede167c3f782f914aa2eec47792ab1b0d2af630a860d0ede167c30f8a4508fa238c53d84511a82315c56f86150c1a1dbc2cf87e9165e32f498a83050d122da2471cb5125e22af2470c7eb0fd2237c470877111c52d4e09d8b2d8fda1fa45bd4adb8f3a36f255ec7eb0fd22d4a521c8fb0d6e4bf209dca45027619cc521413b948a063c09d924b074218c43709332956b35241538dc69487007453a413b831e291430f861b0c2a183429a93510c5618b433986750b3e11f453a8a4302762ca49ae8ab5157a4c946d39251157d2af60c7838307220b3c5af919f25f62c5a55ac61f148a183433a847d0ce6186c29a81d1165a4c946d39251154104ee1cb8615072a0e2c1c1831904ba0454089814b0006088405f81d500aa04ea521ca4526a219cc53a86150c1a19d42cf861b0a6a063c1c8838325de290c59782cf24aa2ca458b93150d6e4a2a53acd831b1635fc6c78a550f7623ea521c6150c1a4d4433a86730b3e186c29a8a45031e4bbc5978a4316be4c5499b86b72645290e9a88675148a063c33992ef165e187c306847d0c2a167c316862b0c3614d43f687eb05f2074c0e8919f252a290c128871114ea143c5dd8db094eb4cb456d868d2675290e30f8a450c1a11f497786150b3e467c30d85350fda1fac1cb839507220e2c53a8abd0e1e2ad45729331026e13f40e58b8b0022290c9ab8064a6a329140c7861f0c364d441cd840326b64d4c9ae861b0c3e0e6c201818f26b64d540ee535d831e0e0c1c882cf0c36183429a839526b94d4e0c7899f26a54d6e1cf8a450c2a18341ca838323da167c9a98319257b045495e81dca6a71854306839f0b3e1fa49a98d831b16363c3dd8b2f11e94d4e30a860d073e167c30f847d0c3614d49778b2f11ae237c1e388eca6a3186c3068535148a063c1ca839107064d4c9a882cf26b607749aecb1904414d6e0c78a45133e4cca9a8c631148a1fb43f486150c1a47b436a935126a6186c3068535031e29141ca838303ba08849acc14b021a036405a8002a6af4cd40015353a6a64d560c78a4524aa0c7c999c01d26012cb630a860d0b3e063c594838307220b3c8cf8b2d157a234434692fb26654d4e3188a450fda1fa430a860d23da0c6436a93518b4600746c18d8b1afe363c65a8d7b1b0e1eec3a3857917ed29d630686150b46186c29a8a450fda187c23e92ef165e467c55e933117161a3453a8dc50e8e2f829a7c01b18854d363768beaa6971fac3f4831f267e1e5297dc50f25f5335e1c8838b0c4e18dc319825d24b60a6a610d2c91a4a46bc68c8cfd0c3618541c8838b0c6218dc31a8cd70526341427d800323ee09a4268800515ea10cc61053418fda1fac30a860d133e49542d1801d1b1e34e465a8d871af64cae182857916ca47845b351bd8ac212da514d1af19fa34646548d1d073e1fb43f5861f0c361854306838b07060c8469885a3060a15e420d931516ca2d9c32191e1167e34942018a29075e1b3c3874bcda682319a5bdc6db16f30b1439e4a45a3321fa43f7866f0d5a085c52280192655290e5218a5a9453187c30d83b1080524d6514806d12692d0e01280d696431fb43f48b21237a2342590c71d0e462c8252cc3970c3e0e5400280a094ab1adc6c1492b9682296c3f687eb12562d0c322877314b1286e3a387289257286c037892a94a71fbc5298a550c9219145bc4a558fde1fb45e6864716f5290e5218a54a693166420e53478c3e18549a2c1ef08914d0e3f587e915b3165c3c740bd800602f406c4a438e46290a56bc7ed0fd22b6438e8ad6a6830064696533f8b3a267a99ec6b7164d4cee3f687eb1b8e34846dd8dc50e8e2fac3ce8bad1b954ce61c8838b05221fbc3f687eb179a2f3c57e8bc18dd24a625a6c7ef0fda1fac3f48b4d177a2f0c5df8bc114ca19143b98dc2963f2c7c5e1533794ea371a99ac61f0c360ecc20153338fd6) (ReplayFast.packedGroup 6 0x290a4e2c60d14ca294c33a8a450c3e1214521820f1702077414e82f916fa294c1cf867514ca186c30685350c3e29142428a4314da083c0ee8aa10f1a106c3688b81053a0be418f81d9177a2804287829d0006016400389c495432914529867514ca183430f848514862e0414e820f03ba0be41cf861b0a6a29b418f81d903361fac3f4878f0ac228045509323096e36a2550c2f9053a186c30685350006497c002800b000e4ab44e2850f250232346d88d5d0e8e2dfa4e2c24f07160e5c30a81370fda352c6568c7918461d1c08c89c494db083c0ee838b07064c741904a438c36183429a8a65027629141c883831a42347469682cf14e64cf45214a6594a619d41cf8183027629141cb861f0c1a0e0c8df8d3117a604ec0c191bf1a6229146e5861f0c1a2d842428c6b08b22992529c183027629143f587e9072e187c306838308fa2c846648b4d15420e845df8a4f25c219cc36e878f0f22166c17c815716860a745be86310c3e186c0018a6d032e294c1da840294db066c318800314da07640be8029000a001c56492ad0d164ce25bec24f1a8d2b4647687ef0fda294c5be8197157e2b2438e8ad0a5c3006c6354bbf87422aa2550ccc90276060c590861f148a183423e87eb0fd2186c29a91a1149e29943398aa1063e1e44959879503ba18bc2b08bbf11da103c6d14bbf8c36183429a861f032e000c5df932314a649ce0058402977f1fb45df801b24e52a860c18a4502762c8466491a1149e2a846da8da319a249462bb840e9543060c30f8a450c1a11f409d8b2119922d348d08a4f14ca1fa433987eb0c2a16843ca82f90c3614d4476829d1542143c5dec24f1a892a8655f81cd1541299630d860d0a6a1fbc3f68dd51b864c944768bbf157e2ef4322819714c9468630f8a450c1a11f43f587e90c2a083c0408be30336168466a86730f1e18bc52d4cd58c3e183423e8da724a233525a6c13b03062c8449a8183237e3754664813b1642187c522860d08fa186c29a91a1149e4c949968cd511da065c18c8b4ca37f19cc8f64cd58c1a18542d0861b0a6a369c6dc9325261a33528d0c61b0c1a14d430f8a4508fa083c9028da7264a49449964cc98276060c590861f148a183423e87eb0fd2372c6ce8673167a0e8436e878f0ac22aa45e1d1bf18bd2cf65228bed0c3e2914306847d17c646849904b218c3e2914306847d0fd61fa430d8391070634846968d151a62114433991ed059e23b429a86dd163f1e3c495c561081d23b659087ed0fd22c7a0c1ca450c3e18341ca838b07061dbc47683a1030624ac33a8bc319924a9c19081dd03b6083c2428419167a4d1c524ca4900052cf61d08b3c9993060c4958bc30cea23b41d08a45072e187c306838317a72d84242934902ae0b045a1c003168606725bec7ed0fd223ec5e9864316f92f0e09d8d1d1a5a2d063dd86b711f524ae0c188ed074204ec522861f0c1a11f44958aa9149e2d045b4c01b18b92d069998a6d8fda1fa453688fa926b1b8449a4a4f94f6114462b492b8fda1fa430f861b1a3a34b468a87bb08a223ec5e987470c8634945be929f0805060e47683a10ede04ec522861f0c1a0e541c583831a422f0c5b48675254e0c840ee81db041e121420e8419125612f431880030306292602c81f6925704ec5228d2111da36ec5e18b690cea1dbc1c58383254e0c840ee820f03b60e84306861f090a1064527839702ae317c6a48cc9060a037c0018197266a29245a08a530c8e24aa953c6750742291430f860d269212148cfc20f17024c740cd800315af035456b4b69948a35246e3876f0fda1fa430a860d07160e0c6ce919f0b4a0c8466492e1060a2da45358b64a33f291430f860d08fa2f8c5f64bc3948a04ec6908bed16c30b045c04ad7804201f249ac93517c12aa610780810336296e0108002926b0e841cb860d07060c641608b81033a055c95380d691db1dbc09d8a450c3e186c30a860d0a6a23b455489350cea11f42cf8b8516c24c8c55e86b703a623ec3dd919e926b2aa44768a450c3e183498f839f26622f0c991893503ba083c242841900064cd492087bb0a1e296c62d819708b22c8249ac8ed15524cc45e19323263e0e7c30d860d0a6a1dbc522861f07160e0c190931d090a000c20e841914b24cd408580df24821fa43dd850f14b6316c0cb8459126a2b5a5e1c8ed15524cc498f861b0c1a14d4522861f266e0774107848526661fa447d8bc308b21adc62e5337873e186c30685350ede291430f838b07060be4190931d090a10742b0877f26671eec920531d841e052c98e8002a66304ec69687bb14854c7e55488ed0c36183429a876f027629143f687e90c3e18541c5838308fa167c5c28b6126462af41908be324821eec28788fb1b2611444708a6d97a619143218a6d24be2df2920c01b18cd2d8630f8a450c1a11f43b7838b07062d845af8a7b08a20c8462b8be3841e4bfa5c2c6150c1a1dbc2cf861b0a6a29cc68a845116c12aa6476861b0c1a14d43b7813b148a34846d6933715522e145f181dd041e2fb600d8c5e97c70e7c522861f0c1a0e2c1c18321096e15840019209090a083c98f4b859b5a367453bc575096d23b6476867515522d7453b4aa98c2a18343b786750b3e186c29a8a450fde1fac6d693371b3a2d7c2ba81d117be2f8c33c8aa891db186c306853511da)))) (q (q (ReplayFast.packedGroup 6 0x2d43f787ed0fd6187c30a860d08fa35cc2cf857511c229ec0c188e3178a2f1c5e482f90d1647845698d8703a64b2252ac8f51486280247ac13b1a1a471409d8a451af628045968d0d11ea19d41cf80b52592361c97e9341251615848f3935891eb2804596813b1b1e35ec522861f0c2a183423e8d730b3e15d45228d831b1e238439b8a5491c31fbc3f488e111ea1a244774a55948a360c69c80b52592361c97e88e325164c5465a868914a70c143bf4a01948a187c30d860d0a6a294c52a839f0cea29b45004a5594a604ec6c78a451b06362c3dd8d7b0fd2187c30a860d08fa35cc2cf81830aea313c5e5820f15c5294e09d8a450c3e1854306839507064c04534839f0cea294c242822114a9294e522813b260229a433a839f0c36183429a861514ce294a534c13b1a1a29146c78d831b161eec30d860d0a6a35ec3f4861f0c2a11f46b9859f0aea2f9447a8bcb262e1a3454580b50fde1fb433191f70c6a073c2118d56827704ec39bc7ed016a1fbc31286630cc218b492f413b82761cdc05a89c5859a2afa39bd2ef138a0e7c522861f0c1a1cdc500c48514e91cde4e2839f02762cb405a8a0102960074610862724ea1cda400c7ef0fda200403e4a0182762cb44e280b5073e4b243f687eb0c2a18341c583830b460c8400e8d1919fa34949958ca8938b4bbc52289c50c2a18342cf861f08fa04ec59680b50fde1fb45348a4f11c22804313866124be198a4e2d2ef02762cb430f8a450c1a11f405a87ef0fda0e2c1c18a69157a0c840a5807f138a28043148afb0cc1280605a801d184127160a5862f257904ee522861f0c1a2714242813b150228041cf8a75a3ee1062500d2e1148a29d452786150c1a167c05a861f090a238c47082f900062afc14e8a010fd2187c30a87bb01c623ec33c86771546073c528843e957f06ec0ce4a81816a04ec5d0860d0c3e29144e284850c2a0e541c58a81073e106420e85a30632292652481da9503183430f8a45090a186c29a8a7516ba293c6ea82c111d929d630a860d0b3e186c29a8dc71646317a09dca45138a04ec58d8a75265d04ee4e28a4507060e54110860d0c3e121430a813b073e295620e927b03b904ee4e28a4507060e54110860d0c3e121430d85350276372c9928a4f157d04ee09d8b50938b186c3068535138a0e7c52a8a6d97020b045364a55a5de0e0c1c88a55059e186c30685350c2a0e2c58c85a306422d7c53ac01d14e529564e2861b0c1a14d452a8a67873e0c649ac4a55938a0e7c30a860d14a7168c43249c5948a187c306838b070611f44e28b81256a0b045f18320938b1854306859f0c3e291423e861b0a6a271459492ef07060e441678b8514a611446d18acf1a81294e30d860d0a6a238c58c9254938b1854306859f148a2d4409d8cd506322b7a09dc60d0c3e291423e801d170902d652280b514aa27143f486730fd61b743c7859723da34e42cd861f0c1a11f43c882f9074204ec686839707062efc0ab824f053a2d0a4e2ca55148a02d43f687e9138a18ac8d68a74938b291405a8d8f14aa0e8409d8d0d0fda1fa430f860d14a612146278b4d10b61b6469c873d053a27149a49304938b27146b94a5394aa04ec05a8d0d169a216c36c8a5294ab02d46bf8a450fde187c30a860d15a212146278a670ce619d46c78a550b3e29ec97b8bc494cf04ec05a8d0d0fda1fa45be8a670dae2a02533cb7d016a2b44627860d0c3e29142428d7b14ce34e41cb861b0706362c29a892b073e10742b0859d02ae12d45bf82f92566361c26a84d1190e475c6ab4b7f849e0a7406f492b8fd61fa46b98a7b11da0a7412782f912561e525bec0b515a2313c306861f148a12146bd8a671a721fb43f48d8f169a2df41cf841d0ac212dc25a85070e761d04367829d1b0e092c26a826925f52df66b98a7b16d315d42074b4d816a291453a4ad1827602d46868a4517022b4433982cd14e92b4609d80b51a1a2e0414e8a671a724c1c95a4a67816a291409d8d0d237e216c53a41839b1e35ec3f486150c1a35cc2cf8a7b0aea2f2a05ac7ed0fd2060c05a86d92359294e1d0861b0c2a0e2c1c1820f256a07640cd8321000600840058005000e01f495685050216130a4e2ca7b049e4bc420749338632077205ac18302761fb43f587e9016a19cc36b878f0e7a1cec2b08507059a12dc68c40b583061fb43f480b50c5619d439e82cd138902d60c187ed0fd202d45298a671266141c166873d033e18bc5b4860d0c3e29142428ad1083a158400d84b718b52b6600d8c4695a307e45228a4f246524ce52981830fda1fa44994a67948a02d45f64a53816a04ec9a740b58306290c05a4a29873e2f9c20e40b594a60e7c0c18b2d027628a46988cfd1a32052c0018a670a0e2a8439b80b5159346f40874aa18fda1fa439e829d25d9299e3f687e90e824d64532c29d260d294e0c189c514870b345c049c58c2a18342cf861f148a11f409d87ef0fda348468e8d311a3234542ba845111be2f145e3864524de299a0c1c7eb0fd2294c33a89c503061b7456c4183938a29945298675030604ec1c583831a624a9c19081dd041e4b824e2caa116d229145298675073e271420e856115422fb45218aa988b2316c8f28c669487291452989c51542290c5f6860d0c3614d49208675073e10649ab8ad09543294c1cf89c51552) (q (ReplayFast.packedGroup 6 0x1d42091c15d024504860ae81208f931f843e447cb8fc21f2a3e3c7e10f8d022e0b0808a8e9f1f943a7409182c20242046c161011903960af80e48f531f8c3d4481b90aa206a41fc867107d212643888488c0b215c302484f90a21812426c84f0c09212e42686049073212c302437990720de241bc83706f129ee1cd91b8828b056c0a2414782b6051a047c161011d05260ad814894eb015496b4a738bd248da536c7e915b91ece3f587b294d31fac9684a5582d22baa527c169259529260088aba948b0e84543495f80262b9a405c161101523762d888dc92b30e6c93e492b87362cda429c39b10a5238e00791fa91c30e6c90e48d185d6485209bc165026d0efe1cd83be814305a4050413582ca04d2099c165026504e60b2813888330e7c20c46cb8fde1b2a364c7ef0d911b1e3f786c6877b0e6c1de43c387360f0a260c3a1098112fe1d084be87770e6c1dd43d7873a0f5a1eac39d07a9130e1d084c2898b0e842624415873e105220ec39f0839105e1cf841688370e7c20d47b78fd61eda3b6c7ed0ed91f763f487dc8ed71fb43b547698fda1da23b3c7ed0ecd055e0b181568fb71fa43ed47d98fd21f623ebc7e90fad1f563f487d48f6b1fac3da47b18fd61ec2414c39b105121ee1a19224906b0f6c32541a7834e0de441a881f90ce207a432c79b0f2d20ee1bc8605245220ea41ec5cd087d20c64188378900b0de441e883a8e6f052c03f448781260182240c56115bd0f661ce847907b10e5e12792f5096d060e049807c8277121c3058480816b04ec8d7813b074202d43f587e9030619cc36e878f0c6215842cb8635072e35cc8db8d56872f060c33980b502760e8436e86310c6e1fa43f5878f0b2e187c522860d08fa1584925876f0fde1fb45908737100a293c1cb8507079e0f6c0dd8668872f04ec3f486730fd61b743c7859b0c1a0e0c1cb8157016a0e8431886330c6a186c30a84c101b203a428248059786367239bc3950716083c00181d9009e02020c1c0b5148a060c39b8d831b1e362c3dd80e310ca201239bc183016a1cdc31288048e6f02d40c188d102760e84306861f148a1cdc2428419072a2e841c5887b07064d241908a4891a302d40c18ba110f6183430f8a450e6e12144718a4f11c218d4319892b11a224d60fc88f492570e2c1c882930c2a187c21f83950706353c6d38cf71ad63744134842315e5238e306861f148a121405a87eb0c2a372c6ce8c5f14f6238431a8633087e35846e284230f3a2e52470c8050169234656a924090f7060c49a813a900304342d24737830604ec1d080b500061cdc5c0820f14da0354400418382760e8405a8a450306360c6c78d8b26021eec37080e310ca1cdc31848658c664c9a0c1c13b0742291430f860d072a0e2c1c181830cea21ec432848504424d244ac48658276060c43283a10cea29d2432c383072221ec16781830cea04ec1d080b5072a0e2c4328599064207740ed807b0006037c00284bd0c6218dc0fb4865830619d409d83a110c921ee0c1867502760e8405a86e10c6218d43198cd705f2000c37083a10c36185400385050986158400e8d31177634920c1c737148a21ec0c1801b1635060e5228383072a088430a860d030624cc2d24183816a04ec1d086e10c6218d4319861b0c2a060a43dc61f148a183423e813b074218541c8838311a20b3c47188e10b49209643d882491c70e0c1c888d1059e187c522860d08fa04ec1d088e111c523b63dd8da691c7187c522860d08fa2344476892b07060e2c190895f16660a9c69888e31a29257e6ea8da311c71144471492b803a33f2476c38307220b3c5228d211b962ad46a48b1705f2472a470d31b0005234609d83a1016a186c30a860d0dc218c431a863319ae0c642d281838006499c261413b816a1fb43f587e90c2a183409d867323da060c36b895f25561e3c39e831f0b420b341cf8c20830704ec33991ed016a29143f587e9072e187c30d860d070614d40c188d11a7223b41cf8a69090a10742ce815716fe0be4470879091db04ec0c188d1148a362c33991ed1a72186c30685350ede187c23e91a11256313a468c13b0ce6291430f860d11a20e7c52a8a69090a10742b08aa9027619cc53480b5030647b4476829d15b24c1c33987ef0fda1fac3f4879103ba189c0cb866291db29a4306861f148a121430d853511d929a605a8a010305299e21d81f694ab02d40c18a4517da280610788f58376066a468c0b50306186c3068535027619cc3b78a450fde1fb43f587e90c3e185423e91a111a2293c47a85a1063e1e440ee86270cc6065c476c8ed248123d60c1813b0ce602d43f587e90f1e2386313880491a32cf40c1c61b0c1a14d409d867323da291430f839107060b3c0c18d831a72362c68682a7133e23449a5847d11da2cec344871d164d060e09d867323da0e0c1c882cf0c36183429a8a450c3e060c1cf88e1090a107499f8d211a5a310c22c88ec91c3060c09d867323da0e0c1c882cf0c36183429a80b51632267c5398d19237a19cc3f787ed0fd61fa43c792090c4e112c33083db079d060e09d876f003a2c8209dc0b5148a1fbc3f5861f0c1a0e441c5813b1b06363c5008b2d1a7223d45d08ce114aa060c242839f0cea4b246c3829304d21e740718b0d0d122bfa0c1c13b14aa313c6bd8a01165a34e46c78a451b06) (ReplayFast.packedGroup 6 0x1dbc3f687eb0cf21e7433b8a9d1b3e073c3b88ba927b249e438949d19812190c249876f07b61fb43f487df0c3e18543068ae50cf21e843d1879d0cee48546cf8ab9039e4a7c54584451b26167c263803d00b62fdc4e885790ad6048c25992010a72212a572c6b71b3a190c3b783db0c821fb43f586150c1a2a0c54584c70dde367c94f859f17ea4bc400583bf083e1a140ef93e7031a2b94130824d1a814f9e1ca839126fb46640e54a8ba6fa2a2a90ac76f0fda185430687710cf21e746cf929f1b26167c5568a51242a48c29f2cd05133e35aa9f1cd25133e3742541c3db0fda1fac54286470c862a0a9f0c26f02e14f7e0b78ce2a74f4e9c9d28d64a7bb02d49edc39d16394e969d28d5d09aa31fa94ac0b5236a1854306859f252a16829ecc6150c1a12e42cf53d7858206729eac7910f1e0c742d053d38e8e367a9e8c40f1b3e35649da8d92a43f029490f53cf8fda1fac5fa877316c94a8e9518ccc98b711cc00d8c5aa79b077c0b953cb8e8e1c929a1c6dd26852f6e07186ed17b509261d684d119d609246a253c98a5213129e3c7ed0fd61fa41d6817309a21bac376939b17fd4f163f787e908d61aaa9e1c3db27414f060d093bf83be05ba9decc330f7630da9ddc61b0c2a12e427d53b98342068c0cd8d18a76f134425853b589a20eac98d84b0a767109420553b190de212a40ac85910294ebe086804d00f94eb626383aa849309a41244a8b8c3e18540058a8aa7570c7c0ee53a99b5213446de53a7a74a36c42698c98a74b134426c8c8ca74714cc92153a18a660f5a9cfc02f07a931d65a68c74a73b0fdc330539b9b6a1eec6dc539987220e2c1488270993f327c3dd8c9aa72f370c3dd8dbea72b14cc3a05393a50603929c8c0d501054e3e3b8840e9ae736646b983dd1ab14e360d181a1033634829c5c093000a00da959cdbd2566370a1bbc6a90fb905860b0884f109a1fd494d808f06ee49929c4c13502720cfc06553878b924e1619c8138a70716f42d25381846a1b2a9bfc36b02ad4df6008923098971adc3414c499892312c311537b8e3e19329bcc6dd0b36130a9bbc7470c994dd6004818ca6e70f6c1eb53718f5221bc419536f8d6e192c38e8690a6db108c970536b8c6e18c29b4c59b25154d9e2cd92fca6cb127491d4d0d83be34329b1c01d21c94d8600e8ee4a6bf006c851535da59647129adc4d907594d661d0800299830cf41178398985f141c3924c2d985e30b41cc4cbf998232fc1cc53578e8e19429aac1c50c6e00240c45353854e06529a8c2a704954d3e3a386f0a697128c91d53418a6a036299ec429084638fa99dc4d11ec14ce621484231c594cde11d86caa66b035c2a88534a66703a4065533188a6102a997c01d1d314cb624e83d4a65706c40cd5223a4461f2a993c28104b52f862bb8be08387070c143c287153d4c8e26393218ac212d298fc4d915cd4c76259931b87b6141c1eb5317859e035a986c40b0cf61a52470c3fd11c14c06294924907ae126c980530580363ab2980c3d725160fcc95652fd8a524a2a97dc6dd0986130428a92ac94db1e5c3c8836914d94bde3cc878f06761eda97ac2e90ed14bbe95b83ef083e308a976c01d20d14b8620685610986131c1d652d780363aa2969c3ef25a314a41eb52cb88964922962c42317854b0e0529264a57b002c1df52b980160f0a957c00b07794ab62c0858d0c454aae3cb87b706f61f72953c4eb09814a2e36e84c4978747142258bc2a50f19ac90e528183720ad40ce527d88a2102a93ac4a30d9549be24e86caa49709843895241843a23d291bc66b165948a635b864e836b082c0da819aa44b043c0b2812b0c4548763688bb6a42b131c25a521180160f02901c3e907a91e561f683d48f271e54315879291c3002c47051fb88a20f3a8fbc3f707a947b640d83788553206c41742a385520a8c41d51e187ee0f5a8e5c3ed07ad4716211840aa373199433082f3235b153c3b451a1873618d43184d8f81d2362e00380389b0f1ee43c84d8387de0f5a6bfc01d2011355e2b0840c9a730fbc1ea4d0d83420622670c29d19af06840ce4cd58e8e1bca664c0cb0e2a15743b54cb5835e0672656c14b00f9321e21191dc98cf06bc0c44c5f8846313e2bb840c8fa31b4433587990f2e1f443d68398988f09ac1254ad38c7a2b4a145c28b031906ae0d5819a988706bc0cd4c21893a3082611cadd07a9308611f923a983b108c5f6c4d307592f9e0cd8be5834205ba5f0caa917a7103c575c50715d52f2e2bb91c907a92f260d0819a978f08740cd4bc387aa2efe1ed83a8977b11e41ea4b85868a1eda5bfc26704952df626a84b296bf07e40cf4b5d87b62d4622583d4969b134c2594b4384d2092a59ec2c1033d2cee36f8be0966f0b049294b338736000a596c39b0da24ae2594c00524592c9e26884b2964703a40634b218fee220a58dc3db07a92c5e17c8aa295f71e6c35a867e95d7112c9214ae788460eb2571c39d24e12b76225840a95b31b7c18e825c95a7005c0c64ad18da247e2567c12702252af6214840a9577108c1d44ab584c205ca554c577096d2a8e39584b70f7215843cc48658ac22192545c39b25892a1e2d892869503057490140e78a86039a438c00725a5219e3f292c290af002c957412582ba049242ac2eb242121463f68c1c8ea71f943a947518fca))) (q (ReplayFast.packedGroup 6 0xf5c92183b507b6112c6b5936f09a2370c3198dd095af0f6c55cc3a91ad52a2e3138b770169295e31386250fd61fa499449d18b32106a4e7c771142d26c64d892490169270e21d8418936326c429480b4936318a431384c5000616643068383016a11b41eb8157004e03624adc449083523e66e391b51b59204e3d3883a8ff3143c25946fb8dbe1fac3f486150c1a4f520c8c0b5020b0f6c08287f9032219ac66d844b0df61b4440983db0fd61fa41ca838b233223e418f87930ac2256c0ed88f703ed25766a593b51a69256e53d93d091f3267c6548d191796345247bc009245923be30f860d07ae0f5428384831436193614e8b80832319340c883db07aa112c8e292ef1ac119360c88813028a0f6c5a887ef0fda1adc30a860d0ce648cc32681f903424eac0cd899f0b4232a468c857717dd06461ce814507b6367435b8b5107ae141c90b86d71b4648cc326872903f206840c8819b1a29204e1ce87bd8dba485a37dc39d242d05163de80b5073a05142b0864311f61bec08280b507b61fe66d383d50896102c3dfc41f256e0cba37dc7eb0fd2485c3c991bf0da21b5c17c831f0df6267c69647bd816a0f6c1ea83d70c3e18348cc87a30906066c0cf8ad724591e8e30f860d2332083c241471f835e034c0ce46fb8e8e1c7c59244bb801206bc01c44b18012319a0e8cb1d09f9051632183db028a074433f414587b605140e8c41f257a041419780b5073a0742197cda7084635aa0e8c32f0846485c36886d703a23592197d2170da21b5c6cf81d18e8e298a0a2c40d020a369c32183db0c3e18540a2843f1516131c0e88d9f253e12d46c941d1898e1fb43f486e50e8e1ba46d186d70e7a1cec28381d10962364a0e8c7ef0fd61fa41c8838b097213b43c98b0704a20a520a2c1051b4e190c1ed86410fde1fb43f58ba7257a35cc6ac83d70a0e05146c986dd236a12e438793d31b4505163f687eb09624edc26391ef1b3d04161ed87ef0fda1fac30f86150c1a1dbc37d88fb065e1dc43ce8105028a074421f8ba70b3e12ec206929d1b3d12ee3f7861f0c2a10fc3068ba70b3e23ec3f687e9098e12ec9ec873b17461c741d68d6683a32a2c3d181d1098e0e8c94f87bd0a0e12c42068d928f7b23ec3f787ed0fd22f7c38e8813096a4be23d1c76f0c2a18342cf929f03a310346cf41458fde1fb430f8615175e111453d843e820b0cbc3ce86fb11f61dc43b9876f07b61fbc3f6841f0cfa04145f78b6b1562051452883be828b1854306859f0fda1fbc47b89b10fde1fb425d86d30ff22f52082c32f0cfa107c3ce86fb11f61dc43b783db0fde1854306838b07064af408280f30b4a23bc98a8aab064207340e892350c621b6c36a8a630f763712082c3db0df6107c19792bd0f3a23ec3f687eb020a17843de8a630f46108c0a289d11b3d1e8e47d938f1ab1051632083db0df6107c197867d257a23ec08287bd14c61e743f687eb0c3618542118d731b3e05cc1ce91b50d9e338c38791e309f904161ed841f065e4af417f87a30a8a12443d087df1096041490081448f47301c2118c0885ff32c465e41458c2a1dbc30683db0df623ec19787710f421e8c0a2859f0f3a19043f687eb05fe108c6b98d9f0da61c3c9ec83d685ff1854306859f11f61fbc3f687eb0fd235646b284290da61c3c09193d90e76270c38e8a62828b107c3f789c7257a048c21984291ab1041619787a10a8a1f7c248883910321fdc324867d083e1e7437d88fb0ee21dbc1ed87ef0c2a183417f88f90b3e4c5495e810514c628c43df814491f30cbc37d88fb0ee21fbc47c8105021228c41ad814491f3107c197879d0df623ec3b887730ede0f6c3f787ed0fd64c5495e8a630e3a2d6c25e93d90e1e2d5c3fcc3a51ac90bfe435876f0c2a183438d874f05c20b5c16d82ff235e167a17fc7ef07220e2c52b93151556256c5958b07016e094417f432f8df623ec3b787ef0fda1fac3ef86150c1a2fec2a288f90b3e2fc497885d7165e2db4079867f0d0212442d6832f139e04143fc8a3a865f05741978045244d1fe60ad835b0ff124de3f787eb0c2a1dbc306859f17e216b459780f311f6175c3f68bfb0fbe298c3df871f0e3a2cd45f480d301aa257451d815f0ff305143fc860491f31fac3f687ef0df62fec47c83db235e24dc31886d30cfe107c95e8a630e8e367c2118d64926f1bec1ed8a85235e19bc3f587ef11f223ec30f8615072a0e2c00191a7004200240fb8445277a24dc559804317612ab6002935893a3098436787108df727441ed86430df61adc33c879d0cee02d45568ab91b8e0f5422584090ee230bc1eb4ba9984602d255cc66f15ba336a556c0b5073a1dbc30a860d236a167c55692350cde466410b86310d9e2b92556c0b5236a0e743f687e91b8a36b436785750c622ab45fb81d1279d23f63dd87248df72744321876f07b619043f687eb0c3e18543068395072223f45418ab903be1adc33d8bb5087e2a2c00584c71752167c5fa85751b5a1bbc6d8866f233218c40e586fb03192ea6263861f0c2a1fac3f68bb5087e4a7c3778dc5246a466410b8ae59a4a00646314ab98c821adc342841f084610a495e87eb0fda2adc6b08c27072a0e440f7937c93a3190c32383db0c821fb43f5861f0c2a27446b98d59087e0e741eb8ab9176a19ec2198ab7185605bc0f78ce29573) (q (ReplayFast.packedGroup 6 0x29c63f787ed175e1b9c5cd4a5f8fde1fb43f58bb114c219145da4a59824e0192323ca8b0c8e07446ce8a5925ce004442d4a5994e236ec32386391b8a1d1c3f687eb14b20ec452f8dcb0f3a2a0c5c64a5f83a2367431386250fd61fa46ab878e94b329c46dd86470c7237143a3863d19de189c31287ef0fda1fac3f48bb514be2ebc3ce8a592719191e5388dbb03a236743f787ed0fd6187c30a8d61087e108c585863b1b8a1d1c5da8a5f175e19e43238a9d074e06043768af8961707446ce8d610846187c30a843f14e236ec3f787ed0fd633bc31f8ae70752131c541871304c205cc0b886790c922eba538c6351ac21fbc3f6866907b6074455d8d9c94b319e46e58a9d039a1e420e8c1d107160e5452c89b183ee092631491a283a32c3c31280b5278a07445858dcb049226c430d86150c7a18ec31b84fb14e12c3e31280b5278a074452c8179278233ba585c625016a4f1452c81d10c4e1fac3f4878f0f224cfc8df82f9039a34846a48a47033d29c63f787ed0fd635846e28dbb09a21e745eb8bd90c8a29c2547c1df0d0929663128a59278a02d252cc1d11362189430a860d016a076c5478d611616216c587841f0866106420d8c3308da168c52c810900c52c3e42d8007049207445478d6117da324a585c1d1151e358431282490c4e1fac3f4878f0ac2216c0038c93156f134c25a4a8f83a21fbc3f687eb07220e2c31e863919de37145b58ab71b9646fc6a4829304d22c3c5858679151d2ade5b581d10c72371431e8cef0c4a1fb43f5879d156e079c5bd843b18652dae0e886391b8a18d46dd874715172a2c6e34a89801a216e3148002876b191c0b74249936218940e88dad278a35ec3f487ef18b61aaa0e8c9b10c4a0ed40e881df151209243ce867d16a236c431c8b6b1ab9092654481d103be0ed43b789b10c4e18943f687e901c64e6c39e829d16da36c45ef86b70cf636a431a86371aba02d40ed885b05f209225efc3b503a2077c3128bde96db1fb43f48627076a1dbc4d88a8901c64e6c39e873b03a2077c31286e50c7218cc31d8b510d6e19fc20f81d9083246548c98a84951307440ef83b50c4a2a2435b8b6d17bf19fc20f8b7b83b6106c17c85610ef92db61da8a890d6e23ec3dd81d103be18943ce867d15b6373c31c8d6716d702d41d481d907b62d6e0fc83d516af112c9194adb8d6e23ec3b88b2e95130ed40e886270fda1fa456d8633151219e43ce88fb0f761dc45bd8dce95130ed407187bb0c2a2b6c319861b136218d427d81d10fde1fac5458dcf1ace13445eb867b0759216e0e881df076a1dbc4d886250c2a183442d8a8903b649ec9044a898c4a07440ef8b070c2a18d434386290c3e0e541c1846d04422a248d18448960f07e40ec4adb83a2077c1da862503b62b6c07187bb1b7e2a8631387e90fda1cec28382f91542351c18c877d0af2331256dc6270fda1fa433c88fb0f761dc45bd8dbe83a30ed45838b2b15b60ed44d88b0711f61adc071879d16a22cac0e786270fd21fb40e8873b0a0e18a430f86150c6a18cc6b28449169a2c7464c4b519b5218cc6d84b0793620ed4583862516a236a435b86830d02107c3ce8db10c7633ac20c844b0d2a05bc0fc93b896a326c41da8b070ede189430d86150c1a0e541c8838b070618d4319863709f635746d88ceb0f3a1a1420f8433083630b492381730b4632341308b35801a049c0664b0783a22c1c1da8b2f0ee21a12597c6270fd21fb45bd4b078c4e1fa43f681d10e76141c312841f237a106a0e8c3b513621894583841f08361dbc5838b2b27361eec2b081d11b9e1e7459786351ace4ed405a4b2f9b7e1adc34041d18c521fb43f5861b0c2a18e431d8d6719ea10cc0b98c3704c207443894b2b91f619dc0714b078fde1fb44ae87bb01c61e7456d86350c6618dc6b28cf302de4c2c1d44adb91f61adc3f687eb15b618e431d8d5f19da05cc1d68261098e1c4a56dc8fb01c61adc56d495d989636fc34286330f3a373a1dac7e90fd6189c31283b50f1e26c420d895d0c7a2c1c9a38b2b1ba925761da8625016a1fa43f586270f1e33e45bb895c96571fa43f586270c4a0ed43c780b50fda1cf414e920908da1a1c1ca838303b2076c11082f910b6295e1278d4e92bb0ed4312841b083e482422589b10fd21fac313878f1b7225740ef81e703b230e40fc843b246635ac6e183ad0c6613446e8495d9896370c31a86331ad64f1c6e843b59362189c3128a8b076a257452b8dd5160e33e418c81db04ba2c960ef8ab4960f36e43f787ed0c36185431e863b0c6e35ac27d8dd11b86134435b874717a925761da89b10c2a18348df85a2876b2a2c2b089b10c4e18943f587e90c2a18341da85a30f224cfc17c80b5160e2c9431a8b2b12ba3512595c6370c6a093c14e8b2b096e12d42838b2f27c6067432b83d6965f47042688cde965736c48e08cea964b2c94127824d053a2cac6da8d191b5236c40ce86b703424dda595c7ef0fda1fac25b84b516561adc47d87231b9e47543758bfa965736f46df91d50e46038a592cd4d1a8a351c6a584b70d6e1d1c28393730c952c1e3198b071a9a35146a384b70d6e141c47d83d70e3a20d2583c7ed0fd6093c126829d04c21c4c26384b51b6a34646d4819d0d6e06849bd88fa876b2a2c2b089b10c52295c6dc8dd5096e12d428393250006) (ReplayFast.packedGroup 6 0x1bac6c98bd107a2130203cc647065e1adc0e887ef0fda01e46cc86350cd22efc6ac40798c8e030c071832f0d161adc35d81a5016a06040e886270fda1fac3f487df0c3e183403c83b1172a2b345308bb509060f4403d82df0e762e9450f871d0a7617740ad835b19ea1d44430886d10f220143e481e512b90ec60e8861f0c2a0ec421f40798186038c323832f0d1606940e887ed0fd6187c30a860d07c62f445da8ae9090610fc1dc8079006d0f8e3f787ed0cd2030c0e886290fd6187c30a83e316ea10fc1dc800287c7191c19786b71816030c07186b9034a02d41e287df0a8a0f9438c8b0b1b8610243e08565109d0cbe06181a5016a0f140e886270fde1fb43f587e917f62f3c53f82df065e1c6c39d83d10cd22e2454285451b321d44434871907c623b45d843e38922108c1f1432f8c3e07443f587ef018606945e787ed17f6038c05a81810c8e185434686390c6610fc5d88a630f761c741978be914ba464c2118a851abd1a360e887ef0fd60e541c588ed176223bc346803d085207dc67181e7156523be3f587ed0fde2fec07181d10c7e298c334871d07a22fa2346c3ef0d1923b60e8861f0c2a111421f83b1007a1a3631a8a850d19030e05a81810fde1fb406188ed14e218fa476c8ed0c3e074430a80c3087e191c31988ef0d6e19dc0e78a4116164e5a520c64711de1adc31986770c3e074430a80c3087e073c37280b50c4e18943f687eb0fd21cec8da92950a0e2d443c793031b8523be47788ed034a2b2a477c8fb0c6623b430f81d10c2a030c21f81a5016a191c3f787ed11de4e5c52081d10f761dc4531840891df23ec319861f03a2185421f87ef0c1a46d42cf88ef1abe370c2118771174d23be30a81d10c1a46d42cf86270fd21fb439d88fb0c3e10fc3f788ef0ee229066b5832f150523be3f788ef178923b605a81d10c8e23b48da8a411b26369c3ce8d9f0c662b6c6cc48ef87a229e2476c64703a2368c47786331b321adc47d88ed14bb18cc3f487eb0c4a189c3c8864703a236640d2923303f2066c5d68d1491df07440c08ce3018635643f787ed1549030e05a818103a21fbc3f686350c7229740618d991b3e1e746d38a411b461d1c53e91bb07de23bc68a4a418fd21fac31286270f1e15840e887ed0e7646d428384b71b25030e52e88fb0c72069405a8647018629045658dd094831eec3b88dcf236a2cbc6d840c38c8e060405a81a50c6a18e452e8ab10f3a2b2c67c923303f218a43f787ed0c3618540cd8d31034629f49bb86e70dd237545378a41236a030c27f4acb8fd21fac3138625163d2ac60e886270c4a1fbc3f587e907220e2c6768dbd0f3a370c3c891bf063e351c149899f04d2347457e87a30335297631c8635034a074432386270c4a1fac3f486b70cee36646de879d1b861e3c2b08408834b06942258d3901691a3653d8c30834b191c0e887ef0fd6187c30a843f034a073c3468689176106960d28629072a0e441c58383084610a48d1923c8d1b191c30f81d10c2a10fc558818115f2069422b868d089602d43f7839507220e2c1c18a5d15960f541ed8b0f16360ea466e4b1b8c3e185430d860d03460ea4624820f1a092c3e1d48d5e95f302d43f787ed14e30fdc33447c58fe621320d2c647089602d40c081d10fde1fac6048ce314e2038c34485e114fe0f541ed83ef1ab206941fb8d98885f07449d68d58834b1fbc3f5861f03a2185421f8bb1085610bc3f68bfb05be19040d2863f275a1b943f587ed0fde2fec07187df17ae1c4c2a082610fee1814435874f0f8a05cc0f2880494e3112c05a8d390c8e074430f8615087e29c4558c689261d29c60e8818119c635643f787ed14e22a966cf863f0cd20f6c1d4867d02e61bb41d54a7183a2356430f8615087e112c3f787ed0c663664538867d150729745d78649075129c60e88d590302338c05a87ed0fd605cc1308713098e2c6c1d54331a596103a0c0c1d10c6e18ec31e86470662366435b818114bf36646cf8d590fde1fb43f5861f0c3618545fd8a850e8e100c6d191b51b2613ec2688bd68303074431e8d590c3e1854907863b1b3e18dc6cc86b714be10cc61586270c4a1fbc3f687eb0fd219f43ce8da70f1e2ac40e886371b3218ec6cf863d0c4e1fbc3f687e90e8e1ba43738da30e764eec58081811549297e3f787ed14be2ebc52e86e70c920e9a198c61f03a2185490786370c7618f432386270c4a1fbc3f687eb0fd20cc46de8d5f0846073c57c8a831b7e1eec6e1878f16162ec45d78a710e3a4eec5d14b0b8fd21fac31386250f1e1584344840895f3074431b8b8b08152a0e31387e90fda1cec283863d0c6e357c31d91b51b524ea425943318c7618f40e887ef0fda1fac30a860d0d6e0cc42118d65016a2be45fd874714c646d45418d5d1ad6167c2ba8bf095f30e441ca8383084618f41c58429247a18ec6b281d10fde1fb433e879d065e2a0c5318747156307bc5584a838fd21fac31286270f1e15843f6873b236a141c25b8d5c86631adc47d861f03a2185490786370c7618f431387ef0fda1fa43ef861b14be2ebc52e82df0c922dc42018a83181a2be45cd85410b6a0cc46e7874f0e7621ac8c98b930bc211343fb433185be1eec3e28c4b0662089c9b84af99aca2a2e26383a695071fbc3f68baf0c3618543a38a710dce13ec8da83a71acd))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0457a4181885e0e541c58181034b00240fb41818302073c05a839d02fa01e450f8a4103ce485c33981db063e1e340c881a514ba328c2bb8cea834b1fbc3f681a494bb01e405a839d242e1b448df867303b60c7c92a86d702fa29742bb8ca917424a8a520c1cf0fda2a745208a5d816a0e7403c91bf242e19cc0ed8d450dae0be45358db494831fb454e81cf02fa02d41ce8079237e485c33981db0dae0be418f878d032215dc5498a6b19a1287e1ca839107160e0c61680b5073a05f403c92170ce6076c18f878d143e30620c0c0b502fa01e40c04a1f8aee06424edc09300b926c626a84b4933f17941ad9238820b038c05a80790fde1fb43308b73020a370a4aec50716f924de03c87bc92571b5c90b48fb936e287407a8b4491f3258c4ed80f913b123be1348b088c8f024c01a44878ce60c7c0ed431d80f21fb43f5861b0c2a0e441c5829b05221b4418e92f288571ba457a43e387c62c021d8c6b71b590c763f587e90b360c743c943a780f21fbc3f6939c839f2cac0e741918fde1fac0c88a9b155e19dc555419183be1fbc3f5919b0761038e3f687ef00f2038c33083f70169060695b818081c702d421591b5090e01e40c884ad02fa1fb43f580e3074e4be46e784230da62a2c38743a781c610ac2438b41074e02d41ce8079233248d433782170c621b4c57243a781c610ac2438079032205f43f687eb1b8a4a7c369870f1ac2131c21183a681c71e7407180b5085646d4243807911de191c35b87bb0cfe107c95b8a628c8f02d4215848700f20644256876f0c2a183447c87470ca24d3c37781a104c2131c47d8d490dc2191c12e48fb84c201e41358269192633bc009818a91df01e40c880b5236a0e743f787e907220e0c8cc92350cde085c31886ab0dc20b3c5e680e30fda1fac3a38b39171a1c8c1e88bea890f02d421591b51b7e23bc6de879d01c61eec24348ef816a10ac8da8dbf073a05f403c861f0c2a4a7c369843f1abe18c4211866f039e1eec6dd44879b76466491a8d1d042e121a215c42b000a10ba215c17d085623bc30f8615088a05f42068181085212d403c84c71256256461a84d5182923be1ca839107160e0c8e38c2c8857187c30a844502fa1fbc3f5839507220e2c1c185751b5230b421481cf0ee22ec435b840b1b5a112c21548ed816a01e495b47c18846357237dd1e7248510ae3378cda82fb02d403c861f0c2a05f46ac92b714f611120bec42b19c61bec6ce817d1b3201e40c883a9245210cc0d088ec885705f46cc807903221fb43f587c11b3e10ac1d483ab0cfa131c925817288571f046cf861f0c2a0e8c21f86fb1b3a05f46cc86b700f206443f787eb176210ac1d587eb0fda1fbc5fd861f0c2a10fc5d88079098e150438786d30d9e1b4449b8da68f830e8c37d8d9d02fa366435b807903221b941d592290c961b9c0d08a5e82fb4a4c6ac817d1742338c03c87ef0fda19841ed866303421fac0b7817107520eac130867b0cfa131c3898bfb0dd6367a37dd19902fb4bac0be86fb03f201e43f787ed0f8219841ea8d99089611e49198d9c8f831f046ce83db25d6345403c83ef07ee35646cc83a9245210cc0d091bb11db4a8461547c182fa085c37dcd1523a201e43f787ed273a05f468a88ed1b3a36643e08da30df62ddc14e82c50c56350498381dc91db1fbc3f492908f831adc47d87bb1b4e267c3d1c67327551c7629982ce8df71fb43f493948d1b01545c841d196ce03d44e5417da5be315a03cc1d102fa18943f787e900f21aac3468c5708f249fc975468d80f207440be919925bd05f6124817c8c8f0c642d284c2890f006462e41a5834a2eba1f1c679151905f631287e90c4e1fac0be8791063e18543f487eb0c4e18943c781d10c1a16843f780790d5a1aac1c883832332085c8df929502ae0b3c8fa43b18fde1fac96c417d876205f497181810c720f8c2148c3487c7060431c879d08520f8c00a842fa45a02d21f1c38307160e441ca8c1b03ee1fbc3f5829b182a09bc548867b16190ec631e817d03030e541c8838b070610a4954417d8fd218943f7807915ba1aaa0bdc2c101ad01e603c817b0052216a0bdc079034207440be817b03be05e49ef417b80f2074430f8615072a0e440bd843f241e18d40c081ca82f707440be8d9d00f206841d88c2b02f6338c0f2c1e702dd05ee0e8863d0c7618dc0bd8d591b3e366421986b703c90ec605a81d10c3e18341ea8483065f0014243417d82fa18dc31a8079034218941ca839107160e0c05a83d508960cbc0ec81f907620f8c66e930d02dd0f8e2118ba8876318d48e28d60865f05f431b832e82fb01e41ca839102fa18ec0e58181065f0e2c1ca89b0834b1fb43f58bb50cf22a720bec079034a05f442d41e58fde1fb43f58bb1175e1ba457b41a580f20e541c881cb0c7e0e2c0c08a7b03ed06060e88625016a0f543d181d8818715dc25a407983a2189c31287ef0fda191c0c080c301c60cbc35b8079083e19ec0d2866919da366421184291abe30c431c80111b7a0ef426392470dea323c130826909da351c6d486fb04ba370c5509396834b0cbc03c867b0c8e1adc05a8181034a108c21483f719da357c61886391b7a491c9ee8c8e834b0f6c19780790cf6191c06186b7034a02d40c081d10c4e1fb43f58ce31b3218d43198d591b3e10bc1d5817309a2) (q (ReplayFast.packedGroup 6 0x15743b643958df20d04318866b0f690e460ec835f03b50e2e2df85c5098501e603c8cc0870701e4980429980f21f4214bc079244909c603c92fa839f01e4956419180f24b320bfc079082105f603c885482ef01e4917415b80f2188a0a2c0790731041614c8385052d038e00280ef0c8d02d628783ce80f3038c0a28671268601e43f787ed016a04140ad939d1b51056e05a80e3028a19c45bc9343020a34641388dad00f20e7c90b86d11b621b5c6da83b10e8e4ddc32581a107b62d6c0cd4105839e051403c80e3073e485c36886d7016a09c43388b790c1a0e0c0828cd11b8e373c696815b02ae05f46df86b702fe05dc26384d51936256400a841f246219fc1ed86e70c9505de03c80e3073e051490b81050dae073c66883830c1a19c45bc8d2d02b6055c05a82711b8e05f46df86b70da2373c0bb8d4d02fe1fac3f484b3096a141c2b083d70f26106c1ed83b305f2107c0c891b082ff05dc0a286d71a9a1b446e780e30ce24d0c3f787ed0fd6186c30a84fb239a28b45eb8bd5096a1ba407d824c820b073c0a2807901c60e7c90b86d1016a09c4338876f0fde1fb40828dc527c605fc3c681db03ba077c0fc838b2566198c5d081a102de33ca1c5c14501c619c4625841f16ae10620bfc14500f2038c1cf92170da202d41388dc50ce2482420d844b083e05fc6de8c4b03be0764131c1f9246505fe0a2807901c60e7c90b86d1016a1fbc3f6866125260f6c92e415b80f2038c1cf8145242e02d4338817e820b01e4071839f028a485c3388b79016a05dc0828cfd02b605fe95a846d0f1a48220adc177016a041403c87ef0fda056c9ce8d4682b702d4082815b02ee0e0c0e7860d02ae038c0a2867104e2352403c839f242e1b449a187ef0fda186c30a86b70e8e2f5425984ff0a0e02f20adc17700f2131c26884d51a6a056c63c4105816a09c403c838b098e134426a81051ac2324c0adc015078104160bf82f90716133c26587eb028a1fa43c98561016a09c4071867103ba07e40ed81cf00f20e7c90b87ed0fbe18341ca8383096e0414283850d02ae0884921839108960c8c13191d50dd61a5434b8a3d0d721aec1a7815b10750e460a286d102ee1fb43f4824b053a1c8c390819d11a22c421c5c7eb028a1fa40bf82f926421e4a0bfc14500f2038c1cf92170da219c49a1861b0c2a0e2c3c6920908360e4427f817f0fda1fa412787230e422f6c126417f8c36185407181450ce24d0c03c839f242e1b4427f80b502fe0f4425993a7001648c21c8c0e3073e187c30a8003001a0054224438b8716093405a827101c60e7c134826b19de478c649438b8fd605143f487930ac202d437d87eb028a1fa43c9856101c619c40ee81f90896093c34b8723096d073e0a280e30fd61fa42ce831f0f2505fe3f687eb049a12cc375934c82ef038c0a28671073e01e49064145874e18ac071839f0c2a18341ca8383016a09c40bb81450dc2073c11081d91266168c0bf841a839f0e9c0a286e101c602d4315839f0c2a183423692090832168c00183190856076a082c0b501c611b4082920882ff10ac001417781c60e9c315839f072a0e2c0018145000a05fc0ed81f702ee4f5a0bfc0e3074e0e7c00181450dc20014315861f0c2a183418c85a30016256a0a2c0e3073e000c00280e3073e000c0058391074e05fc367838b01c60e7c001842f00120a4c36c81450fde187c30d861509f6112400393a7039e287c3ce929907c5287e3f787eb154e19ec5eb417f816a038c1d3839f000618ac30d861507160e0c50f81db064205fc37185990a5227441eb84bf0766141458e92ba82ff02d4071839f000601e4528817f002200349cc417f828a09c40bf93bd14ae33bc0f3800704e233bc6a48b831925295e0a287bb1a9a33d40f380071706327a528c0e314830e7c9364a1f81c60e7c00183950716002493b493783a228d2476c39f00051f060f381728f7f03dc4d7442f872a0e2c0d2442b94a2187c30a805908910e9e071839f00f20c7633a863085ff2b145638771158509c6071866d278906463278d0d0d050606236841c828b05f46e180b501c619d40a2841f083211b4635844b278a372c03c839f0c6248cc0fc81fb03ba34c417c819f053a095452b417d874e02d20a2c0b500f21fbc3f681451b8619849498ad6828b038c33a80b5278a372c35b8079073e18c43f787ed0c3e18540a291b50a521b4c6ea800307ae3744002874726322eba0a2c0e30cea02d49e28dcb1b72312c0ef81d903f248cc225841d020b490c2b091e681c702d41ce80e30302000a071c0b502fa038c08280790f7d04160be80e3020a05144768ab8820b05f408288ed01c605f456b414582fa038c03c87ef0fda0f6c0a286611b8505f605a839d085e060449b817c8303187c30a8445002210fa0bec42f02fa01e43f687eb0c36185430681810022003400784fd04e216840c882ff23de186c30a84fd274e36c4666857717310bfe30d861509fa1fb43f5839107161b949d2829b173e10ac5ce41918fd61fa430a860d04e216843c9842f0302003c006801101c605f403c842305fe1f049f28cdf0aee06440e691bf033e4e6469a829d16863592138c42f0302004430d8615001a13f4007817d00f21fbc3f5831d15b209c49d381cf084631fc6b28d3504d62c0433b8b02839f1fb43f58b9f173a) (ReplayFast.packedGroup 6 0x18841c986870d962d8c3448169124e08b43dd8163141e05944d48b6706660d6c0b389570fc205641c08c5d18c608840c78c67149a065c58a82d5106220ac1564c67845a0b7435b81a698c719d4343862107261b2c5b188d51782083c35b8c63003a346c9648d2898c735f49648d8898bb185c1c4876f0f6a24dc62d8b4f0c422d9c3078c5d090a083c3ce8d23003a36120a4c2d523da052262ec393070211b4110879d02c6059c6e68533059a037249bc16302ca1ddc3b9893698b7058c0b287710f7f1efc50a4c5782d205941c4839303ee004402f49c3997210a460b417f887600444e1841b16e605fc1df4c498ce61b742cb920906ee1e6261cc1f502b530de11781f6986b141c2594c3398663d3c26990609867134426a8f4298630c2c0ed4c2f841e066a616c66f0d5d15062a086e70e9d30ae3ec92870fb9309e33a841889eb0bbc383876c89e313c427a815a984b19bc10b81dc98430f5c24d9242983f0cf41484c1b8836126420e491f8632004c13f825704ba18ac313893303b6062c117836503da247a60cc4c70199305618c895a982717e43ec4c1185021b5438b4c0d873e4d242cc8c0b8c561312604c213040e0512603c70f05de1c5a5fdc25d05c6097a5fbc26717eb05cc12681df05f2076a5f8c67125ed295e1ae818d14ae2a7a3efc4990dba0e2c36e928b0fbe130a5f7c4e30a3212fa154c66d0839051e1a683090552051a5f5c3ed0c6a19925f4c65f08052f7e0fc8ad48e3b0e3c0b1838102ce035c38e80d88d571f3c3554bdb807600d400481ca97b30be41264bd782d2059c002803497ab141c06c4bd182c6059c16680d6979f188430b91a108912f360b4816300fd2f1630e81690c42059c019927300752f060b4816308da01fa5dfc79d09b209bc37a4bb182c6059c9634baf8eaa1c425d4c79d0d092e9e30e860f0c42185c62484d318b12406002890092ab499494d929692a70ccc3d449478c661d54333493f8daa096a480c901001630941c7838907260e0449f8009000e306c60983ab015205c249fc16902ce068401d490182d2058c0b28167120224fc4a38ba7175e2ea44aa8953032e00ea5d7c16302ce2eb25d3c16902ce2e9c01d4ba982d2058c5d44ba7983e058c0b3800718262e9c5d6c29d01ad1e263c487da974f06840b4816302ce2e9c4808947032a2ea60fc806d00fa30425d3c00b184a029c1d54ba585d60b8c0ce4ba382962b7c5d0c10d173f170c5c84b9d806600e42548a54973700e4019854d0952056a5ccc22d092e1b021a0c62f0c521c3c38a834105d605125cac2e10a920394946808e97270e6c1ce86110c26100a5c6c3a1073a2e2e2a68534971301b41ab814896f70e6c1ce860b0c12100a5bcc2e10e9d14963708b7b04be0d840ab852516f12dee370836701aa055c5bcc5ed09892dde2bc84b496eb067c0ce825b04be0d7c11882eb04fa05120fac5530a960f5a0f9c1f303ea05123d9c3410f652dce23684188d9b1b34996923a96e319b423984188ecf153c3b34b6d858e067a363c49d0d8d2dae0d780090c6e4cac0c584b1033a0d94171807896b700240d780368977002459c8033149e12ea595cb2b16af2d5c22b845921e92d5e883845321f52d461b785f902ad2d062e087b496730b9c0ce4b2f8f6a1c5a595cedd1daa114476b4ab383de2aca58fc2e902892ace0ec81db07222aca267c5cb099d2c6e1e384b6961f19d4586c36d06c60772585c67506ca0d740ee4b0986da0dda581c7930f321b443db44cf899e1ed4580c33b03b52bf62fa83690fb12be633a8af788324824574c3d5248629be2f38a6e95cb10941d44adb8be64dfa559c00f03de4a845538ab303192b663ce86f495af4ec43d44acd8aea12d2559c33515652b2e33781d8958f0c7c0894ac58ce60c7c3cb4ab98cea256c0ec835f156708c40a24ab18b9a2e42557c1c103112aae00481c103152a9e0f7800f25420bac0c64aa58be6055a54dc009035e2a6a550c21d033d2a762e2815a9537062419e818a888f14cc06d4443888e184c2214a9383da238c007833f03192a4639e87430a9e1db2546c5f50fb50dde2fa837695170bc406b4a8587ba0eaa541c20f0cde297652e92b494ff165c9454a7d83ba0cdc0ec4a7989824e0c2624a718cde1aca537c54d032129ae22b840e94c70c3c0ed4a618cea297e0ee8a5d833607641ae8a5785ca2562528c1dd12b20762516c5f70276120c24d80d507ad287e3378211143e0d840ec819f03360ad44ac4a1f8cde261610881dc92b719d40ed4959846e0cdc0a2491f85ca0512483c4d9075521561e8873a903705a40b38009103505ee0b1816702f521460b181650632043240dc1af006520460b481630fdf083c03e47ed8dc213023f5c211033d1fa625386c68fbf152c3e8c5ef02b51e363e7873a8df71ab43598c2103351be62cb841a8d771b7c12e404f8472013a32bc28104b1188e39992f48c3f153c3b546038bfe18043018773069e4dc230dc52b0db2130230ac2f310a10b6e16d86e90e9d18362f883690e721f62286c67503ba076419b823903ed133e1a287b48087010c0208045123d010e4c28043120d10be2a6855b01b510ae32b863088231a7436543e3a4761b2c1e7c7b50cd60f0690e87b6825b04b41d9c00d01890ec61668220874f2044932408990361fdc04481468733))) (q (ReplayFast.packedGroup 6 0x26043ee87c7029201b4037898f06ee26f20a4c68702c605944bb889d02b20524100899d0f3e263a3e3c16502d2242c0b189770282023a3cfc38f0726065c2dacad1039515060b281611396185c1c4845b8f6a1edc114c6d104510dd60b2861707121ed43db86d1113a080c114c6730f31080e30783810f064b24615416182c605944bb834d02d2242c32d86210f360ca40b089c905c215241ba87930a8219041018229044a08b44c4898f138e1a8499b42038f361e4c2a482e10fc605940b4890b02c625dc307815907022014418886d1086217c41287510e361f74343893723fe271c34f86a1137a263c2f1806f08b6007410145418f360b842a483750f261f8c0b281691216183c0ac862107260e0491d89c7045a125c402837910da1ffc94185410ea247fc38d86870fb915063cd879302ca0e4c310923b138e190c4da887710da05a448584970a920b843f1816312ee022c0ac867711f615043d486050dce1ba40a0880b016649922a0c5490c3a183c0b286210c2e0e043d285b516f226fc38d83af0fba10fc201846b05510dd63f1816502d2242c0b189770116183c0ac862107260e041ba87d912fe17942a086412476271c11686b7244515060b1816512ee17943f18169121605642a089c7045a125c402883b10da1e943a9454182c605944bb85e50fc605a448581590c420e4c36586870f9621fc44188850fe620143a982250f4a263c3fb86a3091e26f21bac7e302ca05a4485808b02c60564310871b06ea19043a8886110da21e44028229044a08b44c4898f138e4cdc35086870f8e25fa1bac71b01161f8c0b28169121618740b181590c42185c1c9923b1b82271c35b822d0c86191433b8679100a26d44c088fb1312221443687c70e9e150416d897f0dca26fc4cc88d1075e13ec36d825f0e7229120b0c3290fc61e6c0b1816512ee0d340b4890b0cb6022c30e838f02b218841c981610f2625fc1ba923b0ed61db46e089c70e361b9435b822d0f8e21f4442886f100a1ea416c85b513321c1c4df437582ca058c1ba89c70cee19e447d89890ae705a4310861702ce159c32f83fd23e200ca2b3c16907120e4c0b3803b006a071493b437582d2059c155c68b0cb200ea0b0c79b0c3a183c1c7838102c21f743ec87690cd61b443cb416182c6059c155408b8c1e058c1c081670ede022c3ec816105571cc439780dc82c3022c30b83890ede1ed40b1816502c20aac07d80f90eea25f2155c76f0c1e0e043ec871b0fb605a40b287bf0556159c1ba80f7120a125c24789ab0d3e268a2b3c2fd0a920b8430b83890ede1ed43d087e30ae6159c0b4815902ca18841c982ad0fee1904435923b0e9e1e7c41d85df01ee241411689aa8bbf05a40b18913045a2842155c61707121dbc3da87a105fa183c1c087db0fb21c6c2ef82aa8f7f058c0b28a1301ee26b23d0c16302ca1efa2efc16902ca0dd407b8357120a263424b86a113550dd60b481631226125c2478a110d3e282217ec16302ca059c49e80f712890aae1b883750ae6159c0ac85490fee21ac15541618ede183c1c0808b0fb21c6c30b83890f6a05a40b181590c420e4c0b38161247620ac17e8a0f124e2d9c4ab8b6516c61f8c19982e10a9208b42ef87f1101a201409f83039016046493242fd82d2058c0ac82fd0606196c07a8a33146a245c3d08a30905705a40ac816502ce26a44e589c9121625044e382fd06061e863f182e10a9208b440285df90da0aae3ce874e82c31dbc307838101161f6438d87db0c2e0e243da816302ca19040b0830505fa0c0c3d082ab139203d451942ab8cb61c6c0b4815902ca1f9417085490ea22184434886d10562164402894b055a2d6407a85e30bbe242c4de89c105560894354873913152d66343816902c6245c5cc822514621a844f1494b8d0e05a40b1893701ea245c5cc848f14621a7c51049378d0e05a40b2890b1732123c4e3869f13791e8630b83890ede1ed40b181650f8a1e844e547c581ea16ec51a465b82c605940b3894b01ea2502156c7e505c215243e2875082c31a1c0b4816302b205940b38a0f124e2d9c4d4895716ca1f8c2dd82e10a921d44434886b10b22e645b1869f169e178c24787f68117185c1c4876f0f6a05a40b1815902ca18841c9816712fe1f8449b8c5b141e249c5b389a912ae17942dd82ad0f9a08a4116822b044a4b945b18a4d05fe4cdc91d865b0cba1a8c5b28b3f169e152424a806f109e05843fa811901151f360b289a90c2e0e243b787b516ce16ec1998163141e17941ad816712ae05a449387e102b218841c98b59100a221443687cd0e3631745b1923b0c82318c5b28659167e12542a3883a98c7185c1c4876f0f6a2d9c0b389570a921e743a94c5d82b2201442f816712ae05a4493861d071e125c5cc883b0c8215243b58b6496b3058c50785e506b6059c4ab8169124e1f8430e838f02b20b7416a82e105b2293458a8b6515e21a2c5b1849718ba1dac27a871b0e662d543e68b590a6e2c8262ec6410cbe1b0459f885d0a8e1fda345c6210726196c91d42ad8c2e0e243b787b502c605944bf893718b626a45b385bb141e17941ad816712ae05a449387e10c1e056431083930d0e1b2c5b1868b092e1a2417f8b4f055a11f424180670ffa14f42a38b5907a22cfa41bc08f0fea20da156c61707121dbc3da893718b6) (q (ReplayFast.packedGroup 6 0xbf40ac8549028620e440c8b88828705941c486170b5e26bc0b087b4811f046c07380f70c1e05941c0808f0fba1f6c38d86d702861efc0a485af135e05863c1813e8293039c17e854905c205a40b280f7120a125c3f385d902b20e2430b87f710d61d3c37287b70bc1050e0b280f71132058c0b381418b6a0c1c06e408f82d2059407b8905092e1f9c44c85d905fa056435386a9134601bc09f808f0f7e0c1c4d3853d0ff9023e2a4808e827f059444c83890c2e16bc2d589af134a047e37b87b6811f05a40b28905092e08b43f381590c0a1fc4047411b82d2059407380f7120a226417e816306e60d6c09f835706a625fc4c6899b082216d44d587bf092e2e52073c16302ca0524507811b16c6039c1ad835712fe104456140e782ca05244d48163141e2354310839302362d8c365923b023a074419985bb0d0e059c4ab80e716ca1524170816102d2249c0458159023e25fc2f287cb110622143fb8805091e08945a786a31585047e31083930d9605a44938163141e0564208869f15862d3c11285e3091e20ea08ec3890c2e0f3a08dc1670292255c0738b650a920b840b08165135205a44938163141e056411684970282047408d811f251d05060b3895702d2249c0b18a0f027e2e5208ec141092e08b441d8379023a4a0c9324141845a050c0a083790ffe4a0c18140e782c2052446a816712ae05944d48169124e058c507808b0c3a0e3c0ac83890c2e177407382dd05aa0b645268b1515e21a2c2da8b6312fe125c2f282010f6e1da430a81d10e362cfc2dd8547133d08060b3895702ca26a40b18a0f02b21b94383870116aa07442db854315ad05860a488d502c6283c04581650712188430b83930fce1f843f18c0f16c625fc0e88783078248ea073c1490bf617740b0816712ae05944d48169124e058c507808b0c3a0e3c0ac83890c2e0e4c1bc8833252e1ffc941837110de207c59f8375149a039c5aa82010f6e1db40e886410cb206a45b1816b092e19e40488a97007a07da1bac1490bf617740b0808b06e917ee46a8163141e05941ad835312fe16d458a45dd82ca05244d48163141e0e2430b832b06662bc442181d086eb059c4ab8165135205a44938163141e18740ac837910664a0c4378371167e18541008b550a86202a1b8d2830ffe151c3cf42018dca1bfc0e885bb0f5105860b48927045608b4526868b16c50526045816902c605640b2865b029203d419388a7122e05842fd86010bfe150c29e85470a9228ac5178a1914660804183897f06e20dd4402822b045a275c3e38a3086eb18740b182dd05b2275c4f987070c290dc630e838f02c6221443b87c90e361da437286ff0e190c1e30e860f071e0e04397876b18561da2100c163114e05941a4834f13fa16d44bf416182c6052407a8169122e229c193865b01160e3c0ac8165071205844eb822b05ba0c1c4bf837114621f9c24b8201069227f42da8a330c8a0dd49478091014602943fd89f30fe6207c3a992690dca05ac14d437585ba08ac0b1816507120e4c01e803f023223e493281f7101205ac410926884030b74115837904021ffc1ba437182d2058c48b81590c420e4c365869f0822288404189e3091e4b741a58c01106d0c1e32d82dd02d2058c07a891704560c9c0ac862107261f841a78201100a0de408c88850ffe02442fe84970f9628c434386ca82c3058c0a480f502d2245c453865b011605640b283890c2e0584183837105aa0b8416c89fd146627cc3458a31092e16d44bf87310e361ccc51785dd0f92220c3fb87c510871c043db473182c6059407a88a70b6a25fc0b48917092e0c9c30e838f02b22f743b592f50f8a28d43c986410dca374c3d4887310ea21643fb87c3173116d630e860f071e0e04398876b18564bd2183c14901ea058c453808b02ca0c1c1a58349069e278c4fe897f032e104451885b5146a210c35486a710be2186307838f07021f6416786df0f2d217e3e78677241210346d248438c1e0e0442145b5832e0e3c1c4861707261ed43db8783040616d2421c7dd0fb620ae36b85e18ce61e5a208c62107261a843654307829203d40b0816902c6245c045815902ca0e24310861707260c1c112822d13c628c420886cb0f8e1a1c35186a1143228844bf8b03092a17843da87cb0f8a2c82183c14901ea05840b48163122e0c9c32d808b0c3a0564402929706f221dc94d87ff0f3e286441589f3060e28cc30a86e50e021f14386c7a914690c1e0a480f502c620ac4f9865b02d2245c0ac8161064e4a5c94d83790ffe1e7c50c87c7146220c4416880510ee0e2430b83070f6e1c344058a2a905705640a480f502c20c9c94b929b2586196a405c0a724c90c1e0a4832701ea022c0b181650f8a28d43d486e90cf21b944f988f911a2091418347c78c420e4c32e923a8f3f12542a0d26506eb0464048416182c61f9c3f28a310d1628ca0a4c65b02d2058c0ac81650712185c0b3897712160d340b089cb0f6e052438086ff133203244df832305b202a42a18c030402260434589c7045a2552100c22b12a9052630b838902ca05844e587b50f6e1b440b18977069a227432d8621072627241ba923b138e15043c18149064626643858630829305940b4890b092e08b42a482e10fca1b940b189770c1e05641c0880510620de443688250ffe1d4c5bc86450e36) (ReplayFast.packedGroup 6 0x259c30b83890f6a1b440b48903092e225c0b3893b0c1e05641c087dd0f061c6c31886f70dfa25cc064897b0b5602a415686b71921023e073805901f605940b180f9112e059c49d860f0712185c1c085d30bae15c42b685d512ea25fc4b8808f0fba1f6c39c873503a225a433886310f2e1edc384870b12e6259c06482590152091c63b408f82ca039c02c80f901f6058c44b83890c2e023c194832312fa259c3db811b8e160e52047c05901ce03ec07c816302ca175c4bf85d512e21aa44b2834b0d4a1a1c0b3893b112e174c4ba830712f60b840b48903011a25e424b822d011605648ff864312da0f4408f860d1b1a067c00e8d2e811b039c02c80f901f6058c0b2862107261b2c04685d70baa25fc34f8970811b039c02c80fb01f2023c046816302ca225c31083930d9648ec08e897d065216bc3f1864102d2059c04581590fee181442688751046203441f87a9023625b41f383a302c225ec345803a82c31b940b1816702ca24ec30e861705c21b9c932926b12e5046e372808f02c6059444b862107261b2c91d811d12fa19040b4890302ce24ec1c7838902361f1c4bd896105c21ba4115926912ce49940b580a30535023e0b1816702ca24ec2a3854912da046c4bd408d80b2058c07380fb01f2059444b862107261b2c91d811d12fa0ca43f1868702d2240c0b3893b011605642fe848f092a25c44b680a70d46046c4bf896512f60d3c11282e124450166073808b02d2058c0ac81650712188430b839305fa023c451896b122606a402c87bf05c202342fe8497091e284450486cb014e1a8c1f1868712fe277c3d08359044a0ccc911408d81ce0bf402c87bf0a920b840d4816302ca023c4b585b102d2244c04581590c420e4c046897f0bae1fdc302888302c21b2c34387cb06e60b720b0c0e705fa01643df854902b2058c0b2808f12d616c40d4808d12fe175c1a9408d81ce0bf402c87bf0a920b840d4816302ca023c4b585b102d2244c0ac862107260804302808d0d960c0a046c1a901ce0bf402c87bf0a92058c0b2808f12d616c40ac82010c0a20343f887f710d60b840b48913114618841c9832d14120d5491d84110c8204744ef87530f42089403886e70f3e0234505816114090d560b1808f0352039c17e80590f7e15240b2896b0b62056410083538c0a0b840b4830312250cb60d480e705fa01643df854902c60594047896b0b620564100860505c205a448980a70607177c16ec80d0fe21502100c0e700b21efc0b18165011e25ac2d882fd0ba615c42b685d5141a282410086a505571aa40ee411f8f9e187430783890c2e14d436e8797023e130a100c54902c605944b588a30c1e0e2430b83810fba1f6c38d873503a219c43cb86310f6e1c2c372870913d62de450580a524c50746307862108fa149c6c84141a5921edc3cb40a78c420e4c34f86ca80b306a40b1808f1146039c0b2814100b2029c2e985d7141a0c1c4bf41a982c6023c451808b02ca0e24310861707261f9c3f087e3181e28444bf8a152476080c3db405982c6023c0b2896b1146039c17e861d071e150c29e854714162834502830712fe046c2ef816100b21dac3b684f50e661bfc4f589fb0f420cb405282d906aa2a0202cc11b0bbe058c508814102d2244c30783890c420e4c0b386410cbe275416e80910ff61ffc40f885d03521b040b586870d1228241e8847d0cea256c20d81f700b200ca0b0c16302d2244c0b2896b0c42185c01e8041233a281a08dc6210726046a0a0c16302d2244c3108393092e12545088a050237196491d40a781ce058c0b2808f12d616c40b4891305fa056431083930fee212c3028875104648043f8880d014e284491d868b0cb22754502822b05ba1e7a053c0e702c60594047896b0b6205a448982fd011618741c783890c42185c35a822d02361b943db876d0f42190433b8679140e23e40538a0b028227ac16c92a50f3e00f48ce8a048283058c0b489130282052601e809082830e243108617072607dc224863702ea0ebc33240a782c605944b583890726029c376812513d600f40fb816b02ea275416e81a88237058c0b2896b0712185c4a98a150f6e1bfc3808a0b13d60b64405408f811e185c1c4845b023504fe3398b02823705040b4816501ce03dc482813f1356125c1168163011e25fc3f0811b0bb20bf404581590f421e4c2d78dc90cf219dc35b8983134237042b987bf05c2152441d87f70f4e21ac3a9414182d2059407380f7120a04fc4d58497045a058c047897f0fc2046c2ec82fd011618741c781590712185c34387cb1102220c42c86c10c82050c3da87a10b5e1fdc2a487bf02821db20a1c3890c2e19ac58141418dca21f4437888302b205942d787a90fee0cb42a189910e0e269209fc16302ca023c4bf87e1023605a407380f71132176417e808b0c420e4c0b386cb24761a1c320811d0f961e8443f8883110a16bc3f9813f05561efa09fc16902ca24140ac82e10a921d4c3fb87a7091e20144d182250d462632047c11b02d2059407380f7120a22642ec808b0c3a0e3c0b181590c420e4c04789ab0d9648ec208869f0d3204744c689a3010604fc3d0822500da123c63487e30f9e4a1c632876918c21efc3a4874b1025023e0b280e701ee22640b18167011e050c0a087be828705a40b280f7120a263424b87e70bb2)))) (q (q (ReplayFast.packedGroup 6 0x19dc30786210c2e0e04048811b141e228c50389df0ee202a450b411b8c1e058c310861707021dd43b988a7143a278c51b80a98fb21a9c35486cf0c6218e4904843e8123058c0b2811100b2334c053816903f2046c3ba8773122e28dc04880a91441046e0fc816302ca044402c8cd3014e05a450789130ee2024450b8a0901531a940ee40a782c60594088805919a6185c1c487b500e20234602860f071e0e4c1c08a35142a16c43bb8327147e1f6c3ec80a701520d2c1a4830113d2280c65586a90e7229149048cbf0aea32e2054c16302d22474116815906f2205c091803f00821a12053c16702c6254445582d505c2280c2da8a3c812307e40b4816308960242038c05902c6059408881690712188430b839300e21ed466980a70d9602a451a8a15123a1ddc51f84110d3e052404889e881530e4c31081630c2e0e2403887b500b205940888cd3014e48ec365860f07021e74665811b141e228c3b880a9142d046e307816307021dd43b988a7146e02a63ec86992591029e5088a310eea28ea038c16302ca044402c8071011e029c2088a230d52046a053c08f00e2058c05489e1014e2792054c08f00e2023402c816302ca04441c4861702ce04fc3358143029225344548a3b01521eda0a4c1630c420e4c91d869f114a047451341438cd61f3c0b181650222301430e838f02d205641c481670f3616ec19987970dbe1b443b48ccb02861a7c5048949122a28941a5822505c21ba41bc811f13dd050e19985bb071e05a40b181590712059c4a68a11123228e41a5822505c21ba41bc89f5023f205c08f413f811e01c402c816302ca044408dccc70f721a42047c3890c2e04fa038c08d00b2058c0b281110712185c047813f089605a40b186210726046c365923b0822020c61e8143123a01c44f4414382d2058c1c486170f6e050c03888870239050e45092868237112c0b48163123228ec3c1811b13ca024604180908237185c1c4816314761edc4548167129a1ee40b281f90d26331c054c11b0dee27d406480a518d9023e225805902c60594088860f07021e6c3c9808f198e1f7436b87970ce232e422b8bcd1879023e3cd879308961dbc02c816302ca044430e838f02d21f3c3358ccf0f2e1b7c3688cab0ed2023c61e8083082208746538861054e27fa047c16302ca044402c8ccb011a30140b480a9011e244c50880710822277a054c16902c6245c518841125b9023e19985bb071e058c0ac838902ce175404780a9091e0524208894313ce1524374884b028627720a4c3330b760e3c0b181590712059c4a68a390a921ba442589f50287480408fc29501460482054c16902c6243c2088918811f0ccc1c7816902c60e241a5807112361ba4488829501462374407882d0611023602c816302ca04440b48621072625ac4bb8897120602344bc86cb247604744be877519a61e4c208869f015102360b1816512ee25ac08880590c1e0e04046808f12fa1dd4669879301cf20ac3ee408f82c605940888059011a331c35b8cc3112e0e2430b87b50f6e080c09f408d82ca058c02c8111011a023c4be40a992ca020c4b8809180e230f2047c61707121ed433587b702ca058c44b81671276046c37b896712e603240548c6c811b1ad40b1816512ee25ac08880590c3a0e3c3cd87750cf2334c4b187930f9e19ac3cb8ccf0c4e1b7c3688769199625ec374874712ce022e66188d10cc5016630e838f02d2058c0ac81650712185c0b3808b01ce016407d80f91276240c04689790fce08b424b808f023e1a1c048897f02860d3c3da87cb12fa21f444088790b5e0ca4437885910721ea436085490dca19043b6897a8123047c343808f02ca039c02c80fb02d2058c07c8903011a25e424b87e7112e05641c4861702c202445cc885d0fee16bc2d5897d12e61ed43db87830ded0246073805901f603e40b0811f011e05940b48163120602344bc8497045a1f9c0b3893b011618741c781590712185c1c9864101221c6c3e787b512fa16bc1948679109621343fb88f910de1fcc3d486e50eda25ec170864505b60de44b08967069205d446889690586072a048c64102c205940b481631206125c11687e702ce24ec30e838f0ed625ec170864312da05940b481631206059c49d81590c42185c072880925361fd442680910b5a16ac01e896f233a25ca08fc08f02ca039c02c80fb02d2058c07c8903011a25e424b822d0fce225c0b3893b011618741c783890c42185c08f87b712fa16bc194814912fe1e4c1a78dc90cee1a2435b896f12e237040d485430a7a151c2a4897312ea25b44bd83af0ed2194c396843f082618c20d4c16302ce059449d861d02b220e441d887905aa0b843e4896912f61c6c97a414982ca039c02c80fb02c603e430b83890f6e25f42d7808f02d2240c0468979092e08b43f3860f02b218841c087dd0fb6058436b8797109e19c43fa867712de0524222416182ca058c44b8167127614f42a48975060e25ea08fc08f02ca039c02c80fb02d2058c07c8903011a25e424b822d0fce225c0b3893b01160564372811f12fa16bc19487a910ea1fdc2a1853d0a9225cc4ba897b0e0e0c1c4b3897f05b2180a08fc16501ce016407d816301f2225c1c486170f6a1b4408f870b242d047e30b83890f6a023c0b280e700b203ec0b180f9011a25e409f816502c6) (q (ReplayFast.packedGroup 6 0x77c0318c1703ce328402083890c2e039a037c04102c60594088805900e202a40378cd301161782037c16302ca044402c806f1942023c044804100e202a465c860f071e0e2430b839307021dbc3da811f023a1f6c337813f0742236c2ba8cbe823b04745d58777177104fe0b181650222016403880a900de3284342804102c6059408880590f3a47e4665411f8ede183c1c08b49152a234c525811d02f2482c3ed40e799a619cc2f08ad10f6d023e00481a102d2059c019406f8082058c0b2811100b201c405483890c2e01bc02c816302ca0444020808f0bc2334c04480710152039c342811d96961dc43b98b4481cf058c0b2811100b201c40548041011e1a0c35a85e10c1e0e043ed80e70fb1046e31987550cc1039e0b781a10122330c0d18ca7014f08440cd40918c661d54331408f82c60594088805900e202a404540898082058c0b2811100b201c43108617087e0e6c0448639011e485c669408f8c2e01c4310843f01120594222801102d201740ef8163022201644718ca100820e243b787b5011e32ac0b9863904c2099c38b84f918d9023e30b80710c4210fc0b28445002205a402e81df02c6044402c88e31942010455a825c81130594310861700e2111421f801102d201740ef81630222016402080a9071201be3db8ccb0bc2023a020c16302ca044402c8071015232e41c781690712188430b83930702010436b86cf0db61b643da8cd3199632ac65f879d0aea2eac22288e319420a4c4774041812218ac0b18165022201640388cb90152010430e838f0712188430b8ccf01ce1dbc58186d10dbe1b743c08ccb0ed232ac0538445023602240378bab0b6226e2044cccb0f4a022208dc5d90819029e0b4816511c632840ee82690422029a044cccb0f4e32ac1c08389071e0e4c65f861d02d2059430b811b0112305c471806319420a4c62b8269195e13ec2688af482370e3c0b4816507122424492892f069a1ba41848921023e20ba044c089168e01a40a340899956332c60281590e9202248e18985194d02261a6808880df332c0548c0502d205640b286210c2e01bc60b8445169226e45da8931069a0c9c3a48089811220bc184406f9956332c1c7816902ca0e244718ca10526077461282690d5230f457f806f1245039e0b18165022201643158cd30236332c0b181650222016403880a901ce2ea208dc60f07021f6402c816302ca0444669861707121ed4667807119720e3c1c986d30daa32fc655857502360244315816302ca044402c8071015204743b98a8f03b50476343816302ca044402c8169124e470c3e68ca7044a084417f411b80b2058c0b281111956333c048862b071e0e040ee8211194e0b3c1538b30812318ac0b18165022201640388cb90152183c1c783890c42185c1c983810d96331c08d87dd16061ed4669811d19961b4c048411d82c605940888059199e1eec03880a90082301430e838f02d21b943ce8ba90ed2274c5fe8bf912722dbc192803f17fe1ae43a48a8682370e4c1c7838907021b5c36c8cd3012332fc046c575081901c60b18165022201641c48617241219d40ee895b0896106c0fc81df083e01c404687b71996024408d86d7011d046e0b1816502220164663860f0712185c1c08ccf0fba2b545818cd28123058c0b2811100b21e5c047cba919a50236663867503ba07e4225839f011a18c431992331985023636886cf19a62b5466740718cea0774904816302ca044402c846b042232cc00e8ca6808301640b18165022201c4048808f00821e0c046839f02360aac904411b8c2e0e243db8cc70d6e080c661408d82c6059408880590122023c02080a90f060234073c1df03b502a665c816902ca107c4e1842300c6238c62b8cae811b0104045c79b0d09010604780910c1e0e04073808d00820c9c04787b9012201c40b1816502220164602861d071e05640b386870f9e19ac66787970c4e1b7c36e86d10ed2332c0458cc30e8e1afc35e8a33129e16c439393cb06920b542e9853d1075022e66583270d6a05a40b181670c82198c33080a9011628cc4a789f7123616c40528b99102a0482054ccab071e0e2413082930362029e9a88ca6811705a40b18167011628d448e895113f22e64052885d102e2372045c61d02c6185c33b86e90dce27b490d89f08083023c04880710d6a058c0b2811100b218741c780a70f9e19ac6678041142a1e5c33c86270dbe1b444ec87691996284c3748747011627aa020c0a90122029c335808f0f9e058c0b48913114601c4046805902ca044430e838f0712185c3db811d19861dac5098643140a04fc60b80410236281a09fc61d02d205943108a49083a11ac201411b8c42185c01e8b2d089102a604880a702c6059408880590712185c65c80a90f6e04fc08d8a06827f19ac2118b2d195d046e33586210c2e2cb421f40a980b2058c0b2811119720244053866b011e1f3c03881691226125c0468a0f0b62059c4a28c050c3a0e3c0ac83890c42185c1c98381142a1e5c19986770dba1b445038cbf0ed211142b48a13007a152491340a782c6228c047809100e2059408880590c1e0e0466387dd0d6e330c33986d70712185c0a0408f811e024602c816302ca0444307838119a6029c04887db01521dd43b98a368153273c507409182c60594088805919a6029c3ce8ccb00e2) (ReplayFast.packedGroup 6 0x245621283ac922714b4488c4752485243e2ce841a8e73081439c490b82ce0e240b2838f0526032239cc20d0e7124263cd8d86920b024c02f4235846a4782481c3d908f208745508bc7273e4e4247dc3f71795146e28d83f491f30a74130824a8bbb2f042ee48ef88da2f0457c48e389a64c743fd48d382da234a46ec1a12451234e3a286810f361c4a131c44b04c5234621981e7189522ae8aa863322a122a639f88a586d22a322eecb7308da1772364c6c90fd2090411f803691470ba43b648a184764d9244cc31703b9220e441824a82bf226431b815e91333f1c3198fca82bf18ec81540ad82ba057c05640f581ea4a14072489787920ea2444c4d10185221e00d8eb0910b0074820488399c220aa440c01d1fad21fe21192e890fb3e6c3198f9690f318ec31c8fbe90ef006c7594875803a410a439c43303ce012a3ccc7cf0f3121be0f3924690db04644cb413382660ce4435c34303b521a60198a4f00712186612821708e628a242fc4330759217611d923a90b30844621484d84ce3802421c43325d120fe0f3821117cd20ee13487c0906f006c74b470184221c040ec819b046e07da32cc4d90cb120ce2ce841c905f0074823482b84ce05c2411c41f25d119463a286509043006c00e8ec0810b02142f685a28f1711cc6128217083a1e2c359481f803a40f240cc1f90f45205e40b8f830c6a3ea240bc6330c723dfa40ac2cd19690ade15b819e902709840b84087810e00d2193c51f064d02c607080b0901f2044312880b841e29745c0457189a215c2404c2eb03950ed61da83a8900b0b340ce4397860a0e5a3ffc26b01611ff618291c08ff7134c1d547f78636076a3fac6070c2611f21dac3b50d051fce26884d31f1d1fc61ee816f25d219ec32747e78a9613f23efc62503e230c23e8c05d00c2173409b47cd8bd24e0a3e5c0e913762b6c06b4235a3ee06ec0cd819d05b608d23e4c33503b51f1e09380c68f8b14a48f047bf8c4e1894189825f06ca07723d4c293067e031a3d3c2ef0ed91e960b2816900b91e865d281448203045c080479f8aee2aa41e6840e8f030be43c081728f2f10642f485a28f1b06840b8478183be256a3a5c36500f119e633c8ea8825f04bc032445b86ba051221ec437087903ee209845a81f30d743a540f78c4e1e02073c0f701ce259c07c89f281cf03ec07340f793222bc407b89ea87eb0fd41eb478383f22f240b847818a2a07d42604773884649f23a8c41d18361f423a7c2b5151606723a5c35f033d1ce639c81448a0b181c30485048e931f3c3c74739856e1cd60db819c8e633a6c75084511d311c26260870909891cbe22893088e1b059c0b280c4846b0f4411a870c8dfb1bf474582671dbd1c361e88669093a1a8c36547098b7a1412383c36d0fb508d611a86688e03084453e457184d215c237fc12f09f51bf6134826f1cf91be613481d08def12cc360c50723c11afe0dd80a68d731f3c39e41d183a205c2355ccd702e11a9e161825a8d3f08440a3468b85e61db2344c2c104b519f6329873e8cf30074757465b803a3bd232cc26f0ae10fce1f9851d07ad195e11782208c8f13ec2ab80c48c8b1d1437946238b7a171420d461588461022301c0f10071180613493508bff003406545fd8a3213022fdc31b055517960ef8b068bc7496c73d45a9986a16a22efc44b23ed1776574841c869b165c1a687df083917662de815a8b6f003499945b5865a125c58f83268b63112c9d145a9a6e60eaa2d3c31904b9140e1fb93a08a03140c30885008ae709a40b84571875a1bd433e81728adb131c30d453d8aea108c29e4543803a3aa22a0c01d1d9914f62048b1b075113d62ba91b689770a743dc8742892f07c4100443d887a056a247c5a3008111ae182824c88b73a1426c8f12882713442698e8a882312d41d68561083e106a1f3c1a31df10f8e0f5820903b10f3e2358af887630d941d843c198920b521dec1af09750ebe31d8a568733297c0cf429980820a620b0c49902c10e5636992a686f308340cd437794c2067a0d5c20503550dd6002864681eb152407a43738b76254a1b8c63b18210d6e31c801509f248c21acc6e109890d5e33586aa86ab003452c435395062a821a6c6710df10d2e0b18a1e865b1b5c90343278dae1e32191c6d50cad0c761088a70860f0c6408a430387424d22092c5bb02490bfe33a841a823f0d8c08f42fd86de304a170c81b16d50b7617a839885b7153c31142d58cea0772156c6e104bd0aae370825c84b3172453a422d8b9e29a2115c39f063908961a282038b8e1ed2100c67314c507460d081a9033906c65d2825a83530a741254179866a0a6a0b0c6130c32126c1df83bd0c7213fa0acc30b181105262d486070b4d051e166819e82871b6c162825a82831b5438a413f8a8a190c3a8411f8f1604762f587da81eb0b843a840e781ea2662054c16302ce0362047c7970f261b5c1bb40898db214ac26240718db2149c262406f88e60aa2031c7bb0e5501663108617073e0e6c21f404180de02240b181650222016403880a902d20e2430b81df00c6305c020803f136e2684047876f0eea1ed44dc408f82c60594088805903be334c33981da8083058c0b2811100b202240b4807101522494496804102d20e2430b876f0eea1ed4498404182c60594088805900e202a404481691112))) (q (ReplayFast.packedGroup 6 0xd9c06d49e996aa40144f4914e96ab2d4c8b1857b200d2d4e2bb85752021212620385ad0afb212c424857c969f109496d4b4b846200ca09cc34300a22d2430981389693014452a4b4784660762255ca51033509062558240968b2d146ad8c8909b236ba5a2cb4518f613546b14b4589a2134c64a4b3f83de0752598c1e9037a06224eac31503b90ebe36a8281075d1ede1b389d48b9f0d0c0a2823716610d1e2e783470f6d2cc611c8032964303a45784b1f867e2e42273c4e7149d116e171845a96371b545ba474b85c61fdc3a59204962b0acc13a825a961f086c5b64b078c5e096c12e82e502ed2bfe26380ca95eb001c0748b9c95e3031406585c902712ba636a825c958716f42f5815a95433a74781857b1e2d082610a8208953b2a7454fca9f0aee15e489d4a9fa28615ec8984a9da0063fe42ba8ff695372a6c7e78fc50aea3f0a54dd2210af615e48394a2d945a17dc9bf819e952f423c7e4857b20ed2a5633a839f256a203c5a94a8f98721212545c675062608340ee4a87a14a10cc71849b7936e434c7ec857b218126de4db85790aea3f5a4dbc9b71fc52a0e37084c2949b188c52646a3893a1a8c9c04a818cea076253ac5bf0b49061e140863b030d29c6162874294df14ac16280de94c7298c0a4486b90d60432534ca69214e42b426a8f5494d329a499d8f5a94d3136426990ce94c7168c2df8c2694c308e402881f694bf07b413c81db0c56097252ec6e104b5296636d825e94af0c640ea4241848202823ecc31306361f621d7c3af04b9293e36984c2949b152c3a847498cd61d22525c2d3034d28fe51f92308eaf153c3ab87630aba036c06c8367059d1de62ba87789493306c922841c948b0b8c1748710947f0f0c53784c2947b17b406c4a3b8bd2056a51cd231077e152c54e4a37821a17b40894a3583f224ca519c633257d218e1478a9e8ea71d4c2be884910c526663198998931b0e7c4c64973873e25ca430c66d10c10d36338834c877b0e341de4a158c6628524f8c63313e10a2e009828a8f7b0e843de47f78ce61fda518c00b251128be0b38165018e31ca408c12702190cbe9e0832e841308240a246cd847e1b32405c811101528ae30686fa945310947324a27801239e215bc00700123d1210cc20f10220adc10c4a258c4a085c23981d9185a309c11d934a9447134c13380b29443129c99b4a1f873e19c490e41b98ce606e250ec39d24b528660e28009031526668fb83f713310866617820f0432294250bc0191d7928563678bae9427143c1d2c451096647ec1d2840a9423112c4e54a0f8a1e2d32506c01d20751e9633987a4941715dc55b4a09a0ea2804758435390220d4a503c50f164d12c6408820f256a30bc0ec8317036e25620dcc811041e4ad461781d9062e06e44ac43799536206c0d784b103d20de2487c671121d20ce3388832940b072417b4a03898e1c5a4ffc4d307950b262a5873e84330b2410c819e93fb128c36549fb8e7a1cfc2f8870686f30de40a249f98cce1b2e11f86ca93ef09a45fa49f580363af24f9c0191e0125564aa84b493e31b3c3aa870e92ab131c12689550ef927be2698b7693db0c148f443cb879612ca4f5c45124a127a62bc915893cf2c3c3eb49e5803a3e424f1c50f170d27863dd877886473aec56a8ebc857f0afc19149df8be21f524eec575156d276626c886c93af131c05949d585ca0b3a4e9c36f0fb9273e368921687eb14741fa49cb883a158455b490b8c3a185c27d890a8f0309a43c049c9908e144a4e3c2671056064c12549c384ce11aa4e0c57517a629da4dfc3db179526f62ba91ea9373172427e448f8702185c1c48321091d26de2bb90ca936b09ac23545e58bca05ba4d7c0191db926b61378ad8935717c43ed49a9a77e07524d3c4d3096a24ee49d83ac934b099c3c0c7810499268e61781a1105526861da8df8933f11b4921499d88962f7a4cdd3c3075122a6454873a93331d5408d8667047e49ba4cbc1390191254e2bc89529277158449d49918f361c5a145c1ed05151e8640d87a0931f0844337839893171b3c4c5498d8ce248624c5c7550e2926260fc82f905a9260e367920a9303460423c8f0a92ff07bc4af48558d361a94367811b0eaa21524bec7550e7525ee33981dc92f30064758497780323c0a112c715044a1c423d5c7150e221eac27e49758ce648724b9c67124191e8654d8c43035e12c40ce818b045e0d943d0497188f247da4b7c50700c525b61358ad892d72e9403c48a58e7e1cec452924292d319bc559496786c61f724b2c5cb0891258e40d8ce68f4b2acc0f787a492c3006476c49579bca03ec42f494380323aca496c92d028e250c9d185f726fd25563cd89548c9b19345d9495584c21c5a4a9c305262125460ef81d48a1b11cc10b850d0101253e00c8e80929b006476a494b84d641b24a4c0191df9251600c8ef492874e8c496807b028d0f6629983d89283006484a493d823221ca49dc41f05fd24e631385330e7d0db61b686a9151924de29383d69263068c4154735856a1cd21dac43303ce0ed2496c2cd0a6624b49d0492f89a216a2100c1ed040124b60ce803101b9249e00c8e90924b0cd414a4923846a18fa420c84107c9248613784d9016524765ae9228923743f431990f892332e94148447788ee11940ad491788ae4572441c2671105) (q (ReplayFast.packedGroup 6 0x5942d288ed034a256a0b2cd53008618743078bb502ce058c06c85350dc20e844288cb30ce6165c0d48d6f000e10943fb8c8303be46a201fc16902c60e241c9816717620364283922d007e059450e8a3100120ee45e481f712b50ee6021817b06360ee400c8d168773010c42883b918da2d3465743b9970e32745a68d68807f058c0b3804301ae03645d8839d02d2188430b8bcd00fa0f444808bc1179209540e681d3007e18c41dc844082cb059c0b180d90a0e2ec40b48c59143a28c461d8ba7096501660b4816500be016400140a980360f140548c0101520f14021817b02d2058c1c0801d188234a45e6807d125211cc225838f83f2347c56a8d2f06360f020d4c61d02d218840b384f7006610ac20140a9976a010e0548675073e010c0b4816302ce496c63b871d1a6603640d4803b071e2ec41e889cb1a8506a60b381630086035c0548675035207640cb88008e3b02a42d0c00b11d906a602180a90352290466c41a98152010c1c4839302d606a45ce81f683532e245338d328153010c0b48163015231143f7871d125102a602181a9195602a45cc41a992ba183c30b80f3035216824aec0431a7a058c0b38bb919560364283838f17622aa46a1490b88ae49421c7c16300860e3c67d81690fde242a494c60f02d2058c3108bcd00fa085c23e438f8086063c1c7490b972a311240dc4d310bd200667d838f8e3a2f1a10ec38f07120e4c1c08d1718ea34020d4c04301532ec45ca4043975e010c0d4816702c603642958bb10c1e059430b8bd50152010410e880110360e241c988ed24ee256a10ec0410ac231341c083c11ade08745d5840e843b19cc4c240a982ce058c53280d6808706a402186210c3a2b245d880a9080613da021c1a9176202a40b4816302ce2ebc06b804312c601f2021c1a901522ec45e28009000e06845e8403f82d2059402189b3125200fc54c40a997ae06a45d8816307120e4c0b38ad101522ebc06b84bd053a257400480050376066c10e81f70ce64c1c0ed421d843a0e84307816302ca185c2d2810d05f2074c3188633121525762cc829d0012001c4ae4ad1835209141c7816902c60e040b380d7006603640dd8ad097af2b240d4824507120e040208bb906421b749458673098614ac5eb81a90742091430e838f02d2058c30b838102ce035c16781bb243a499c0194bd783520e041c4824500822ee4190867315922ec430e816902c618841c981670806035c5d6803b10362f5c0cb81f703b12f56122838f02d2058c1c081670fde4c5a5e8c01b187620ac61f4bb982c605940874baf835209141c781630702059c05480d715a314ac1674ac9835228be1d091da876f0edc261495d8496093c17c80410b2e25741338c9d060a31b24aec38f07120e4c1c08cf7060a3282485c01b18c2470461f448f85f22eea0d4c1a9091e2b245e88bb8891f2b44564848f035209140b1816712ba035c1668a2f175e00544854baf871e0e241c9838124c128be0d48ad112ba2b240b1816701ae0b3400e8bdf145d2eb61c781690726059c5ed4ad18352123c5648bd1003a348a564c1a9078a30024b1c1971789123e0d483c51802123c5e881a91772058c0b380d90a0e2b22247c48f073609145f3448f83520f1460086210c3a06a41e28ad108060e3c0b481630726059c06b82cd091e18ec0e5803a891f0914247898d02c6059c06b82cd12c52b460b1816701ae0b34122848f0c661b44115896382ce058c06c850703522f7400e8baf096d06a60b1816701ae2f541cf8bf917fe320c0d48963048a0e3c0b1838902ce300436780d90a0e1ccc564848f0ce22b441488bad098e134c38a86391aa5300630e860f02c6059c9a04bd597fe258c0b1816717aa35bc5648aa919652ffe0d4896302c6059c06b80d90a0e0e7412283890726000c564848f14ca2f243388ad124ee076a564c16302ca2b225f3cbe7091d2fe60b2816717f22ff600380c697f32f7c4b1470d800e1c320d4c963048a05940b381a9121600540638bdf898e2eb60b18167186a03620d4c9630352320c64b816302ce035c06c829d0a0e2eb45a18c6e975b0e7425984d1259e31f20d4c2450352099c1358cf11b0a206c38e41a982c6059c0d480d692bb058c0b3895d01b1258e0b181671aee2eb41ce896324b6322a4b1cbdf0496099c4b1490b8c3a185c27d816502ce031c009890a97cf18e44e7448f8c1e123a5efc2450e392f760b1816701ae036416685331a2e00746bb4bd3976214ac6c44bc98c1e058c0b28617008204342d04bb582c6059c5da4bc7803a34da5dcc01d1a2d2ed616280d697572ed46b78bab1b012ed622984591b352ebe6888d170aee329a5d5c45108ae31325cec16902ca001402f4b998c1e058c0b28617021e043418f859e94cf0e241c98a6697132e241cf80030746188430b9345000a0e241c981f6972b006c69b4b898746188430b843e8e931b5c3a444f782d2059c01a421d8c1e05a40b1862100fa01fc10e847c89e713cc27b815a943318dc50c4b798db6096a5bac6d5264d13fe2e284fe835b06b40ce4b738c6a199a5b7c557033e0dac0a24141850218ec0a04b6b8bd60d625b3c2c30aad187e3b5861f0aaa13022abc19d0462067a2a8c5510aae13023d3c54f0f4d1a9e36d86a696cb19ac9374b6386ca0d7c1be837b05360a4436a825e96b3) (ReplayFast.packedGroup 6 0xe341bf86730725256631a800b23c2238495b91f70a9617142f7895902b524de1f68936985b0d740c6818b05ca0e22164c63d0f41021e2aa82c8808f021c023416182c2480a615c52f08d20f4a614c26b26a1305e1cd91da98270e7c58e4c118636300e12e8c0304bd13ce2f784f28a2f1b6426184c10afe145c0ad4c0f89c617f2606c5f30bee3032558c115021e0ce45584c098736475a602c4572765300e17182d512b62c2c03c4a6d85c60b3c1bd829284a709441298a6c98030af4189825697ff004c145818b031a08dc0a248638026218a5fcc62d0c52076c0ec818d155e08c457c4beb955e082456544f3802a0efc918849909e52f9e166814726fe037a5efcb6d058e0dac06b4bdd800e03a45edc039006612a420147a98f52032a5ebc6270a561cfa12cd3790b36121c18f825902252f260ed81d9062a0c345e44bd5863e30925e9c42517852f4621983a8979f0ad40a24ac78b3a2b1a5e6d06904d2457a344c6270b321a24262421d8c4e14ac10e861a979308140a240c7a712031a515c21114561faa344c6270c4a166432a84c281ef189c07b84c484f703a4313827b0d11265e2ff8996978f165c2614bc586b219545414525821614945374bc184be095c315817d03b52ee62148ba8976b09745fd807897631b7c92986170b4d2ebe3e7866b0d592eb624b8476824716ec1998122975717a42414ba786420d7c0ec4b018f620d145804b9d89ca4ae4272862709852e6e31a91df17d60bcc8d691ca973314bc3814b958a9a056a5c4c35d07112dbe19d81448c8f0e841cd80010c8e03325acc3a1073e17ac2cf4b478bee17bc06c403f807e2dd258dcc370f4523a619b8841862e0512373c6e711821ba447446e78dda1b9c46346438da613bc260413f8c86210409f4aff8bda055a3b8c5ef01bd175e2ae82f50ed116be3f185af0bae1dc456b4a3d8a4228f440e4af9866a0d7c0a2473985821ce257bc3650e1909ee5d282c104f6173e2e780d695a3098457f408f8cea20cc3d1859d063e023a564c62523712b0e1c3837b03b6075433782209573054c0a5807b03ba29f419045d9983614a41e7846d08d212fc31185d895674364134909a9533052c06b4a8f8a9e036a533c5f30a6929962f980d694b3006477f446388c6056a52ac561022529465ac8156949b30cc82d908309b23d22090d2c10241292600c8ed2947f09bc6f94a3b9e72099c7f84a399472099c137911a94733ea41348f6e946303c40a249cba5820dca1d3c14b021904961d38124909317542458848937f0054276871c936717a4921498f82960362085ca6f0a5606a4085835887e749249e4852904e20fcc2f487cd1842160c0ad49858bda17cc1ac4969859a14cc4b4496b8632097a435c30d10d525a61ce83d724be0672349c6b70d25258e07480d892bb06cc0db81448f331b5c335879892b312641fc83be925317bc1df84990e051f3626087cd0989247e36984eb0e392406915825e90a30e141758af09003152c29a47f78ce217723a8c45316d11c7638e84c086af126c25383568e97097c12d80f9066a05121d7c627279214a407b403f807e0eba39cc03f16351c7601f8a3e8e1b00fc4b54209807e0822381c03f147113ce01f84f28cab00fc5264621807e292230ec03f0ea1185e01f874a8c1f00fc561445b807e116a255c03f0955176601f8a8e8b9f00fc5b745b5807e173a2d1c03f131d159e01f896889ef00fc55944f1807e2bda23bc03f0e71110601f8476869b00fc1a6443d807e10f2215c03f0b690f3e01f83ce87a300fc278417f807e05fa0acc03f02b10f0601f891e83e700fc0f94341807e0d021dcc03f17350e6601f8c08872700fc528438f807e2ae21c4c03f12b10e0e01f8af886ef00fc1bb4381807e0e6203cc03f00f109c601f838284ab00fc13841cf807e073a0c8c03f032105f601f817c82b700fc0ad4145807e051207bc03f248617a461084c101ee176210ec2cd033a1cfc32a82f30e0615543b641a9858a29620bdc03f0b7a13f42938c211476490a050c0a114aa2d1a041c365010505a62bb91c682cf001c476416584222b2a0b1c39d139d02a600988ec80b31b5c39f40438dbe0c6c12f404186360ab201fc0a900862144307861700b2168c01f804080b3059c0b180d900b2007400c816917622f4c6c68c4d179a01f410b844b03f22b546c0403f82c6059c02180d704aa00fc1ed84f7000a05ec5d681650cea2f3c20d4165808605ec01f83db175a18745da860f02ce058c06c853523ee112c02c801910a2059462c8c3d24a2314a0b2c04302f600fc1ed8bad0c3a2ed4307816702c6036429a91f7089605a403e821703f2059410e81a91b4a366c56a8da0843b010c5da8db71b562b546d941a9937e00fa0b2c043176a21446678cd315aa331a054c043007e0f6c0bd8bad0ace1fda02cc04302f600fc5da8d2902ce058c06c861d0c1e05a41c080591a1214d400d83c918822f3403e892908e60e3a02cc04302f600fc1ed84f70016001c0b3816301b2141c5d8821c807f00fc0028058807f010c30e860f02c6059c01f8bb501b214d41d091db0086059c0b180d7015230a40b282510e1a02a4021816702c60be46a9861d0c1e2ed406c85350dc2320c0d493ad098506a60218851196606962b091e882cb010c3078c2910a20e2430b83930082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x422688c52b1aae320a5cfcd5700e102ee0a580d715be043412b80bb067e2e7a366c25b0c5e496a32ec65d0d99343600c90429943162c6504cf399e6385a684d0a71a0b00647744d0186ca0d741bf837b03ee075267ec1a1185d33ee55a898a96e3108c3424a8f85062ba23b4c6450e7505760ae85bb15ad175e3b485d7151d13fe36887ad0e210efe91884ff077d021601280da80df2dc403784730b7e4bfc0424cf9875e14a492487bd04561f3267bd0b10aea429a669c9e919ee1fcc669915e99ef44947bc89b122552be6103821300f22be40ed4aa581ae2a9406d41bd801207a40de4cf5840a0c2c0a247a78f4e1cf2637c0191bbd2ff626c8c6e936703a45fe452f8a5e26ca677c2c519dd303e0d08c0e99e700646ec4cf18c5249b2677c44705ba24e2676c00719d70a0c99947858aba1c4a30fc627098618cc12e87850c3d1a6600393328c1f006400e8de086e71b6426084c5074218cc964897d023a1d54270869906e6183a57ec319184918363068afd2485303e6078bdc99cf2ad40654ce389a20f2a670c4c72665337e06593870189337600288ec83630b040d847bf8c4e18943df86a48e6704d42e184e68c3f1b842608a5d0e260ba4399861e9937326c12d4b6f86be2dba66dc2eb15f133660f88ac28bb70d1461b451185da01e21e3c5db078e14e42884cd785ca0bac52e4cd389b23e22668c95d03351d2e31382e705da096a393c2c30361155e3a387268363155c31381b10e952e662798b98999f11c40ad4ccd803a3f02665c01d2095331e237815a998b006474a4cc380323a7a59cc2f11671330666091170af6440a660c5770af2443265fc24b053a24760cf819d03f2068448e92328fd30a9c5bf45e58bca0652363c7e90d8e0f5265ec5ef02c2120a65cc579136132ce91981f9070132c62d18ffc995f18cc11a4cab96d23e12654c36100f9329e00c8eea93fb199c4fe866093f327e43304ca3974e076a650c57f02b5327e314925a92030814074886886d3108c57383a9098e0f6c480411d8eaa25f439f83690239327629993a312c603a42fb8a509937317412f4233845e08cc3e84c9992f6125c1cc4c97859a037a647c25d185a2de25ccc00b1b060fbc0b08b98987f0a2443846fb86fe1bea5e3c6e5191d124e0078c3e827f124c09f442b87c610aa090c333024113ce1f784f294e31b6c5384a8d801a2a324bec6cf12f90b2600582c897131b745e34b3180122cc252fc30b14bd1e9600787a48f4300243d0498b8c66262a5b9c2e517111e1619d878493a717e44e943e38cde0f8a3d5c6d10f551b2e39f85f10e79046e1df8c5902361d5430586cb16e532561338eb699270dac1b280d6992312743594545803a3e3a11ec23d028904fe2a2813e98c301fc23d8c60991f272c26a84d921d1322e04a8144947f00747c640f5854e03d2403c94b21fa201c828484d9916213451f8e189393176c4e44c8d85ca0bc406d437387fe1982090c3730b7604824a5c94b04ce09a47c7494b92963d120e7c1cf2515272629c83c7091a20e64e488388b2b16540ad4c6188ce056a4b3c5f112cd2ed600e8ff495f7007480345858bd2161422e815a920327c457d811a8e8331842c7815a823f0b140d4852b023e1b843a146a9808217ee30b85fa8d4b0c644998bb503b5197e1ce82c50db606a4352863089d3160c27484be8177095c05d890080b34e849d18533059a051c40280df0cbe0dac3a086a900b113be13b827d028904261418ae90c8613bc2dc80c90bfe04242e1938499170914426826b04d237ba644c6b70cfd320e36c84c483e705140f981bd837a061244bc425112e102a63fc6db0632300a63ec3dd245131ee312862b0ce608b43884c79870a07c45e4423b84760242546c12700b901669d1853300b22a343a04b8583b61e4c2e58b8498331d14325491f8c72247a12cc3a104b2000a423c04b075a045c60c4803908e200a07cc0f9028931de2d985ab11b5235646188d5048e233a3f0c7e1247d31d61b381448abb157417a876a98e70bcc9ba81ca8de309a437849cb9eda3dcc2688f66909b389c4268e4a8f0b1e145a041239396048a632c6e105823192637c26f19a931b621a815a98d70f744834c5b8f36316a00ac01511d931a62758a4e98cf11749014c6584b6317415649ab8e7e1cf41b189aa98bb0cd407c855718b912e631a89be8767049c1d94109897204240644c63871a46b43128ac9047e199a630c4c50986148629084e502b526b626a89ac98bb2e940a24c5b956a1c5a62cd2310236128c1e84c578a3e14c40ad47058c4e1cfc382825a98a7118420c4c4d87ae00c40ce43b78c7213ac36983bb076e48c25c5c14b24b11a9e9278adf06722e4213dc015137603a4353827b14ca2e2c91844758a0e26ea231c47508c513ce6c184f307a9173e00380e901960a3414485ce98930a0c0a14c45850624fa57bc627033a062c0cd8af703111bee57c836b0219086e10d86fb06d2067a621c39d23c531062119330987f216c3d242af88ae48ca0d6c2af035930f61398078982317b49bf4b678dbe304213ac2b104ea095a58ac13d0a0e037a353c6db162a1a9c1618b6704be2be40cf4c3b8a4e30e62628c3389821e269218c210bd216f40fa815a8d4b18ac92187430bea0d8c352878888b70cd422d45119072211c2884c318462) (q (ReplayFast.packedGroup 6 0x198a3a9cc871fbd198e9628fff1f7e3f4c30080431fc90b2616484f9a58a016216fc39d12e90b261388ff881ef131c34e40b181ae2b6c06d4059816201641648ff7016203dc40a805881ef03dc80d82df2032134427c87f9200913e647b805885bf016431d87a10161016660b8fc31fee0b7c7fb866300b2401427c87f12029016605880590ea6405c48189130a662f9a3a9d01501620b3448e405980b202c2331c0b103422012161c6db0586326a27cc4f9037602c227cc80501610b7e7e182df2032198c0d084f88cc703dc058857127ae3fa216fd01b05be13e627c9017016205bc0ef816489f302c40f28e0f09f2401463e801b202a280474d44f981ee0e7458e88e31e610b7e05881a105be029c80b42df81ee32dc65d84f90cc6401428782df202a2a141ee92e9099202d442484b685bf03dc28786e50162190455f829d0ff212dc3958729099213343e182df0ea5198e27c901d0da20684058839d033a0a7433190151a96485a331c6330cc51e260cd819d03f20a7456a8aeb00c513e605887bb09f24054381c1a1033606740fc829d25a913e605880f7157e0a7403185070a1e4784802435b851e0d6c01884f882c3002c1f781608a5b002c6c7803901de0efa0b0c3d702c214b438147878a6633bc32f40b1982e02c2333c27f18022ffa27cc01709f2032a058cfd70cce1e1c7e18d431fee03dc3d490190f123fa450e8f3104ce134c5bf829d0162111a3d4c92f01ed1e267fb82c501ee311479884d327860eaa333cfd70f0e22047e1901b1fae199c7f4839d054e2dfc92d8f308ccf3f5c333878791ee350a333cfc30cce3f5c6a18ff72032196450e8f308d37002401f46678d363fdc3338fd68d3703dc7fb84c709a633b4798466781ee00742d490048cc747848fb83f72562141c39487450cce19840e3869b16ca356210ec6d90742186c166821d19061d0c33186308ed31da4331c5eb0f0e4e0a07bc0f7202615ce1d0926c89c7004c13f8c2c81ef404c27186d90ae603dc80283a1190613042638663202a2a147fb839509be1e247eb88a30bd64e0c3c3821d0c61198e33187a886e70e841b992c90f0e25f21acc3590fda047c1628a6f065a2612271c4e30f53305c7fb44e3a036355c122891101ee401480983a30cc640541ee8d3720324d5c0d0819d056a138c6358f3089c7001c5ee80e909c61ea269bc57320261b4c9d684c08cc73f0c6ab8911157e0a7433190190cb23cc48098a1b8742496a331c5732026190c5bf8f308ae7404c29586632032406c2b98d371222141c1708a1b2029198e2b9863b0f4224422b9d0130a56198c80a8d370a0e406c6a285731a9d351650d90188ae7198c2b9469d84c24cca331cd451f86244469b85072026406c6ab81bb11ea198c5a190188cc70e8436986330c621ca43a286630cce1a741ff93809ab3405c031901c9aaf24448098c651fd134de69b8ff7145e404a6a7cff720263536369863909d6002c38e4d379a6e15ca6a2c52b202515ce07b9005202a404c1ee83a117a215ca69bc29d157e244607b8881910240123c4c0f71a8515ce8d18e0e81ef404c2b98789122203dc3d047898ae6404c7eb8911186640646918d372036186c3c480709a6f3fa438d8d3718523cc2619c6d318662072488c529202515ce6a68fe91a8a404c80a8fc30a52353c80c82690ae6490c22583d71a7a30e480d86dd203a1e0c80b8903161e24440ab8d5381b200c40534d4f8ae6190c4418f308ae73f5c29481a31a9e15cc80c4d4f8346190c4158f30888311041ea4d4d9a92404a6a5c3b50492383a6a4c6e11a8f14a461c4d458f8a404a3c1c78315a9350e00e9004985b297461682aa9a8318ec27b4d3d8db230ea69cc633256134de1d785290f4226ec4b18367059e21e61428aaa82bf066c9c0809082631b940af887902623f043148d359086468c702421b90fe3f02098c21b1d2209240984c4b88ae471210dc8790c4a17749628fc28263381443c84330dca057c31281311f92312c0ef8c051f860e0c13181d8826321e41e78fc3075e3f140988007183a3c9a098c3cf1f8621e4319862515ce006426384d31f763c9c10d8211164603a46688131018d317662e825a9a670c6c0d449658836306c4b246218dba112422284eb09be19c43108bf08367026c0d980329a6314a425f4b958bce2e5264acc951d1134be22893b282a3054403f4515803a201a220c515088133de67b90a48beb17d43ea4a5194a20362696c6d9098619546414d29953a2e644f440bb863202ea4c2c9852705228e39d88a30e85335e1c38220998f335c4e845178db2145c2c584c29817302c4e844158cda105422f8cc684070cec1014d25867a0a6c1c681f6999f11846674d238dc230e25cec5530a9a1fb23a0c57f1739106633684190836117c650452189ca14840e787410f9a0f4a690c79d2219347e3708c029a3b3e4c79783051ed12abe7c9879d1f1d02ae05586ed1f1d141626284bf0da61412492cad3155e249268dc4a10805005621d80151561335e31584c28c47079c6fc4011802223b21c4c6e10712300a1c7c15b0c46145a1c4ccd706160c4c1c4838e92cf19cc3c7c5e112ce1e3a1f4c3e9077612649014d19a5ee259c95549f987da18d44fc41018202033268bcc3712f531b621c8c6c9a2b309c2c282fe8deb136437a410981d2) (ReplayFast.packedGroup 6 0x13e457d46459226010402c89290f7a29d47ff86a91fca09a4125829d0c362f5c263864494eb016436b936c92533efc6668423173d244e020891312522bea52eccfb098e2b9a494c39d250e2662489c0410dae0dce2958373098903d62a480f487772b3426388e0876f13ac1db83950776179c53a46918c72086a220c45116d1010e36f844100850fa63e08e128437002c6c183ef12520f52020cc17008103de1f482548083016402080f72002400c7df8fd30436244c7fd8691073a2972577c2610d3129760d181e52346382a489d00320021ea4348c6cd1fe9086e07b90011fa63efc7fc821b176917ee3dd845113c21a4433b840884371f147fd81a31a8e14a41eb86d307b64d5c7ff40f78082016410d80f71fc233bc81c8575156e493479d93db1c2903de020821b00b203dc7f186cd13823f5207bc5fb0082086c02c84f901ee094c2ba86cd2012473c55b924d04c23cbc706800d19c212d207bc05904a615d455b924d0d9a3cbc706800d12263f9c25a80f726a1244e2ba8ab70d9a3cbc58b86330daa2a3c1418ae705f2131c4c8877c92070074797487b90f60f5a2dbc4c70b6d21ee2838a768f531b0453b45fb8082086c25680591f9e2a6c2fd8fc10d9b143c53b45fb956e493479393db1c09086e10d8fcd1fc240946778fe10f8a40b42fd81a3239e20ac1348f3b0a52190c81a45fb9a923fca10dc21b1fb20e8402c8fbb000617ec00386d31e5219647ef45fb8742468c5758e068437016410d890300b21b343d492c510f617ec36986628f53016414e87c510f617ec3698a6d003a3f9c8068ae7188e131c34c8f2e8d9b4d74666421b80821ea410d8fc5203e068c8e7816f03be1b347f582a726a6093c0fc82f903a91b36130893f204609bc3668f328437016410d92c512260e8452e86e104c22bac8e78adba346384a51dc6d315d5086e02c8fc710f63ef410d82a7147521ee43d8058947733e429486d313763f2c6238f268f53010402c87a912074b1457d47a992061f1402c87a9122700641d085fb0c561b4c48947a98f520162489c913265e0a9c92d81051476084c10b801d0fae402c80888070f762bba51dc1d903ba077c17c8173238228ea489cff12346496c7048f2b084a4d6a481cfc51092333243dc6e126d921269ae80588f531b842fdc3a115d6007448145e58756131c6984253803a4042045c52918650106020829d0f52022c7fd8fbf1fa6068c33985e481171ea402c808b205a108c9748bc3201d022e12987a9008201642fd808b0ea617ec04588491906198a424c29d073a320c4978ff116fe000c0038f3881170a74641808b1fb6307443f8f29143a3f52045c67310924b1460e887f076a3cbc7068b1d0c52022a424c9131afd17ee7dd8ccd073a24447e585fb19063ef22fdc39d1852496c793425384a63f8481287bd003a0ebc80742538f52010414e887b04a621247ec8fdf0bf62d0c7e8484980821ea443d825315b6311465b8849204532de1d78662988b01043d4887b04a62b6c313844095d710949704adb8f7a408c641884990922b6a481d1a31c19094e02c82531fb23f6c3de83af0e1721fc7ea42538da23114129890315d5094e33986d10636097413082e30e16094c13e8209279a075a622c7bd139e407c1ce81a30fe2401a43dcfbb1f8a1b7467c8ccc8f53010462287a920023efc7e9867310f63ffc65b86010c4e11047f2487b8ce60a743688d3919063fd47f2850f10f532de3008fe50dbe4ac45da47a980b232dc3d48fe112ea0e74677c01d201d32de02c8cb70ea62b9c26892c5197700748064cb7853a1b443198673190634e40458fd51fa2143c00d824f1d260e9417c8c251fb9022e33986d1084600745738fe7098e470c12582f904c2076c38b81df0115320e36f844098fb321c7e54c45988a3f4c7fc801d04e23fd2622c059188a26147ec4c4589f22bec30bc98500b1110618d861704b90b7e26385611505033622083d680830b7c020900f003a3f82020c2df00b201047e980cd1fa9232e7e9887f1fb503364c28fd90a1e0e947ee866b183a2b9c593801b1e52131c7ef8e93000e30fc07492591646085c61283610b6a0762020c0590082232c6668bb5003a010c8048be7019a0ed458e8e0c985b06846c748cb808201640218bb511962ffe00e8b17990e4032465c975003a033243dcb1723850336000862d1fce2f9c2118ae7054e092c8e188cb098e098417c80cd10f6076a5f3cc1d1e5d01065da8041199a2f9c31f87bd15b52f9e02c86d115d700749b6900695b7401c80f902303460f749ab4663803a402480691d31fcd01063318fbf1ff20e840208fe5054e19cc90e8b431ffd198e02c8ccd0086198c4ba8adb130a18048114adb9fd6261636e936c8cc70e8457d42df85be198c02c89851fa63074537ca1d1e5126161ce84f91ff63efc0d180431fca20ac79681e5163a382a489cfed054e244c368842323860be41d4931b1545244e7f686012055244609889ce8cc7198c7fc88818dba33e2331c2df1102198c7ed8fd9076a381c12487bc8cc7010c1ce86731092198c4e78903873a0ebc80f8feb03460ed44158e11163a3cca440cfc50f7a04c431f4849909209a40b881a30f86407a424cfeb0f870ebc3de4663873a408c36e83af0c610b7e02c82df0592198c80087a9990e40d2331c05905be))) (q (ReplayFast.packedGroup 6 0x2cf21f4c45716d10d3e98882f9135108d60dd88f5046a0fdc8fb86330d46199210ec12f095a01647df8fc1073a46dc4888a9a825f0104097821d1ff2271480f834f200e0f7400d8e9d06a630bc46e9020869f04bc4968040843b04bc020852b043904be02c812f069e2a247fc43b78dbe0b0462e8b3a869f04bc02c848b069e400481683b710fe403a1dbc05920020e8402085232062312c752880b0ada2e0431580d518710d3e24583a1025e010402c834f1f7e400c1db8ff518ca3f9425c8cb087270d2c0538b0f04221d3c1c943b79ff63efc8018041089e3f942918ffd123a1eec14e85570e061cac7ff882b0a0e0eda1a7c059091604bc02084e5069e31941f485a510fe3f9c9b686d308e9169643f901087d30e847f6900913561b4c81591a304d20fa21a7c0411a8e0d3c315880a8a47148c33780a70fd608441eb865d0c1a1ab22b6c7ef14b630ba291c66f145513961d08fc726ba34d47e0447588ea40341348246869f14a4968834f0696354a265c80f0f79122e36e804100b21ef440787c326da0b2474b444f98ca0102164c01b1fe9091e3c680a6825f010402c82c9089e04bc8128ff9200e409c21193311d3a0d4c245412f889e0b24097804100b20e8412390011fea400c63292811fca12e47fe866f04222c3c1c980a68973114456a8abd03f2382c0cd8b1d034220ac7964247889e0b24097804100b2091c8078369884628049988ea4848f01641b48c65048e108c99886bf091706ec47a8c2f03f21cc456a8ea0848f2b9c26386bf1fce11d480586d3149e13042b0850726220744123806286d34044211933106d111d67f3900b201a09a43c1845702e233f474c444f80b21f1409843b78c863cb21b4c1bb185e3a9a1a7c52924924b446108bab07b61792164c04100b20b241a78ff9200e108c0dc93311d390d3e16480410c2e3fd40dc883684a7006c7504131a58a3fe2097c04100b23efc7e68fc5025e3f3c0988fc104a63f24211933124823a42129c451126a2b52098c8491f7d04be30b8fbe80830164020813106d23f8c0978253076e11d47ef8fdb1fc615d4652871b0f3a12e47ea8441177602345b4848b084e113c3bc834f0fc21d3426586ee89732f5c7f144758c720e6c3488fd50882260c7ee43b7876e3f8c7ef857513623ca42ba808d096a107c2638852876f2e7c7f14253825e04c41b48fbb00823f6412984e50082191409742538db2094c8d084b91fbe0edc794412f80b204c40978fd30e164b147e9438b8ada2a12097c13100b20da4020812f1fa60e2c7ea853d1fc50e2e7f18fdb10aa26f47ef412f82623f6c7dd8fd300b20da40208fd90db211d47ef83591fa209a40b987c103be381c57384c709b23ca400684c10986148c2d2838b025d11d636c83a10c66482c08e4369982e04c41b48fd300b21c2c27c8fd286d304c47ed804106d211d47e9436980b219443a9836900b1194636b936d1fb104c660b81308bd712cc205841f098e4aba272c6d90c3614ac27284df098a17ac2d2464589d6186a2f5c5eb114514b6382878688eb18d41cd892a87b30ff429643b784de1b6430d852b0ed1094e36c863509d60edc4f883f9072a130c2e08b948263010402c86450cfa29d4098825307b23efc8018ffb1fca3ffc0d1882b04d211d21ecc05915b6198c5eb892f206d094e322813114ea010436782531f7e3fec7f281a310563cb45da83d9274222a41ed865084a7010433e864514ea01643d3825317ae1a72129c059258a094a3d3c4ad00b22a6c8db413194ea01040988fbf1ff6068c40981428263010436d8a750cfa191402c8131160e15d40d487a705f21ee43bf4b07a05e40dc2688787150a404256dc4ad153647ac7e5413194ea19f4020864500b204c456d8575156e050c1308283239e3cd256dc70504a504c636d84ad1f9e2a6c0988ab71e4e0a0c54782f90efa1e6c50184b494eb191433e84ad0082016453a8fbf153a400c56d8fe5160e3ffc13489b108eb092c796829d08ea29da583cb9f200521563aa86cf10aa22a256dc2c5176929d6322867d008201645838adb17fe01642ba8a7497ff01645ebc5b116d12c1e5838b9f959a29dc263850713e225f43cd87b90ef12c1e12989998c660e744c1899890ab1b3c69c8855274522a69d1853311512b6e00e8503202129d68f58cba92271b6c489467d808219f45da8d3d1ff119f602c867d14ea2a2680f887f258a401a4d5c3a115d621fc56d467d80b219140208a751f8a108c33e8feb07520da41ed902304d219640b88c2d1e6519f69629007204e108c1d4933106d20f6c74e9023175219640ef81e71e66384400391a3234e4e2c04981db03b2071c66d8b0700b90b1636d82c50a664e8433e865e823b1b64295811d0989244e0d482c513551da62638769098919160208645173e2f5c5da89131ff6068c1ce892b1a663f944158f2d03ca2a247054bd78a062ed25cfc645122601645cf84f90d3b35fc43f8ae7183a0ed479784c71c1a473c006869c87b30f6464e47058a660b14382865e973f0104322805909f20da45ff4a71839200ca197c32f2715244e7df8059199a0e74488c91118f9191632289131f8a2e7c57d47a782860b143d38a70973f407c0d181e516523842489c913176a29d602c80411253108c68843598a560d62489c0410dae351a322c6451ff2) (q (ReplayFast.packedGroup 6 0x3e1c4ac8f7a81ef007407b8a1b091503de00c848b01561aa429080f725a61b1207bc0f711c23b5474084eb04ce3bf4125819327c11aa600c848b0dba14843548ee51cfe3b4c038826726a23bc2354c5210d52006424587c30d8b3b5474089311df11aa6290801909161b741d080ab07e619cc76a8e8104ce1aa477e892123463782354d2c926a23bfa290c6a9091503de36e91a10c6a24dc1f6866b01ee13ac26f8b9b0a421b14937879482f719ac3e78c91175d01c696980710a4e146c0bd84c08ea714a44b1474d9f122ca46fd4731965238fa385c20911320512382c7cf0aee479c4be47039caa2ca489446bba2462ca4728448b803a122a351c1eb0289179614e8b148917122c2f2801916523bda2f2c019091602ac3518b2918be1792351cb291de9179653d8ee48917179424580191dee37944ac867d1e1d122e2f280ab00321a8c4ac848b0d7605a46ee8de7034620ac50e8dd68d773c1476b81a3143a20ac741448b92b21aec6f381a309151aee0b486ba8d7f068442b46bb92b202ac33e8f048d473bd40b48de089e70fb45e5416189e605822f2c0ab0bca3414637801902d23b9a2f2c6a3143a1792351c0ab00321a8c7428de523563c0a351c01901561a8c6f18c1d1bad1a8e62f80ab10363a0a34fc4d309a23e6a2f2c0ab01e6179400c860f1dea3bdc2128577000e03a425a84c71646031c2e185cd11b6496a2f2c0ab00323bd477b8a0b1d01101e1ce8e6912ea39b2055c34d0156101c33880191d66177497640ab81561a7c2ce890f1066179404740ab869a02ac203869f0ce2177457d469f99ba007404780ab080e006474e8e990b2e4bf22f2c31f0f46121c03d805b0221015e0018057249d176e4878ac700b6121a203ccdd003a101c2f285db0fee023c7e045db811e17944938407873e496c34f84070b3a243c0a58ab0880f00742f285db0146101c33885dd0d3d101e1cf84068bb71a7c2f286710bba19c42ed8b671fcd1a7e34f808f0bca19c41cf925b00322fdc73b45db97ee3cba047c59d063e1e8c24381150bb60534047469f873e496c2f2869f121e1674558814d0f46121c2ed808e8d3f2d9c66245e599ba00742d085e5015619c41cf925b0bba415c7a284d30d3b217c70e461792f6185c0ed45e58b4233742f280ab00323ab2322ceaf079e3ada310ce1d079e38922f2c39f000602ac0c78cf301560064003881b1cf1147620f91a88203131c2578100886b10d42e285970c4102ae00e80aa8493098442340ab99ba02ac33885dd01561644124839f0bca147468a841f18da00646ef925b03ce46a473f451d8156164428e45e58b2228742f2851d1a2a107c00c8bed1bae19f4743451d81e614740778a508bcb2874338839f243a47842838019095a03ec25940ab99ba179433180ab16ce092432285a10d3919160b386450d3d179666e8b6704921aec3388b2d0bca006430788ed0866001c5f68e808d3f1a8c72f40ab99ba02aa331c6710f1502ae1cf8671243a09245b380ab0dae468433190e5225620ec7274663873e1afc34f885e81572d9c1cf8671243a0924331839f16ce1afc321878122d60a9c0f384330d0a496c125885f0156012a321d25b0c851afe73087811c811aee4a6878112911a8e1cf85a124b644a440d8f8c8d3f496c3f9469d9c9e449c33ec1a303c9198e2d0839f21ca44b41538b7f0cbb496c7bc465197ee37da322c6430c8a39744988df68c8b206c4688f8a8c87390440d8f688c2f08bc110837b1a2d164623485912411180600c8ef68bcb006477242498ce20e7c2f2921d069a09244c689730c2e457c8b0860121ed185e3fb839f0ce225cc4c6921d12c2006478986011e2909261a6839f0bca092429185e5069a09241cf8671243a079c5b390f7179a05ca124c249073e19c490e87f716ce00647898de510763b622f2c34d0bca456c5b390f70346059c4158f888bcb1fdc00c8f0f0fee2d9c76c81a311da001c4158e848a47468c72d44e5842e2b2a258c4d31229122e18d88130d75101e00e925b1e5d0b2603c81dc84a707ec56a421d81aa055453c4041982e0102097c1b1043503e66318b648083010409780f9043a094c801892d1fea016434f84411ff9094e10e80f9008219cc10c8e97125a0b2210ec0f9025e010410e869f1486094c02c4299859a1f2a129c5a504a508760978059043a122c272421d81f2010402c892d0ce6086474c869f1896402a07cc12f095a087425880f92002143c14c8a9d096d0a66020812f043a12c407c86730036202c74b40f980b2010407c8299207201641b4c575081e0f3453b42998a1e1b341d2801b20660d4c75340f98082016407c887f06d240b207cc3b70a1e284c00d87f9164e12dc2638561036a03e474f8353205103e629181b91d4203e475141b587ba4ba420380b481f31b4431981b503a2098438a87170ec21eb407c82988b4b11441d283cb095e103a291ce9524823fba258c21d025e010402c8fcd09621b347e744b18ce6006c2588e9089730c3c668421d825e016410e848b1fea12e4272cb53236d12e60208059097240241db8fe7162e2f9c57383b50da2131c706800d000607443148c3f04c2332225cc05903723a6462586bf2015122e097804100b213e424589c12005122e33982351ff632c44058e9708ae32ca23ac2111679113e07482c10162) (ReplayFast.packedGroup 6 0x924398878d943a3dea398c9312265124600e84908a4f001c074852718621e32293c0e9000e2f746c786110a9a154c4c780c68923149c5948527015603dc1248491034620ac7c385ff801a024c074803318621e2c17585fe8a4f124412480ab0e6224c42938df88f1f0a741538f9d088f4e8401384468e630ed4248c077015645441ce8731015601dc6ca8d9704921dbc2488a1d1f2d124613384d3016612422ffc0e906ea17fc1ed93ac8f1b072c42882e517151da68d18e468e63468c7344249803a305c3b4878d04920e7402191a3143a1cc460e8df28493010c05582488f1b02ac07b8077008619f43c6470581ee02ac382478da20a1c148754479842e11e45de802301011da607b8043015643943b48e4100ee43e40d180ab21ea03dc0b781df000a024c24380610082107c6274769a1ea1c162128c4f081a0104361c5610c8f0c7c56f46038006009c4c7459597c20102293ca1d1cb113fe5ec8c24868b19cc5fb40cd803a448a03bc0f7019a149c3d1831f184a121c339925b00ee1654317839909fe21ac1a285b393a61e422cac4870f460c7c339925b0c5e01dc1cc8af9068a0d0c2f085890c8d01de00381c901e216cc019840107fe01dc0868115025216522d9c0070392180a27fc63304261d5404881c902fa13fc1cc45278a4e033407b831f0f4619cc05584f30b662ec400e8807068d16ce339831f0f4613cc60b848703be09642d9801d0c661b444e38f7908462b9c34284c718b516ce079876f003a16ca048c947144202422d9d123229e3e1c6b88d6d0921149e60b801d019a03dc18f82590f462ec433980ab09e643dc87a90e5183a3da2279d1f7165201ec43586168183000c060924e89d7493c2e486a6880f001c093890484e343dc12acb291c8909267218b2921e9033660b801d019903e636181f6819b092407b8271080e0e744b891f707ee47840668673008648748748795227d033623286dd019a149c12a858109ce171c3c780f91591101e1388249224a0e84021925b21ca271c7bc427181560104138824901ee19cc0218407073a25c48fb83f723c22ca490e8a1d0896119427584f3276621341a344f3a22639144908f6c880f02ac02082710492101c27983a12346496c36e8aeb138e37da279c0f70ed2396c33984f308461b440f38a5d22c2470c206868505f22192279cbcd068d101e02190f70742468c92d8e4123563da2138c24901ee02ac1389131224625c48fb83f723c21194275427181ee19cc1388245049202ac0208407073a25c48fb83f723c22ca490e8a1d08ca041409984eb1cce45d42808f9504d22762275c6dd019a149c12a85810b8e259a203d14f0742496c7c3914f074219045bf82a709d619644554271849202ac021910304e243d2124cc17003a092427980ab008203dc2d9866b042e30940ec8a7d05f21c1462f91c122560e7423c840700051c16055804101ee309417c866b0da234e43c68705238644b23c6c0ab0d77317c02045b38b661aec3c6879584d20d1a3c6c8fb22551aee4448c4f11f610943b48e608b6715dc37286d10ce634e462f8d511aaa44a420784b5081a271c22a844d0b66137429b8aa884930074124448ba4b63e72203c04f010109262798245095a02ac020824922461aec1ce8b290ce6487450e913709160414280813304d21354436424981ee02ac3b482490c82101c4978e58849313cc055804104921e3450e869f0b511e362b891548ed300143b4878c880f101c72c42498f2a001c0f3843304920d1a3cac63302c6288c7c3423b838e08ea3bcc81b1f0d046e31983fd0016046a279c0ab008213cc3bc80431812317c50e93628f0f00343b44779808628743bc476981d2024c0198c3103921e2a279c0ab00821da43c38043183a19cc279801d0f2913ce1ce921d0aee26c427990ee8f2b305c8724787815601043b480430f0e305c873478d892e024c3e881eb0f1603b4538478b892e210464c478791c61de600e90f48ed31da40218c5f182e3d9a3b4c0431ed51aa62b0919681ef305c07b465392b23a021a3c787049503de00c8653003a0d1c05580f70082121c0ef87690d52287477c4769890e077c5c18e870d53068c0b746538ed200641a386a90ce64d841ce921d1dde2d0c14e82a71de24e8490c865312711aa605580f700821aa400e877904b2287477b47798ce6121c12c81df1d0a3bdc1ce9247243a3c4a354c347015603dc020801d0d522ca418f87a3090e108c5f685111d011aa625686a9138e28743bc4787832605c23bcc39d1bae19cc212921d01f60eb2354cde1084a1e8c2438bed0d523a023b4c019015603dc020876f18a2315477382591e061244741801d143a3bd2248c4d3092114460068acf102215f42b0836b096a144426387c689230eb41d584b3092212d22becb3526462b3a248c5d30b5a14e4248857c8d8b28748ad46a9800e03a457a8c93039216d403c80c48c2f2e8408a4347815603dc02083470d8a006476d81a3277e121a2cdc44b27462caa1a3c0ab01ee010435486c50c2e00741a380191daa3b641ce92871dbe321c4ac8ed2868f0c7c1d086dd0b364a1c2f083470225185e00e86c5015603dc020818f0ce60c7c30b8b2912991b1605580f717620102354c0ab01ee010400c8bb11dad05867c381611ef5148622b840a89d719cc90c91568917)))) (q (q (ReplayFast.packedGroup 6 0x6b65fb8f54835706b40d5479184ee096a3b4c1a3228d0b7e21283ad05be10323a9c00f23b11a4e0d1935302de07e44a846818e52410215dc30505750ebe0ef81f90d6e1a4c4848680839f073c13383ae8e1343143dd90ca8d8b2bac715455b89b2217a274ce43220a234482944e7a06648cc81744638cea2a044ad835f19ae2e9a21dc43b15aa48cc8a2443ba466451a05cc8f701710aee8c28c471f3d06ae15d81aa81734b4c05c433393be2dac3ea41f58b322f12064c561262102e66a480b8817b09842d340b9817202f41e780c91dae0ccc4a040c9817a0f3c05c81f51dce10ec199852907ae022c06483db1e12241c741443b817202f41e781f50d0e010419985571d8a3c3418292491a7a470c4c041f5817a0f3c05c843b20b214a41eb808b07b641e40fa85a30192241c7a341f581720f3c27183cf01721f0c83e8041060a49243628a4723e503262948d3d01160f5c92484e908c610bc0fa855b17de258c5368107019110ee05e843b01720ccc0459249079e0fd423185831a62172408982f909cd10ee05e83cf0172010421d83050666022c273c0192382431a199c0bd079e0cca21dc0bd017210ec1e787c30e1110ee05c80a7034205c413487c3079e022c8c240bd887614a41ce80bc897b0ddc4ce8382887714a46a38c2125a249243158469087616642738ca0817b351c6109249097a120c69885f7017a141225ec4bd248630845d54747803240f23a0c6d304551cae4418e7e8e53099c7ac47098032432a2c6c0191dcd155e76280711d61138e00c9040875f09ac82441cf9e7e09a47b040f7a5b6010205ccd3d01721ca427192d30d361c2205cc0b90dba14a49e493690ac216345288551039e0fc48e483d28173022c969872b075e03dc0c7840526ba3bb47798ef11da63bbc3dd82a70aae3bac05c92491d2e112c98443afa5a61cac39483af24924d742b3844b157a377a384c6e10a521fb4384855325a1138e1d784e28e5335240458d3d01ee1cac96883db25a61d1c3a987410e511d4e55d8eac8e8f2aec7784741854e4b145a18eee8e57006407b4729a58a3b4a13cc79d16e106ae0d5814504f20c2c155472386320f041838a5f17411bee2bd8a6a841705141058cd08ddf19bc08840f79a9203da362ca2d0bee2c3c0ab44e78ab6294207bc0f7080a0cce92485291842168c2418bab0bee4b4c27340f79a7a03dc3e286c501164b1437d83330e8e492422592d107b6103c20585610c9634c426386770ddd1bee857863d04351b16969935d215103de3e18d3d01ee4d7496990ae81ef03dc9ae87c501161b143528a1d0666041417ec74705f91b16969903c8d4b4b4c84842fd8a5209a45a1829d23e6036c17e82dd16221c8c5824333a5a642b20aec33302b9197e31e8924878f12341e34233870e08ca324c6db191d18361be86fa8bb30bc4428443b8bb2492221ac43b08690dce36c837286f3083467a40158b3200521acccf106f1042e085835886b70d6c43145ab8b32302a0d9c005036510e621c87408a6f19d45e245278a66197a291c00117f112461a18a6080e305ac03843f38ce62e1213dc2c104f50b5e31a8c5881eb0b5c07a40f7a5a61244202852907e6490c61080f71756120c51684e792c614121f9c4910f8a3b2485490d50a4210941f944918f8a14a4921844b0b4642a49d983f3965238d218ec7eb0c1a0c720a7c29b067a2b0a088c96b0d4a0d9449940f78a5230845d58483029e1d4c28240b987e61b642948c212492472c5d584831a62053c28291f301b20b9c05c82cf06ba0442066c58309cd01de038804320aa124484282a7019a420403b839d19ca33a407b8e2123b6416c212840b075a103422685ab07520f1c394872b0c921a3c0ca449180ee01c407b8e21182e4e8c82d824988964eca07bcb2900ed033603b807108f2250a03bd2ed00e3092406680770156124407b917107421b7400e915124b63e5c03887e922f503de24880cd00ee03dc00e852304b2456c3628b290ce60c7c0a5886b1745148e2488249019a01dc29383a10006001c03b80cd0492124400e80ab0082149c36e852304ce4d441d091a30ed2459429b852913ae13023b4cc3b0c36275c72e45238dba0e847c5852325a62bac7bf4527803a456c1ce925b138e3e82248c01d09221f0c24883a124b612441d085270e62305c1da8f788e63468c6fb44918a4e068c066807701ee063c00e8491143a07943a644919f12302424891248c070e7429986032741149e49882488a47468c6fe44eb8a460e6c8924249803a0922060c0c109d511e61ce847900050926293804304920e843e18705a3463902124c67d0491149e12481a3019a010c138c1e504e1092612480cd00ee149a29bd1a31ce9149e021910f21f20e8436e93c90ac21da4969924d21d5092606680ab04920104021910326ce43d2124c0f30086440c44090f4819b305c00e80cd01ee092403b818f0a6e1c1450e800701d2149c04980331862072c17282eb10e226ec2638c348e0b19cc2ff8b290ce619f45fb8df48bff2fdc7bc4537819a01dc8938a1d019a092403b83451efd115622a8537107112462ff8526819b033424881a3015605bc0ef84870d75124600e8491143a124407b85ff00ee124407b818f0a4d124612480cd138e01dc7c58705165237f2066c0ab0922033403b80ab0922) (q (ReplayFast.packedGroup 6 0x37ba098cead20ba0abc82f41018c4a0e040fc863f0dca4b143128bf71f0239fc1578816817329347a1826b19a9008e05c808302620e740018b2902c2008c080873682c32ca41ea810188960402098c02d026102e605c802d0b464b148534101805a4b1455e8e5281730e748d180b881070aec041810102c223dc82941618202020c1eb90e7073a00b40b0909500e2330425a84d30006001c7b5416181060404873823502d60e748d184e90b46441a080c08307ae1e34080816102c60e744958003000e16a42698f9f0f1e2eca0b1c08307ae04040b08163073a468c93687d51036387a0b1c39d234601c40b191e10a0e0e5c5c39186872f01c41ce82a7170e2dfc92d8f9e82c701c40b191871cde0c142bc91e90915058e03891c305f20c14349917c82c304043c6808302c60e74495913b060a00b454f83c5143a05844da91370d9e16c20b1c08302021e340b1913722720a9c1ce89cf176644ea0b1c083020244e40b19059054e0e7462391e31ef5058e0168071153e44ec18293110f7104063c683d7010603cc1ce87e102022874496892b1eb227bc86541018f1a0f5c3f08101125e020c1eb839d2346058c71890c72082002442f84c709a63d64147933282c700b4079839d0f4241ec83c89cf153641f418293110b4641da080c7e107ae24bc3f0808301e60404496839d234638c49d083db17a104060b183d7010604041cb85a321910e5e01680f30b4626dc1cb90ca8203058c04183d702021c248c2895322fd04068649187060a15e444181d1096a3e7413084b7000e0402384c7e1010603cc01687f70e1226dc52990ca8fef08d439a83f507ae020c3b5888303a216a413084c70e262bbc3cd8f991f3e15e44f041638fc21e341eb808302c6431c44181d10b521f2c7cd47e18f1a020c85287cd0fc2020c37c91368fc34294079802d073a0f144e78d2922760c143f08983226a08d48998a4712391f8689d90a522724c442d191348f9b42943d090588f7344d423c858c8f1b0e743e6808307ae1e343dc85a909a623dc3ead25b1e8d1f36041878d0f721e541ce808307ae468c2d484c709a61f3492d887c8f9b020c3e691ce8f730e743dc926d20b11ee6313802d00e22a7c89d83050b63470c89c824f0efe0a743dc85b08f1b020c3c687d5214a41041eb80830c7624bc86347d58b4632bc0418cf120ea0f5c04187d520ee16a426384d31e8e2bbc65f47d599e241623c6c3d701060e743c691a30b46429471887d5076a430a3ead0a523c218cc2838b27218d1f3657789a110f91e361eb8083005a0e748d1878d214a431471888d1218647843198507143a29a4259478d81060e748d183d7195e1e348998e690df210cc5f6887d03a2217c3e5c4c715dd1e36041839d23461e3404187cb076a39aa3e5c3d70106074444185a9098e2bbc3e1c8d11bf11e36441878c8e9b470c182917887af0aec1eb802d01061d34860802d08f225da3a6c5a307af0f5c041802d2262020c01691030f8643043a688f720e51d3601680710e9a45e48b883052382470c8ba885522ed1f0e041802d22e60e743d0907323461a9473347a7828a08345b646a5805a08d4468917087af020c016910322620f5c1ed86a48e9b00b41ce926d143a41cc4988f948d4b00b41ce91a317a2399a1ebc02d07ae4304016839d24da1a0650e9073138e3e521ebc3d707aa17bc016880f0906127c50e8f9511062d6c839408381060aee005922c84e301dc038907e810723dc5f0802d05761a9482a808304e2425c038868084e300b41e28c2f034209c23a3c5bf0b862412352c2bb005a2f8487445b18a661d0a15dcbe1057512e601683c51c4238cc4e3874c857723dc25c86a5258a00b415d8a9f0b62103a352c02d09724b14853914105760a9c5d9914289734b1418ec02d073a416c441925b1ef9020e47b8083063a12e40168681998246da25cc083063a2f8425c802d073a2f4c8d18de489731a0425c8305081e01d408146818af612e6016839d17a6468c739431d863a12e2294c7471d5912e65f0802d1a110c76041802d153e2f84079802d1dd224b401691430df644f4207844b06390cc618b82110971020e5f0808283672f7c0d9814481074b1401682bb20b60e748d18083107e394a15dd0a700e2416a05cc02d258a020e89e8ee91ca610a4290402d9a92020c05c8d3d0a520e743d3801f0d4a01641ce926d1a7a1f0c01687a7010614a48f086a525a6287419886810576442c8299109220a2ff47b542bb857641ec3ca918285770a9c15d91c2805b1a941ce80b90a5234f43d3801f00591a068659095060a1a0412646a58a52267c05c4331a14a44cc8739059011724c47bd40839a924d74045402d8f861b4c40e84c10f9a4e0c1e98155147a47cc076802d01060b3a045c0b925a60e742948d3d0116063c00f87c30d4a3f94879857b06611a961ce80b90a5234f4045818f003e49b4352401f8296000c4c78b1901da007c167836500f91a962948d3d011647843e192d3143a1f14202839d0082000c35283052386418c8e091488f8b3e148a3893120c91a9629487c30da6207426087cd27060f4c0138a3c81174d7404542fd931e2c641738d01059d022e2948d23073a49b429491e125a634f41ce925b011604143d390af207a42b485486a50f8634f417e47a78a5202e4405862b1871) (ReplayFast.packedGroup 6 0x30244358ba0811f176c0474095982e416c8319065003a40f404a89531f7d025682d844120b219d41e2801b1d5a083c0a592b50fde12e453e8315012a2f3a25ccbe308e212e230ed0870e5e41ca2d9cc272412164c63644178742105a2afcb9d09c203bc28c875f0abd105e042800280af015c20b85b28bfb13842fe4605926a3ad2060c3a10182130a2f2c52b028e02246088c96810b14ac16680851009131632a84c48b670e842cc814b1562030466345b1855602fc08645ab898e158452740578742166402b924e882f0e842cc80c1249e2fbc25f84c3025218ac30e405780ae04ac2d584170a32333a297c87f2111140e8d18e1689f3179408144ef89de24fa279c9ff1e8d13a64ff8f3e8973052c99a8b1884f70b0416180e904f626ec53288008917007496b44318af247a21f0c50f00c50f7e00d8eaa87af13544b6411b8c6a002c1fe8829023627f43ac83be82f3244c0a181a90eb61d540bc43c7803a4132129c45904a50c7600d8eb685670be468f426d85661e4208fc6e10a56047c262412195be052c297812084ab0c345c8810e8243167c2e1810c815f19cc4054083963a379200fc405048a007a022c8f70242020c1ce91a3005a440c50e80031ed6002c87384d304aa425402286f72209011601681210106440c8298071221a134c7218d3b1a7e068c1d583ad096a0f7c1f084310ad618148e7816f101a09b402280e5015d09560418121046a441409080830b46441c1ce80030016439c8d1864109d1020e15d88f7024209540418041078e0c741eb8425011a28742458071063e3d0426984b50032158456f8eaa891712c47bb43d7863a0e748d1904f00e243cc99e808c878f0c741ce91a31c7e38640388e4d143a15d455b8df2863b00b4874839d234600b45e98e4485470f1c151806284ab0aec1ce926d0106010412a8121063a28741ce91a3233e0f5a18ec121073a468c50e8255063a168c1eb431d873a468c090831d1da62f4c6ee43d7a12238ac2588f52863b048496290ed267a148212ac121005a0954874427199e21e8212ac02d02422f4c12a412191ee01da045c24b15a20eaa03bc2bb00ee007c090808b20b2287418e408b803e01dc090839d0116468c50e827109160f5c47185031f2d122e0d1882b134109c650e8071054e09c424591e116fe141c7cf80631f3225c400c8e8289170a9c5bf8f9684e3470c17c86928117007c03b8a1d04e244e404585032265022e50e808a84e3007c7bd826726a201da090c02d0d0102e6090804a80ef01dc00f80b9143a09c450e848b063a1f32245c2350b4628741ce848b11c6468c7cb87c31f31122e4418f7a87af238c7ce40b9803e01dc50e80b904e342944718f58817328741ce91a3195e02e41389059063b238c7a342718c4a2fdc7bd83b51f2d02e672888e31bf101de00f802d218241cc0169131005a0e748d18e670b461a948b940239b0632f41ea401f85760e749368271017201dc00f8023143a0e748d183d709161094046831d0759122e6f789dd1c510f5e00c818f138e2f4c6eb8e0314ee180c28382fc84e30e74936839d0172468c0118a1d031e2f4c25c40778172020c27c401f873a49b401180b9003e020c27c8077003201c40c786730f460c7c1ce91a3143a0f5c2798e2309623d2a03bc39d24da00b403882710ce61e8c18f8a1d09e6250a00fc39d24da008c05c8083008200b403b839d234601c40c78a1d00320f5c301801f0a0e1b0c25b43d799e612c473c40b991ee02e4011848b07ae140c3018ca687af122c50e83d7004616c42d990650f5241722d9ca1d0b6216cc8fb844b16d245343f48f848b6745143f48f7e8b6300b482d91410fd23df2245c3d70172008c2d985b10032122a2d9c02301720f5c1ce91a30b6219040c7839d143a1f1453b80190a0e16cc17e8eac8b67063c4e3801f1cfd16c6016905b034628744158f7c89174e8c301844b16d23bca1ebc02307ae0e749368071073a28747a1892b00e20e748318c29139e41821ebc02301720e749368071073a468c70d8487063e077c31384290d0a10343cd85610bc102e604180b8872f10a40464381873225ea011d2c5004504c618f87a3090e19cc61b886b0f5a16ca05cc8f70081008e05c8023026200b4853839d125642c41c087a921510e0650e8f55073a24ac858802d070242b4534896c87030e7449590b1005a429c367898321561adc53b887b0a0e0f6c60c88a4826302e4011839d026228747aa90af005a429c1ce8381215247848fb850708960e5c5b490b0872f273c5be90ac87033d54133802d214e0e048588bf7049619bc8558a7710f61adc390883487030d147aa40b9a58a02e218ec4d31ea10abe5e984f51c5105862ba924c817325a40b08023046a020c3d08041005a0e74157906320ba168c50e905f0172273c83283e9233e3ab205cc0b920c10abe1ce919f073a168c50e88830df239fc7c08f8308ae273c6554161805a008c0b087a1073a468c1578bd31c410abe0b0839d005a468c50e888302c72f4c6fd41618f420c72011c023101e05841ce92c502610586011880f258a2ca464f8e2d1eaa04060f38b828047008c962839d020204c6936903c82030e748d193391c5a3b040f3804900d62af2011c39d24da0e7401191a3046a18942d18381000628740fc8101026230745138f4d180a))) (q (ReplayFast.packedGroup 6 0x413479f903d07d6410433a8c7f05aa412c0fc84e882ff008420e855b209a0f4c754817f07d241020bfc3190f7e195433a8c1505aa05fc61b43d3a09a0f4c53d84ef2081156e010852f86320b0459e819d041a2f02296ca17003213c627a8eac89d3284456a42c5858a14b220ec021008611b207ecc1d20ad01a6117822116162d8c92b402180d200b40dc802101fa107482b834d20ce312c75740fd80d200b40dc802101fa40fc0559067083a261482b441d945e01a207ec1b900d200b482880210ce64ad410782f9061e0c5c4ae8a47033101a60108069008a02ac07e8229207a410c2718cdd10be385a114c0450ce20ddc278820d040a023c49683f50e6a2c2468a8585028a0c3c11440fd8a5e01a60dc9069182e415c03481b9183a3d12034cf4520d2415c269906719ba1a72010c1b909d200b4828855b0b063abc2d881b9005a3abc2f281b9005a3f047a283a12346387408c9071060a41bc3dd86fb20ce19d44768133049e4c4414e856101fa107403485f5033a00844864583837213a4016905120e2156c7e08583207e28bc82b8305005a0e848d18e1d005a470c837861b0b67131c42f4583837200b4828864d20e1156e0dc84e9005a156c75785430b06419a2d8c019207d160e01683a1155a476c70e8c0520ad156e27481b9005a41c48288f450742305c8d190571c3a160c81f855b20ce1094688903f20a241bc17e82a712dd156e01686890d4e41bc11582a70da6156a2c1c02d0742468c70e8c1720ae09d48338425249a0eb42b084c709b2293c836455b988e41b22a1c02d0cea0052297c5a10089140e7a38ab720b113be1cb8e1689d311b427484ef008a140c7598d0d0cea0ddc278896903f2112c56a90848a0711b427484ef008a140c2d0852f134e14a2297cf3f003239e2281c2350cea13c4225837703f212f49198969211513be477804489d311b402290871ea2168483284d3165238a442f906488db06e483881b920d211b48338c1709ea415a236c1b920d23d1460b89a720ad0fae27a903c84ab095408a43d38cea11b40c085b30ac20fac8f383d289c73cfc269903c88b3134c73c43df87422c720dcc31d037220ba18ec0670086140c18e43c78742000c37083190b4e052c5fd8adf021a16c42c18b1f067e0e649d7431d83720c74442432386fa13a218ec067012a047c0dc8ccb012a019c68f82f90a6e158498883c6837302546328066829f0c642d38bfb029d019e033831d00ce305c417806720be0c0c0dc852f20ed0c0e03381b920ee02541d08c1720be0c0c54b91a3249a3892181c067105e019c18e8095056b4d640a587ef004230ba0dcc4ef00cf0ad43b98067056a02541a68885069a221c1a683a103720c0c83a40678646019c15a8095155a114400d93b31bb10c8e191806707bd0c8e033809507420c8c8d182b5012a0f1422c854309c61c822a1c6750ab5116622c85428ab7005432a86a4864702541d091a3056a019c2ad85db012a0e84001801b1bb20214219832325d218122edc09507420f1422584590bb648246ec8675002a23b42b0925b1d2227b4513455b93ea019e03385038ee60ad2033c2b5012a140c0338a0c8a0702541d0925b0e820ad404a83a100ce007428190490ab63cfa3a0c0950e820ad221bc43718a51d061d091a30e82186c1b984c707560f741d684331c451d06369806707420074820904d0a06412c02b885f1f76131c18280c90985019e03383a104ea2824181d1a31086387a15ac095056a0c0c1a6905908a20e840018005157a386a353c6750e810ad615a830320ca4c14202845126123efc0a580950742000c1e2801d207a2b043f78005000e1fd424f86a70b1e11f23a0c5991a590ad615a83032609141631c8740860728bc04a40158b320c0c4e88c1b090a181c60685ef002a043c22481270a090ad600e8095056a28bc82c42b584ea28bc81e4095856a20bc15a878d211a0254339875e812b0ad4840875920ee423c27a80948f1b0ad4417878d056a1d6483b809500363adc297c1b90a5d1e3615a90810eb241dc366908e8ebf086418e4759856a13be00e904704ea0c72274c38d056213ba163c6751266305418c8a8b05821c3412b42b5856a21dc15a809509d20b1c04a801b0ebe122c0a38bad0eb11d7e7588a131d7513a615a84e9012a006c7588ebd0aea1bda3acceb11bb2109497489c51d691c868e28eb08e13134449d91ea8c3b134442f44e9856a0254163c39f003627fc92d8e78856b13a415a80af10e90ad627487090c3a010443a814b078a2f8c3f7849f08fa17bc2f48b1915be0b1c15a830d19151c2613a88748def114430a44f383d60762274c4e9012a13cc057801d0b4a4102279c4e9012a13cc00e904108824132279c80b0c5a496c2d284f289d3025413a839f003a496c27442758cea202a04ac095182e417a04ac095182e416c827827520b2010c220906484eb305c9828c17012a413c54a881e80ab0e7c0018675063230540a58933021a21ac02a8ba304ea0e62361c933186e30521f9c6d5022108a611483f28d4b118c349cc3703ee0b541bf8320812b025460b93051486207a340c0ef0a3e263a32ac67506f60e1c1108a7c8bb7114422c8eb0812b02543398c1720b6176c82c845124a23efc18f801d207a4ad498245dba60a19cc055880b207912e653d814b15be) (q (ReplayFast.packedGroup 6 0x305c82b814720ce012c83483a12346081470e8c051d5d012e0808c1706a6012c757814720ce41ac48584ca8097051c83390570ce63d1410782110f463f0407e90690742468c1988e1d03ae046421281df009503f607e8f44828f23b40a380a3056d051e0a3820e840b0d4c83541018166040403b413580423d32059c5a100ed01e605985a100f202cc080c38306ee337408086d70a36263423b858512460c3c3d685e082030ddc10683cf0b221f741bb8205041a0e0c33983f50e6a16140a28965061e1e4a059c07700f3305c03c86730166040466e8650820302cc0808f791dca448c7278267092e468c48c8353027644a422b88be820302cc08083450269082e48b8ef6826b3e1c7408df7092e04d402087a30422312c7c641359f121cd44858f8d161e082a080c3a1234637846fb8267048e393c72c8c4b1cbd02ce37c8673007a02cc080808f026604d450f81470bfe19cc5fb8f8b11a23e320a3c21106620b5209ac807020a3e3c895915f0a0240343f9886c820302cc01e86f9020204d47bc8ee52246099c0a380410f46121c108820d027644a422b870d088610a45794147a356448a09ac6d1007a04d402087a3090e084410281df02620ec45f2819c826b04d43bc914e826b46ac62f8f8882033e3c89591550962457a059c03d0df209641a6841701661ccc0808f7904ce046409a9123007a2e942218c1f03ce10a44c34135a24600f422184291325040609a81011d0104d61a681351f0e099c1239153028e1ef209ac7c104ce10940f3816f0342029c2908f8c8167105c1a682590dba00f437c8807020a3e3c89591551dfa02cc08c8425098e130c2c08135132629cc4ca824708ae459a03ccc09072601e416644ab83660a3409642cd943a0b3223ec497001a1e8c2438127041a08143868a3101890b3623e82cd1c9d11f623e80e917be12ac3d184bb090d12ae00388ed059a1aec72c447d9cb60b3624b81b381d21cd40d941978c0e141c528407988fa287403c800701d21be41a988ed22aa1b445ef87350ce600f409884ab040a02c40cb8868828f234445540798ce6051c16680e90e6a08340588bc900f2126a23ec40500ee0e4c202847d1dca4494265890b06a644a223ec40508fa132e02087a3090e083425dc70d0937001c07487350b6a031223ec47d18be3bda23ec353000e03a4602915d0aee47ac25a9167098e173c47c80ca85330a640a3441784b20d340204393993e1ef21a9c66b07250ad621288468333069420b80ae810b021447640af8332069415a81a5074202bc202856d10162e040aa80d50c5629e218bc6a90b710c0e1d086d3176d09d62288ad4843b0c0c835420f804241aa057c1a509960d4c0578275034a00b4033821d221a442c8838d210f761dec17c820f03aa077c67e816e843b09a467e8170815f087413a80af221246140d282b50c9a0102033c06720cd087610e819989760d4c0d2802d074219cc10792b503b229f40018317009e1fbc040815508fa126c0cc44bb869a069210ec1a50da609d40d283a1170215b415a821c88db1ad43324459804241da0d2c0af0349107630889968333257401d80cf03310ffe2878aa2869f0084840431b8042417a0d2c31b0349025604a90688637496c316880a836f001c59c8ba5036e362c438855317b509562df805e834b2d840d2820f06ee01120d2c25504ea0d4c2368a430082069418d8fa31346444218dcc2f0342083c18d89a31f123e943978f948637445c88a8cc1069d069612a835304ea0104521846d063606944d18f8d1f66278c7d841a5834a43ea18dc25517020a7413a804107fe12ec20e8459063512ee52189e91f223e4c24fcd1d262111665d9841d93d63e7a1ffc02104aa107413a804107fe15dc1078a43185e06848cb89a3069e43fa20ec02104ea01041ff8577232e268c88043ff84ea01041ff85791486083c61789a303420d3c885425584ea083c1a98be302961fd403e849f08fa17a4049825487ff268c88643d38ff643ca18ecb4d21e50c6e2208f6a855f024c002803284370c1412784bb0efd0696890911f13c63fba0bfce4921da0ed488c415fa21e43a44218e44804706ec4a383ff02bd0086343802100861a1c011802d063a0694757817f0b610696011802d0d0e0c748388f4500420e848d18c171c3a415c1e38fc1169e1a1c016831d0dc2419c601853705f206920bfc0230d0e319401040238d0e00840218023043641cc0bf8a9b055e46dc82d417f804605fc82189430d0e0f4a10dc02302fe410c343841d11de250a0bfc6870042010c011868700422d84759908702fe41cc22b852f26123f120bfc68700422d84012c52f0049008e34380210086008a034c6730dbe0c6c0bf402380461a1c10d8069124e1a1c15780230436285c2bc818f003212d422c8528855f1a1c15d841c80471a1c10d8069083a0e74271802309de468c15744ef880a01044858eac80471a1c2718405043610741f7800b0045138e10d80690042305c2718a9b0a05138e012904d1f76138c5bb402591da0ddc16080b1004a067210dc069083a23bc0208a9b182e2f84281417f83ba076c12e825f04260b8c03c4069804205fc0c7821b07a601a4296897889d32b545ae83aa80d30c6460a806905a90f4e0108319083a23bc090421b883a00843df821a82ff008418c817f0ab6) (ReplayFast.packedGroup 6 0x11ac18293110dfa15840a340ff982e01ac07f8ed30046012c1d085a31dba0d3476b8d2f2346377207fc353009604c460b806b004603fc36e87bd009601ac01183a12346066c31981b71e323c146978de6836f4ba49b684331bc5066e03581d1193e1bf2098c34d004503fe776834d1dce220c37c8e7f062e3bba011c06b0096075c07f8ed900463b8c2d18edd0262110476b413182ce27fc73e402380d603fc76c802303ae012c2d183c51dba082c2d28ed681ff168c01181d700d6305c025813101fe066c78b8f031e2211449d98de5036e23d444181f91d0a2b5458e82631e2906de43f8f0e8337066c0dd8abf1106081492d862d053a0744127826105f2076c2be8af483370f14441820524b618b40db8bc903be05bc0d0819b039a144457a42059d1e3a0c2208e8881ff059c07f81670cea2fdc7478e89040a3a1c55f89c5053a0f84746420582ce337433a8bf711a2375a098c06b0046121c0ef820d0da205bc0d08205100a04c2102c7a3090e08bc24b8204841b121c0ef817302de1bf40d0847d15e9082e3388833121e167460d84850bee059c66e8ab08047075c035804b0046168c74a8ed9078a082c76b8b2b24a1082e1cf8cdd1bba496c40d8e7c8047168c01141b397ba13f2011c1d700d6012c01181b30082082c7888f031542465a105c79f1e1a270c2358b770f963a0a0d9c1b31d3a3c5c182824f23820a7478989c3157e3a147878a85098e173a0d9c39f0cea496c5fb8e8f016639da011c1d700d6012c105804100463c0c3b98f10804719cc10681b3157e0a7436880230f3e093c78582f907fd06ce3cf8f0507ba0ed41d58de309a6125c0d98e82841b1e7c2b88f088417075c0358671073e1e045fb8cdd24b6375c7458e8911a2287c74341d78b46012c60b806b1da63ba477681d71dce082c2208ef28417082c33984870f4608bc1068bf70df239fc7778205051a126a0ebcc1700d6075c769420b9dd23a5c3cf8ee703af0e7c33a8bf724b639fa0bfc453157901e6369807881ff220c74240a78f3e010203cc39f00ef19b431840738af647a2035c01b009701ac0398eaf009641c42d1821d041e001c50d88ed20d20fa4833407380e601d666e804480e728740358021008a18841e78135005a0d3c15d881b063501ae03b806b1daa01cc0bf8aad0b4643d487d8e410742476c60290e480e705fc50d867502fe01dc03980790b3227442a1834b156101ce03b806b00e63374720407380ee01ac76a8fe71ed2012c0bf91010232029c2f290fb21fe075c2b080ff00ea01cc56a41d78cea48240a3844b100e1e0a0bfc07700d643dc76a804b220205fc0b3807700d6012c87b8ed5220205fc03b806b1ed243dc60b89a721c905fe87a85a307d243ea035c17f0742496c03b806b11063a020bfc077009601ac77b8f0102fe3bd42ba88831d02075c604925b1dca18b492682291bc1075e77b88831d023bd42ba8041060a168c77d931105323bfa0bfc39f134a059692d8e8080d701dc03581650742496c0bf86f907422ab48ed85a303ae082c8b38a3b1cbd082e1d091db03ae115c44193b31bed075e4418f7882ff220c7c3416582fe012c03b806b110605940eb820b0481098e23b862d18f109062d1915d1f1229ac12389e90c5a08a663c81b2841705942d18229234618b407481b303e21f2409641d780ee01ac441816503ae3e242d18e5b04164ecc604912483af168c03b806b110605940eb817e84530fa47c641d780ee0fa472f8f8d18120584894417f809601dc035888302ca3e4c0bf8e6522c6168c8b485211216107c020835503e206ca0bfc17f0b4645a20bfc45727663024897416582ca05fc37c915482ff3e1c07484aa82cb168c8a98f871cb2001c0b291510376240447a416591a2302489141478da61314527410f94aa12d2053c21102ca1fac0538b7305a901e633a807880d733740354079802a27442cc834b02ca016c087406b80ee05fc1148077028e01e447a81f9182e0e7c33a8241259219d41cf81d704c62fdc92d8f9115aa01ac024c1e708660122131cbf70cb901e61cf807724b601e20a3c077009619d41cf8146848f496c7c4422980ee16840bf8229048319b4380417f873e05fa114c39f0cea08a45fb925b1f1508a60eb8675073e2fdc468865c840b1cd43d341d78cea0e7c5fb925b1f1905fe33a8bf724b637da0a3cbf724b63e4a03bc045028e01dc0eb804519ba08141e78377070607e4225817f1c8e48cc724417f87460f3c0bf84bd11a225a488e4205879e168487690eb06ee098c1c141d7809601dc02285a1143a3ddc0169117063a4c6c1e940b3860a15e45c384f9049d01de03b80b3028f478465781bb157e0fdc069803b0cca337412040b3879e02cc016804b028e075c89e918916520ed473841d7805a0e0c225837703f248cc8c684bd12d2462a0a3c04b079e051c0eb820511c62ca450e8dfe840b0f3c38141d7879e075c4718a1d076a3e9a0ebc675079e2fdc50e8f80828f0e0c225837703f248cc0a388e3143a3eb425e89691f55051e4b4843a804f009c5284101880a011207ec3cf008901e64a581d08097012c1148ed520a2305c872807921ee0e841a690f523463904602883f21f501e68728ed500f243d407e8fe70f4608445ab91c481fb43d41a9890b21f501e6872839f19ba190a025c0790202))))) (q (q (q (ReplayFast.packedGroup 6 0x2a621c0c04522a90de600c80451de904c6022912282532b7c0a583a7025204c42cf415f82be43da1bbc67117e217c468c40478ae6011a1aacb2b23890d3e00c9360808f28741a7801d02ce453c02384931cb5011e60491250026109442f84c715ca26cc1ed80e9022e011a1a7c01d06aa124c1bc83770da2257c1a781df098e108c62f885f0d0a12d4706879b0ac22b121bbcc5f070238343d180e919260ddc92d438198be108c30e840d003240342b086471df90de660483790926393a1bccc090146471c2bb8ff50f4603a4649865d06ef18a41a54355803a0d541bb897f069e059c263885f1cb10dde2498355002623b41984355981202a4891435391d20e021a7c28f00264cca1a5c28b166221e40a2415385162cc443c8152868b3c5462091768663455430e8e58863b45ac731861d22c10c5e9aa81c518262bd2166c04521e908d61ad823482f719ac10b81d90cd61b5c8d08baf02f62172163caf503110b0e214927c85330824359427b9bc23a641148f0084db007430042638cea1b0a12bcaf903b1054e0a2815324b1090618a814d022908d631e81c507b108a621492da843b08243584211841219bc5f581dd041f07a418a8144841b0e8c99c415d8fc60572105c0170cbd08160dc820e83af1b3c13641d1800a1d1a0dbc00d0f8d06961de8024833f0674821402382d6008a0ccc199004902be0578024833b069401240ff8fc62b5a018c025006203fc759802d0cf1066e29b8d1f0ac2123a07fc025006203fc33c41318bce258a07fc02500623aa409880ab0aae03fc0224131804a122c018813100423af43228eb109e200c47578691004a122c0188ebd026200843228eb11cf23ae426a8acc826304c40188a1d1d5d04c6012848a806300940188d0d0036009400c813103360084823903f079e010c022419b804a006400d903f0262008482383cf208241340cd869107d5066e0109047079e410482685751e7e26c482441318032009400d8a1d207d03fe0558bb10b29021639691ca80d70c3466c404b8ce61c2a018c025005a006c2d8402581fe012c0358475006206e40128eaf1d6e0e7401081311d5a02147588b1d17a63762042c0311d6e06e475780311d7600c40258043097a3af2012c0310372012c012906920d6083c042852f1f810216018816701090096012852f00950096018804b004a113c1a740258062066c7e4802517c241da0cdc0310096113c0104133951e41b2098c0310372012c0cd827b041d021648590668107182c2244031806201ae632804a8063012c012803102623c0c160806b01061fac788408385863c541608451076e3c5c5af8ad480d704c4018804b05823bdc3f58031004a04c4781806b1e2e012c1608c9b0daa2cf40fc839d05863c540428f1109d22f4c04180fa8263006c018804b02620814025847500960b0c0258025006204c4099806b231e4644025852f0df60102099c2c522ed04c60188025010a012c0358133033a04c423a915c833b012c0428025006201ac9628133a29e0b0459e819d193607e40d086d522ea11d48bc917315aa13a4225924302e2141c37588fc806304cc025806b006202140cf81b709ea07420dbc4750d9a284c78f419f826600c4012804b00d63c341618f0b009614bc0eb41338062067c0258085004a01ac09984f51e01067e012803100d602140258133138224bc0db41339dea0b141608b3d1e16326c0fc86d51e1213441088f0d09d23c1a018c01b009611d40428025009600c41db8133058214bc64d819f0162010436a80e90fe62dda018c20b00960094160852f00622cf2105c08500960094160852f167a326c05886d5189a03a4283869f09650816161916083a30b0c79241b78e723c8a012c025009506c68059167025f19d41f94085810a305c0e881b1182e02140978ee7040a06dc77642058096114422092511de62cdc74b41d793c601020d8cc17010a06c40e8c01b1dd106c660b8085009604bc0d882c31de106c602583b71de6278c1638e96825f006c042403181620674020803117950216042812f1dca012c23a804b05863bec0358f011dfe3bdc02585a11dea15d498882f90582095c13086aa825f02140d8812f1dd2012c1db8ef3079e06ee4e08ee68363021402581b10586012c0358eed1de63bc477484bd1dce2f842978e96825f04bc0254085810a06de23a804a810b021407fc2c300950216042806b01fe305c897912922460fa48924133a2d24564098ca6b0ac227a41838319058205345e0819c81ff0214035804b0b4244948979129225a1eec1cf8a8b0fae468c33a8a8b073e393c32e82c724b63fd4099857902322e1c4e6850715fe2e3a042c235009604c4042806b009606c407f9143227a44c48a0878908ae29ac0d08ad5153a05bc0fc81df14ad03fe07f91350a5e165207fc1b707d203fc89941b781fe451a0d8c04b033706c45cc41318e4e149a042c085009503fe160891c810b2a2c2978377070611a49bf82c10e9e06741bc8bc080d70edc025c04b0046168c0dc402380d602140258023182e3b4c07f8ed7155a168c6ee8d2f1db903fe2d18a1b0a863a5407f8cdd1bb903fe49e8e7c810b012c0358c170046021407f8883155a168c50d8e831bae34bc74440ff94361caa042c023010a168c03580ff0046286c2a18675110639dc7478e8d1d12) (q (ReplayFast.packedGroup 6 0x52c2c785fd012f056c04b8c6080ef18cc03b41859db23b545078ed282bf00747c54141860a0612023ca41008d03d6633921107de065a056cc2705fe15fc667404782820114023815f030e05040228c1702be011c0c4801d1f123de42118047015a18ec0b5808d050a0adc07a8f928313305c0af8047003a3de421181e882bf0504022815f015a3504316927082a3024c23d815082bf057c00e8e59061a448c42f84d30ae6453a0afc1ed003a06240e08047038602b431d8141031a057a0f6c01d0382070c21281e9832602b20e1cc1d038507060c4830d003a02b431d8019031a3b920c4c30d003a07040f48425003a02b4205840d075a08a42258561098e00240728a4f16aa09b497f8003029606220f4c229038715cc72d41c1815a44bc7278429072e103489292db003215843698ff501823b920c9c3ad0b561032098c6d10c76482c00081c302620804025418d801203d20c4c62d10d60e62098c1e91862062207acb3101ca19cc07a81ed06a503d612b818c81cb070414340ad948205040228a41015a011c2a280ad008e039460b801d1f0e3de48f585610aee15d41428f2f0c8e3e4a072c0ad008e00742b98f88815b2904056800f01ca03d400e922d22a903d60a0857301ca02b400e80f502620b3424983d7001e48b48ac413189b2440c1358ad9092645e207ac01d01ca02b40c98ae3224503962b98141041600740728c1d01e903960a080ad003a082c09880e484174c7c2b980ad003a082c0c9849309aa2b34007922d225d082e0078131245a4492098c1ef0282011c0984193808e050405681ef0263063c31e8ad304162a9c14a8a9301263362056c141015a064c2b9830d015a050400e813109b2011c2808443042249b421988d88423011472c4131828204c2056c30d015a15cc0a0801d01ea3074072c101225502b6072830d003a15cc2218211015a10a4623840b054e112c98f914127464492108c0470a0205045e3933d11b249b2072c30d003a15cc0a080470422039498f8e52832700741c040e589aa09ac4d88b7d188e1bcc2e982a7053e14ec3ff85131006039207ac10122bd02b626a826b13622df42148c470de6158c2b4840b054e064c3f2853b015a1ffc41c89c901ea1af432742818cee239a13dc3a124e108466f98e45183a38fa0a0c0430281061e00e8f8682830b1c1088187050218ec36a8b7515d20c4c1858145148a1d84101814084230b1c14086d50c7600245988211031a07b4112814504f60c4c15f876a837b1efc0de43178c0e17b45c882b486230c640ed42c799e20c7452081bd062e15cc163804706220cc400c80fb01862ddc786433180b2307479e89bd1e710c4600c8956858f08445988009062106f616384f70c5606f218bc00910b600244768317063b469c27b43178ae60b1c1868a9d008e15cc18b82111662002400c831d06230c4452f8398863b3bbc4d88e7e862f394c8e391308623000c52f862d028a0c4c0ee430d80122cca163cb3106321c8c52f82c70c5624cc0ed836b187a2aac0a242c7863225ac5fd8c74856b0c64089428b8c320fe41df4017802e00fa142c01d129d09fe00e89f284f718442aa87b506e109ce00e8f928453134c5668a290759084e00e8f78842309cc55541bf803a3e220c3c1e9037e061a0dec00f0f7e0c6452f8aa712d62cfc0de83650289065e61583d083170f0c91883fb18d906162bc895482eb0c441a183a682bf0064136837909623a020a9c0191d19031e2cb8088816f49bc93a8c26808f286c02340a987421b649b54047993e02dc023828b10f20e641078b31002603a40a9800315e2116c31681dc808f30240548d050152011c604815f02ce2a7400984b501d2131c25b8197018d057e145818a8153327c0c2801310b602a405bc1ef2542148c92d40a9993e2874054834b0426004c14240a9815202dc0238c0902ea084418b815e82eb02a4145801301d22bc44768261051e05d412582a7068a0c72108d1171c8a440c1148fea816f02dc107c0130006327c316828b10f20e4a05bc01310b6063c05b818b90f20d2c074925b192618b41074185802609fc0c2818a83e70f3c23140a9943a02a20dec1e9031208c40ea40a9802602a413f81bd030b1d4c0f787df0c4a189c0c2839104b60b940f941bd815209fc1e080130422189c12e831306162bc43a581bd02890846054818b8782062c33340a98026216c0098211051609ec00980a903160e641a58285800618b4163418b80260a142ec818a84f7004c42d80a900260a2c43c80030c5a0e4a054c0a90c52478a05bc1ed061a2b0a054c013051602dc0548753164102a600980a90423469427b40a9816e02a41478047003a09ea05bc013015202dc3a9818d03be00741bc82b50c1d02de009828b10f202a4108834b016e098414783b7003a0c74198935106a90ede18a81270c1a2cfa05bc013016e000c31686290696084c163c1dd06ba054a05bcc9f00260a2c1a580b70ea603a41658af1029a035a05bc0b702eb0a3c43c834b002603a416580d719262d441b08b3f058e05d40e281d90c562a4205bc87906962cc41458013062a0ec427b820f03b618340ba80b710d10ec6316925a87270e64107c1dd041e076213dc331003209ea08ac66f04121f4c14c88a10d5903760a68315022a04342e180b70b3e179c06e40eb81d6) (ReplayFast.packedGroup 6 0x432c3c0818c809b016433a830317ea09a47ef4049809242e402680c301bb305c85540c38022108c49490cd10fe43543cf8fdd090e077c52e91dd21b10126008804d0092341c68586d70ce6101438d816b01ba428c8d090b7024642d40618041090e0c7c1d787a28187313c92880c31552109c2108454824705ac295861b072a13b40ae40dd8ede10140b584231a2242d406e90b711a21adc6448c5f183a15c4717812300823d5c00281270d92227c8d140dd884610140b58c5f0082121c0ef8a5d23ba42ea024c6d70ce601248d080dd07361144339840502d605d40d389eb17ee0104243831f0f4607e428892331eb9069e92d81b482eb114455e84051c6638d44f592331032010206ec673095a186c2768174809303740e0845115ce18540d3804883831144339840502d6429c55e89eb1c5a0104243831f0f462fdc2888f54809b013486e8011038242ac0fe90cd072e08320fed0dd0a56186c1ca84c715662b6486c41c1809a4374008892909ea43320c6d0e12592435a026c011009a1c6c60b818d1a16341c85f90a30aea29dc5668423099a0ea44e48614831b10140b589eb008206342d290b0834f12bc1d2418d8aea29dc566853d0ea21034283850b0a12340c67f8ec1084e108458c829d16fe2d0c26e40dd8d520222026cc170093012457384c70c361dcc85a4049a146429c22883a1157a468c7164011802201140b580af0092424c008909b009a0374604909081bb05ac0579095213e0374509909681bb12b41ef80dc809b05ac05780492136004484a9093213e3d4c026818d182e42420c6c16b141e425c1d08417234646ac715404d88a205ac057909f2142110456a801b212e07e43978abd1d7e17ec1d08fd11c56000c2b08cad009a493a024c011008a05ac0578049217a0634857821102d602bc02490bd21b60044864826708a205cc12681df05f2076c0ea867303f2438c34a86970cf61ddc204418d82d602bc86d8011034e3d8c864816b1a5e006c71d8ecf031a131c1ef90d10f3e070402041a782d602bc86d80112192099c6938d2b1a5e092c00d8e3b105605cc1268ecf000a024c11382d303be0c941a480611046069a024c01102d602bc02481fd047a095e6048f56847b099c0b981e714f638ba0fec39b23ae07f47af826702e6079c106ca7b1c6d07f60fe84ad003647942b0820d1eb23b14133824d17ea0be43398adf136d0836287845123f60f6c2f541fd83fa3d64133817303ce29ec71841fd88a228bc55e8a7b1c6505d60ba81b597ee3d6a0bac45102d6103c2b08c6902bb073c5fa404982d602bc008804902ba42e486290ab1ebe225c5078e37155a43320aec15d2166342c68390a31eae099c415824b049a05cc11382a1054a0c94418882d02ea42d455b84f50aee0c220bad0a307422fd43158aeb234638ba0aec15d02ea06d46818cff1eaa099c415824b049a05cc11382a1054a0c94418882517ea19cc00d90b103fa09d20dacd2f031618b48d1820d24f9062e0c58bf504ce2ab47ad418b97ee37c20bacf592182099c1d0817303ce468c718415d82d6006c8f2856102ba284c22089eb1d8242c4323804082bb3d6450790a480930ec40b580af002201240ae90b9218a4334855889707be38da0aec16b015e057485990a3216a05d41ef8e2e82eb10940c989f7217505760b580af02ea05ac05780dd17ea09840ae85b715cd05d650d90a682bb0f7c86040dd82d602bc06e8d2f143638ca06ec0af14364302024c16b015e004402490b9218a42ac8f2801b0d9a1e7c0da8ecb21ba010486a84870f461e1c0ba8c36809305ac0578011009242cc8518ae70846317c2b884c9098e01045fa8261166a38bc92693b303ce02344398569089a05743424049895a1fe48f284c70ac2001c07489b30196098419f824b049a0a7417c92591376274c53385f30c22153458183b9006a26dc06e82eb047900460b580af0092095c6048f5303160044715886f01ea42720c5c04902d602bc84f825718123d4c84982650316425a132c16b015e3d4c84d909f0cea0d3428290a1213a041458087bb04de1e744f38b128317143c3fc84c709aa427400d8639096e3afc2b0800b031611c4904425782d602bc024909102ce3d4c12b9093005a269c84b4257809205ac057909102ce3d4c84f8a0f212e19d432c909d19ba051c71585990866079c8d48fd083db006c75f404982d602bc0f686750416287402441ed82d602bc02481ed181219d40b58bf5039e03d631c80f483db01240b580af0cea2fdc0b38f5503da2fd413080751be2234421981e703ca02d47ae86830342189c1fb846c809305ac05780490cea0e7c5fa826724b63d7a024c5a1009108466048f62809305ac05786750092059c108404982d602bc33a816717ea098413381cf1eae3d540248f5b0da602d466e8df0816b217c468843303ce131c7ae86850c662642024c67502d62fd41338f5518e2073c134826504c20e7c8f287f90a1e158426384c92346482417f89651be2112c20f871303ce012405a86850e8a12542d7872484232fdc7b1420b97ee3d7a100c01b1d8d07b63c08f6083d3145c270838e838718d4005882911c20ff447f85c505ae0a2c22241c1824e26ca07cc0f90d5d065e49f8b790bad06361d683ab083e0f6c19741898672276a066c21f1951030606686d30182))) (q (ReplayFast.packedGroup 6 0x2444108ee481232b6426387ed150615845dd82f9055a03540168047006219643e0819b003a378477a8e811022108c07b4015802a00c452080a8802b02a40638ed1002a3a4c0488ecd0ffa066c75f40918152031c76880911d9e005436982871d7e05d429b8c030616098413b856105f205cc98881df1d96082454042879d26270c0b38e7a82eb02a40638ed101223b3c33a8ae905f214dc2b093111d96337401d401581521a2411580a90d12166401680911d9e031c768862b0dc21b4c00a89d11d7e3b340ba841f04d21e745d4867f15b21bc49a781e70d6a131c3a28ec91bb612fc330854d087902a60548c171d8102a60548ecd1d8a0e845568ddb084a4d6c2f140a98152353476040a98da63b141d08aeb051502461438ec1052a00c40488ec9005a3b0c1d08843051502460638ed101524d540e286750cde077c0f780911d8a376c5dc8ecc852b0e8414a91a31bb614941b98ebf10763b3214ac2871d823b24016838b1d850a1e005891f1d9a0a1c0188295143639ea14ac3a110de0a2e8d18dda850f002c48f8ecd0db2031c768863d137e1c7473d84c715b2098413586491d7d031e2b9802504ea00b476182871042002c48f80c71d8a3b3401886dd0742468c6ed91c710de15848fe8e7a818f1b742cb80c7171229fc21c843509be10541bb42878ae6009413a89851d8a33745c485b31bb509d60238071006109b61af823104410996860804700e241ca12cc76705ed03360668320849b154c27e423da18e42948648a0721650876023807100d200c210cc37d056203b455241918d3e2dda01dcbc50b16347c1c482190c32117c20c8191094a128c01d830b0a4a03b43ec821c84332f140508219194108e600e8a588437496c14242198dc20e245ce85510075084600e80191df600b4788420d805a09fa105ca8102b2256a100c02504322d8405741fd83ce37c20f9c1e71c5d07b60f38e3883c3006c84940ab808e02aa010c021208d07561878840834b33c41ac87a50349070615c80b0836b09a427f41a783da424a03ac807039e01d20ccc105033a0014157803300622d240388a691182224c44d81cf014a3d4a0a8c09302961cdc0a88c6108ce074414b418d83322d84012417b803a02e600f8071008e1dbc0bd8205181202d421180a3080a02540208259063e1e8c243906903be1a142888e1d0c3a02e204ac071008e1dbc1028c09016a317c04a86dd18be4db404a417b8ce6011c03880310ede11e410b8c2505f205ec05a8423238641bc3e78add0d6505ee02380710062309417c847902f6470c837418b88f2062c00c82bb1de5062e00c83cf258a3c32075c66f042e13946128cad14fa0c5411c8145057203aa0bac46f0b260aa2044c089216905767638123803642d205ac04720ae01c48974089840201be10b866300dd01d684890971ea6283c84f40238f2e106a008c01100ea290c0114075804e02240228075011f16848484075805a425c03a8a1d1c56206c7a94089982e021601390912136021484a90930022022484b853d190e108c850909d25d2426452e81df090e27ac7e8408980221b640138085212a0e848d186c4810b305c01390910cea0e7c8498011010a4b2484e8ce3212e196450d8f52810b009c848909921260f745e88cdd1c55009e02480450b42009a026cc670cea468404289f8804f01240228011009201342c8816b004d01360268675035a012400888ef0caa23bc0b580750a360e0c22e846902b602242c382ff083e266a044c69303e5009e04788ef0a664e8401388ec809b2874024c049009a431433a820b009201340b390c4809b004402686730092022409190b30dae19cc85280b513ee431c3aa863317ea098438a84c7075a0eac00d841f150e0f6c1978ec4816b42948598673218602d40a0cbf71eb102d61ee83b5003648a47188ec5034203a41574089809a02241cf8673018502261cf8011009a19cc05a8c17009a0e7c33981410111048e1cd8bf723ae3d6205ad2c9073e02d45fa411d829a0882026c049009a42cc33a839f01872fd4133925b1ead013660b804c816b05ac0ae404d80920044026811d016a030c0a090c1218623441ee92e9003638c43fd841f1d8a101c7ac40c38282432c02c80c32186048c23541418cea0e7c5fa826702820e7c0b5812302bb496c0e74141a4b63d72091c2610d6e0f7454287f10c96131c46940b5823a0e8405a86a721864ba48d18a86816b047409186750db205ac5fa80b51436073a05aca1b17ea099c13084ad016a062a091d0cb00b2270c50d8f58823b42941cf867501132fdc92d8f54809b0124008804d01120474091862b0cea43042b890c70eaa05041308a15131631ec10184c7021d05060b9824b049a077c14e82f913f60752091c16b02462fd413481cf02ce431a091c6cf0eaa18cc5fa8261044a28544c5820303b50476852839f0cea4b244fb90ac8113022408e81410c4a18ac33a90cb0246030a0a0c16b0282030c5fa8167039d050636792c90c660e7c86581238282430208ec0591fb20e7c33a857125923f7a044d0a521623f4c1cf86750ffa4b24856404d8c8201343538d0f1a26432c08e90c704d247045a1817302e20c0417d81e114950136044804c8187432c3fe90c681131b6429580890ac2086c06186752195030e04485610a561b641d086410436) (q (ReplayFast.packedGroup 6 0xdf41bf82cb00a60a4c14889bb24b2147c1b7873d0eaa072c5ee4053806e0b2c1be862f0c5a014c02d8b0d1521016e1cd80530742031c01b837d06fe072c1bd8275006206ac317839d0c5218b41cf8391022a08943ab8bdd00be1c5c4dc84fd015216f402d405f86f609d4018839f168208b4054805b8082033c1ce839f02760e842cd8cc111bd014e3168037072200dc1658275006206ac1d0839f00be018402d80a900820524029808706be0d8403680df013a315a043c39d0c5a07741b580868153053418a810c80a70dec13a87b107360e842808031073a0e7c02081490ba2014c036836b06be021e28a80e680db0e7c13a83a1029218b4036405b84ea00dc165805f03560184018862d073e016c02880870c26170c0958041020e01b60ee82f906c202a4461888b1172229c03686fc820f0dec3d883a10736140410a9381043200741d0839b073a0e7c669408785960dec12f8241026d01861d0839b0c5e001407480cb018a021c37f405f8c5e18a43aa8224806f18b4002805f006e018408380fb14fa0512083c05f0c5a07640ef8261029d03ee15c80ed050e2812030c05f0c5a01840ec40cf873a271c1424061806e06ac002806101f6033c298851f02ae041c07681f10289041e1d080c707360e745ed80d70572072a067c62f019e294406c86090bf2228a067c39f04ea0e840a48041006218bc07680e905ba0514909873f06860cdc06780e700321bf207dc06103be00dc13a83a1018e0e6c317839d073e001407d814503960d0c19b810d146e044c2cf86110eda2f6c06780d10e7d03ee1cd862f073a001415c80ed050e1cfc28f8bdb034205bc0184061806e0e6c317839d000a07c40a282b901da0a1c39f86cb01ae147c0ab80ff17b500de13a81ab07420e6c3178629000a0e1c1c6809b00c203ec11d8237006600dc0748b930522093459740fb80be18b40ec40618136017c13a839b0c5e18b41cf800501f608dc0e3823f00c201742e6843f0c16186424c84a10d161abc01a87db0e7a034c39d40fb800a017c04d803703d60e6c1cf824300c20174253883c80bf0e6c1cf800500be026c1178231006e018407d805c80bf017c13a803103560e84063839d073e00140a2806b03e23364020814905f20ce419d833500ba041c05488c3035e2274479802b112a04b400e80a5155d02a613a83a107360e7c66091c1003202a2083c3a1018e05140f8800519b20ce4032833506760e6c317839d0c52041c38b8a150eae31cc2e281b2820f051466c833b066a1c4207fc38d07420e6c317862905d60d041d987110b8e1f9a02fc62f000a0a1c15c873f0a3e09d439e836d0742031c1c682210d4203b406b81c10d960b4438d81ab073a18a402f825f04aa041c2e085bd027d017e1d0838d01da09d40d5839b073a00140ad8035006607241758b930806346c1d9848900c2017c3f381cd068208b410c801d168a31dc40388c7117e224446188bb119215242ea877506521b9c07f415b81da0b440d5862f073a18a4002809d02b604ac08981cd00ca17142e5813f9366301c08282f7005e007440388bd118e04fc462428787360e7417982f50eba1d6c5ed428185e60bd4157425584be04ac12a425f874218bc1cf859f16b2179c3a1421991b20a0447541898c5a00141cc81f10312076a106c62d03ba29f40ec835d0d4506be46188af02da22d20d5c1110c5e06bc10c82b10356096a0d7c62f0c5a06bc12f825d057a0b240ed41af822218b400283130616051404d81eb0fa207640748b4a82ef05dc17382e5055d05de1ae800502ee051419b89da83570bb417582ae834b0d941b3807c82eb006c00a414f82e600c2088c62f0c5a044207dc4a11079031e31487a103390246195921e802b305c76080151d8a108c20583a908960f6c1e483d51d85005600a85a11d8100560b38e7b002a3b1c04888e31d8502461cf80151d8e27fc2f140258a4a03ec063802d004a005413f81a5080a03ec0128015008e053c020817501ee4b6c2bd841f177620a417c80910555053e07d8025002a011c0ba80f70dc2169c0a78c0901210696063817501f6009400a80f7005a09fc00e819b1de90096170802482eb00b40d2801502ea196c6a683a101f618cc370920b03564db477641ab9a9a069400a802d26c235341d080fb0c661b84905802d02ea2ab40d584430276031c1998aeb1bc237ac22887bb08462e5a0d5c6e1018e3bcc7868aeb1bd905d60d28015074203ec31986e12416031c01684ad180614dc17c856104fe08e4988821081f703ec0d58015008e00c40ba8c09005a353407b93e1050903ee0d58015008e00c401680fa83570b040d5417582ea00540128cb502ea0b0400a41ab996a00920d2c02503562dd20bac02d003a3b940168ef9008e00c41d091a3076a183a07dc01d07cd03de60b80a99dde02a477e802d1e2603dc78489a7143a3a2a07bc0a91dfa00b407b8ecd04ea3c8c77784f51e2503de77780a91dfa00b478980f701523bf4621802481ef104c2d440a9815200747668815004902a605482751d9a069401240a99e4202a47898eef1e460074766802501ee3c742208f09073e1fe48f180fa81ef216401240a9878a3bbc05480471d9a06bc17080091e362bdc1ee83ab098e130428c871f17b502a601285408123098404880c7041a0052048c02d002a) (ReplayFast.packedGroup 6 0x134c47090a48073028c01e84ad13fe1fe485281c3219100de4bf835b14322a1c85292e9218500d654290c2806713644b6402b800a00ac001402f88464302015c62d0c5213dc01b81ab0742031c1ce8067005603b40198561006e0e840638035002a00c4017802b03560e6c1ce862d073e0014028803900ba014c9af405d87420e6c1d981b70512154c2de84fa80a746dc0a0909480971ca484a4033806e0e840638035002a00bc015804b07360e741cf8005006603b467b805100720f6c09183ab098e134c0db8f571eca1d447ac4051805603b401a8031005e0df401b81ab000a0bcc17582e5191a0ecc03a80ff0742031c1cd839d14d2041428088c101f6073c51c8807212242746358f52806b012c0d580608067012c0d58061005e00ac168804b006e00f40188053112a00cc05183b3036e049c17787b3113a23c44798549024900ce1d080c7006e0144025802b0062014c0178035071a0df43178629000a017401981af05e60d04101871080670e841cd862f0c52001417582ef006600e404e805f00ca04ac116824d0e1d017e1cd862f0c5218b41cf84cf087e1714387405d912a1a1c168838d06fa073402e88b902fa116c17788af119e23c411183510a9207fc9c9882680a30e841cd805080bb0e6c317839d0c5208943b082f30ec62f6a029c3a1018e0e6c317862905ea0bb417880f1035e0894028ca690a02239201ac62d000a076c56781130256014407683a1018e0e6c3178629006600d417982eb049a089453488e4805f00ac1c2837d009600dc0d583a1018e18b41cf8149136e0c8461281dd01da2254058802f05c6230a017c03700960e7c1d080c7136e052401581ab04c20e6c1ce800501c200bc44e80c5014a05747aa8f6509ea3d62017c261070a18b4651837d06420e7c1d080c7136e05243178629027208b401988f305e60b9438888f111aa1ba484e402b806e06ac1d080c7073a019c1f1839d0742031c0d5803700a6019c025839f136e05243168005007a017c0f88a7d0116076c5b7803106720cd4479805d113a230c0d785bb005e00ac46b88950a8e0b6404840678022016a02fc1450c5a08240ee820d00be0d8c14c86ad093a060c1ce839f0ee211fa029c62d00ce014c1f1820913aa0512029c067006e06ac1d080c707360e740298145013607ac546806c80cf0e84063808b00d5014e0d583a1018e00dc1cd839d0c5a0c540ee8189010a00c2025c03703560e84063839b073a019c0188053010a125c1f1804a80a7019c018803703560014029807d0021014e076806700620e841cd800500ea0b9417482e3007200cc03f80870146014c43880c50c8210042e4813909f61b94049809502da231c4338890812b223443388b08127223c43388b6810f001401c83a1073618a404385010aa61eaa043c0050066027401b81ab0742031c1cd862f0c521c545348199118222b40b688b280ff0014019809d007206ac1d0839b0c5e18a4243831f076612440898589049a1c540cc407581da0e341be803703560e84063839b073a001406d80d714ce2994308854f0a96055c1dc81b706820bac5348075118101f631782b9050e1ae2036c0850041019e03680ed00cd01b6316818909e61e2a033c03703560e84063839b073a0abc1ba808718621e2c15c842f00fe021402dc1b9207d00de0d5839d006e016c030807120a206e461283e303aa05dc0768281010e0c9c03f406180fa085c0c4806101da021a02dc0370356016c033806d00c3024c317800500fa062415c80ed050e0184383873c80fb024c31691b3157201f2045c62d070a062453e406d80ce016c01b8093035601b42728c2503e20332036c68102a1019e036807100b600dc0d5839d073e1a040a8806680db01c40d5839d073e01b4033c1b90172019a036c05b006e01b40718559064d01b602d806d059600dc21580930a62034c06a82af00fa025c11881d102ee1e62036c39f008201c402d8037012606ac1ce800500da022c28f807f0a6203b407480d100fa025c10f823303a205143d7874880ff0abc03f8374811701c40dc809500cd01fe1cd862f073a1f3c1ab8be90e7901b64dd832d0409016e01b809303560e84063839d073e016c04380ed01de01b403f814b14ce022c054807104ca419c83d850f054e2332054c3a1073e0104054874d22ed02a61cf804101523e748c389c320f502a61cf83a102920e7415388cd119e143c4f4408b829605ec1cf804107420e740a4808b1536233c153906f0f3e4212045c39f074205241ce801d13d2233c15389c71f2101fe1d0839d00fe037c2f78534810f024c1d080c7055e0dd40308b8d01b63234036c1a5059d01860aa806080b7024c1d080c7073a03a4157837500b61534533853500c32d1c03f4037835600dc13a806100320e841ce839f1dae3b5476c8ee30d9a3b82030c037073a08e403681ab006e0184074862d000a0a9c8e1824b01160be413083db0766031401a813903b501b61cd839d069d018603080191dc20e841cd839d030a39f2030c0cf0061017e3168a7d03ba0d840a2405383560e84063800501d2014c02d805f14ca2dec17280350136072a02fc3a1018e0e740028b8d100200d4065809b1011016e4dd87b712c5014e074839b073a2f746c586090a9a154c0db8a50806f06ac1d080c7073618bc1ce803706f6)))) (q (q (ReplayFast.packedGroup 6 0x15e45c38b7723d61df428384c70206003c3cd813d0daa34e416280df01b209443c2400d8042010c0488053134e023c185831306320be4520800d095a19d420884c709a2003c05885790efa1e6c36a8323028a02e47ab828318921c5c38986330ed6157420e40b986461b5402183a30cea0e7c00d80150006081c105804f03d6020405c84610e2e1c4c0a1808b0c6618443b540b1873e496c79440219482003401084ad0161023e520800d004212b404780b180220f3c03781a6811f014c60186d50e12003a029ca410042023c2d080b12146014c02a8820818719d4188812f03be491c007408f8042023a029c0b100a63f4a010ca41048a12b433a839f001a00441e7806f002a006c061400d895a00c4037805b0042302400640498092016a063c4ad02d6033a062c0b121450246048904d00124d640624091818a031c85080910da6003c13481730056079c71e40c7818a1b84048c0c5018e42c4048801315d6034a063ca2f018b305c86980c71eca42c406289ff217d031685890d3018e3d9426980c4818f42c406380d301a20244070c897002503460488045217d031e86980c721a603447f140d3805638f2068c09100261e7c06840c7818e003c18c8a8e812300ac71e80d30b42024485840d38b420344858409188660eb497490d70cea0e8c1cf925b1eca024426c8303001d034606890be818b00b406240c789a212b467180c681a300b486985a9005a434c2698a1d1ec9033e0ce8066809b0f3c0264049848a012203bc39f00ed033613a827e8197002407240af815e0bf2063d0bf018b16a486940b984c20a0c0fe8172801b23dc05880b9018a004c9168479004200345e98e16818b23bc05cc031017203145208012818b04040de869b001e22240258e0681732b8c01840b1805a429c05183cf0cea02c42b0818101720044520903c8173158433a8b67216215e47e9831112660c1c117811c816329041e7903d016242bc162801081630f3c81e80b1216242ac1c1844b015102c6021801081532b544c4931081472ca4022802d0146004c853857719ee2ec47e940a38026287401690a71c5a3d54054869b014502a601690a71eaa025c01391ab1fa5029683480472169028e4d8800e813b011c0188edb0cfa377204dc03108f2116204bc03108f20c6a04ac03100de0812049c0470081009e0138bb1216200ac99c808c804f424404984ad080a40f48488027012a33dc41091e5215e19bc07581ac812b2f5441090a30086007c8484093803e428a029d0a301263374848903d1c5a079c5b390b113c6014c857409380261e7c8514091a1a6134c858408b8892008a041cc2714c616fc04140358f3a1bd41358034810f414c0809050810b2454009407f89660f34205407d873a2bb203ac33d066a2b0a035cf5704ce424a030c42523510176853801300ba017e0158e3280bb10945a7933124fa3f6400a8afd2199014e55a814280a319ac357404b89a2245201fc14503d6082a01cc7a3042e004201bc79f0025003e0078015007e00dc009801b020242ea007c0370026012c85d800f1c72305c44b90ac801f003c55690ce801f003c824804b217600fc01b80130022309453d90ad0f3e3f7c18f8038801f012c85d80370026003c7ef827b00a1003e02590bb03de139486c80370026003c24390e100a64d6486740538aea1bdc59990ac809700fc01b8101002500fe025803f2175012e0298fdf1762438418c80370026012c86786cd0352437a029c03f217600dc009804b00a31e7c867404b982e42b401b801300560b7c71c403f982e42b401b8013005a433c021803989ea438201bc039006e433c0b38f61134e305c8564037807e00dc84e403f82ce26947b0403796ce438466e867503ea3f7c71c81ed02ce3d8401b85610a3a0bfa01bc03723d100e65209048806f0be41828d1f213900d60cd9092802700d484a803f00a24294009806b218100d61228c17214a00d401b8e31002609ec8604037806e091402590410026430401690b30072430c1d1803d00f90146009805c807f410401c80508027004c01bcc172149004e0298013007241048598061006e017c02c8319151e021201bc013007200d602590408027004c7ac84d3006a16a4859401380fe4104009807509a2431c01f803680eb01fc8208013006a42cc022803f00ea431a01bc07f2082430c02290b307ba1fec7ac828f006d01fe0258061218601fc8598a85098e134c6768f5880ff430c1ce91a3076a38c201cc0390ae6430201cc8f7216601fc01c8f59010e42940e288630c3a431a043c0391eb212b411a408593fe3d6203fc02b1c6101ae01690b300d6012a03eca8725d101d6604892f2149012e02590c1008a42cc008801b002a01d40ef84e480eb27fc7ac80e9000e0f2c2638ce680db2f640ee404b955a38c450d804b0f8101ae03081091eb200ac00d8e31002a0f1c49e805880c3018401581e71c610196134817280c3431c03290c109a20eac03083db185a05ba032ca1b00c3431c32c8f5880bf00ac02990b301e627fc7ac800701d20a0c66f8a8e80a716a450e805280bb28bc860405389a63d62028c30d00a21a6c8634051a14a430c02890c1005a1b8408590b321920f744839357181e3d62028c6e5214a430c2688051028616a411e405184c2335486482c5150a42ca01cc039098e) (q (ReplayFast.packedGroup 6 0x2473b8e8517c23a0a004c143245a076c0ec815906460ac4076800901ae00a403d83d480230004023813500e2068c0b781df0032004402286751502256c47681f905f2065414e844700263ddc73e8f711eea03240c040138032068c9a985dd1d1900460008047026a0074007cf8d182e00ac7bc88d11bed0036000801d03460e8401691a303ca37da004c25901b5001635b840f17e61a3c5704001800a09c40004005831a0006025801b002a0004008800f000a00340098017207601ac0044017801a004c025801b002a00040088005078a01245ea800986d20242000c00101960024008804b0036000c00a862d0726052c4354011802e0c3400880211fba0034009804b0ee63f4a010c0110002005c01080910096003400992370262232a008c005001a0042010c00f0066001402583c5001a004c3b785750036005401080cf0cde309410b8a7d06420d8c8e486b2804300cc006876f0292003400980050aea0024599926d0056110c99c88da801f000434d800f000a003400980171762024427a8026802f0014025800d014e004a007c005001a000400b800f0082004601b804a801f019c00080170daa012c1e283190b4e1bbc5fd827d00b60e645928a56800b00145998033214e00cc02f804b001a0382002c00b0066012c0068013214e001444b8e328003012c1e28033001e00e4017819f0002425c01e80108003008400091db00a1008601c803300422ccc8534021807200cc017819f00a6008400840538746014601c80330096003402e8043012100f60da815c8043003c01c8033005e067c84b8021009500be007803900660c34853800d005e00f402580132662005410b84e503be07bc13c86831c662af404886b50896014201ec039009600cc0068013219a00ac1618e328073012c1e2803900a6016c007803d00ad019e036801480af012c006801300ae019c7ee8e07061a34bc7e94067801a004c2bb830d00960034009919723d642aa02bc04b001a004c02b8577061a465c44490aa80af3f743b98a7b1fa5014e01e803900a6012c00680130f3e3eea029c03d001e0c3402b80530096338c2b38e2d001a05a400940578096003400986370f3e232a029c04b19c63f4a01ecc170072003c025803d19c640f201ec00d0026014c0258033007a29a40bf820f002900f6025800d002600f499c807e80a7003c029806714f6003c01c805300ce0e6c9368e1680a7015c8ee403982d6012c0068013014e014c5d8806d00720052036c01b009501ae5d8804b078a2f540634067805638b2029c00d002602442ba91b7001a004c0b5804b0f3e010460b80268097014c006801300ce01ac0208be1009501ae006804b008a0034009804b00d6028c5d8809108460034009808d00cd01ae15d804a80cf00cc006801300ce01ac53d84291c6501ae033800d0026012c1f78c2280d30c640904067809600340518013178600cc006802e80a723dc025c04b182e0312025c04b1eae00cc85a800d183a004a025c00700a63024851802b1c5e00340098425009640fc0f988468097014c60490a3001a004c0158e2f084a012c4af81df108d014e025826105120a0c147828d212640fc008866f041201b2025c00d002600ac7178429001a004c01990b5001e00ac717804b018a014c26a825680a700340098033216a014c046809080a700cc85a800f001a004c6278fd5005638bc02580c5090e0c7c087839b06864b3c58d4033982e00cc016800d0026428c2118aad1c5e019c016803314363d5c85184d900a5019e0c9800e80a70034042403382ea0e84936803309ca077c02983a124b6305c7aa903d248e003c0298c17207a0e8492d8f550066309417c866f001a004c033809100d22fdc8484067805638b403980c11fa5014e50d80330036005461284e5066e085c33783a1001a004c0298303001e019c936802b01f209246f8406789b2015c1d64053801a004c43f80330036005427281df07420034936805280af0034211801280a700ac0098e351eba41142129247001e46a406080408067003400985730066014c02b80410e5e0244034817480af006c1e3801480a700b42b98066806700b42b9805b0022003400986e1005638dc57580dc8043006c0da8014801b059c010800d0cea00cc02b81f50a6e347c2b082f9069a024466e811f00a601ac03b91e91c7501de98891e91c6d01ae7ee93111fc1015e010800d005a29040198066806b015c2a140339482059c010800d069a024401a868900f201ac60b803280d701e400680350c4e29040b38021005a19d403b808f144a00540448bf5003601aa044c02d03c101e60068a41007500d6520800d006a00ee66e86750a1a00ea01ac035001a28bc520816700420d3404880790067003c0198f291ea61ff479f4033811200cc5df903a81133f4c4da9090806b003433a8a2f004216644308147002a003c00d8167004200341a68091005a3d5c01a90a2801b0034010808919ba38ca044c00d004202240b38f5a811300340448a41033d022600680210172022400840b9801a008405c8fd902320034010887311da002c85340b98042030a044c3cf011102c636984e10e2a153c260408f804200c4512805a80a73d8c9888f5e804319d45208200801b00342568a41033900360478021063219d402980430122269c0068a6f05f2) (ReplayFast.packedGroup 6 0x140008023004226bc0008047006219d41cf92c9005a03d400f8033003607ec76989a71db1006e00d8ad4806700040559117134e43ca010c001015619d4014802d0046001401091a1009a1b8a010c001008e00c40168021134e2922014c023004f00140008047134a00c2011c01100020014023802311de0812011c6750bba008c1cf8001134a43e433e870480472694320839f0e0a16840f390e50cb210cc48d90fd02e60eb413084d321ee19d400080ab0da602c4056841f099e280c1d64021a2261964874401f934a445433a89a717ee43c200bc675086e0e7c00086e1071214dc68f8ca1002e2e741c680b70042007c11584e104ee187a010c7650cd1007e023863f0c61005e1858313007d004e30c85370afe0264010400f8cea00040558023011612640418c1a80170004023818f053634941c682211501002653d86750002011c0c7831904c612e432a40058026003c0028001008e04d40048f970016005c7b581870c5600040388f9f008e47848d385070c462e1c0b980bd0081005e0078009048a00440228f86801700040078009001601140c3400b8002003c0048f990026011c09a80711f3e00147cb800b02f23e72005c001182e3dec023800b1f0e0e748fb8a330896064456a8a350081002e000804704a6278c1f08e8300820a7401580ba8013004c00480050016005c00f8f6f023619d41cf92c91ece272c208401f8002005c0058675000a011c09a801f00323a1c2ee815e803f19d41cf92c9000219d4023878117ea006407b85dd0a29005e0058675002600040238135002e007c7d88f71003a0a9c7c6824b0032177464a401f800201c400f8029004e3cec0598f74804f007c0008675004e17741c1844b01522b542bc81fb1ced009e019857913c6127a00fc0010cea00d400f8026806b19d400080191d1a17744f2401f873e000400f8035054e39f40fd825315aa177c7b4403587c2006403186c102c9007e015814b0cea21ac30b82f926221584558841a802f0004023813500e2002c0028fa71f5a3eac7b782a7049e006403183051d0e141c01580af1e69002e00980050002011c09a8071002e002c7d38fad1f56007c79a831900aa00d200fc57913c602a47c5801b88960e0a005c001008e04d400980170036007c014800b006a0be401b8f3b1cee1eec01991f703f6112c34b40378af24c440a940358002011c0c7895b05aa08bc1108b631801002e000867500521774476800b006627945bb857913c64c447bc87f305f21b54601403392060002014c00100e219d4013c019003a3a3c2ee8f92803f305433a8933045e0004023818f003d006e0008047026a01c400980170cea063c7d98fb100363cdc60a8933045e007e02a802b0caa07da00dc9e3170e1b047c64017800a005c00082c502bd005e0008047026a01c40bc4013801e00247ca80010cea006474285dd037d003e00480050002003c7d0801b037d003e00780050002011c09a8013004e00a401a801f00663d9c00b8f6e806b0004002800f0026011c09a8027005200747bc83bb1f1500ce0098001008e04d4002800f00120f14014857514d6009c0198e7f0ca63a1a019c00100e210140238be1005f01a40204029804e00040388fad1f0a25641394027800201c40138fb914263e4c0158bd31c05009e2ba924d088200ac6fb87a91bf9004e0008047026a01c40028fa71f66004c3d48f8c8027003c7d88001008e04d403886cd1f65003e0008013147e004c0138f81001e00247d18575000a3e9c4cc91eb1f5d009e00280131f4e00444ac8f8c8027000400e8009000a004c7d08f890037256401581631ef9004e000800f080a0014023857514d6004c7c58e8717c2180c0204013801e0eec009401787da21ea009c00f00261ea47bc4013801e15d49268013002b00ac6fb40138f52003e00480050002011c09a80711f5a3e940088f9312b23e1449788551f6d00260098009145e00547c08f991f5e1b4c0074015945e00b4000821300260024000802d074200540088730802b00b400a86d31f1e34bc7cd4015805a2bac0c340138002011c09a8071002a004c01680111f250056004801b0002011c09a8071002a005c0138fb502f23dca013c67507424b247ba83231a3e0c2c189857f000205142af8ca1013e0034010c207199e020200dc015000a3dbc08f8faa8027002400a8013002f19d429b81471ee5004e2b080110002011c09a8675001200b400280711f1a004c1599310802b19d400480050002011c09a8071048a0074009c02d07423e2c7c98f8d1f1e051c96485610b32127c7c84009945e00040168047026a01c40088f931f1a3de40098f8700123da43fe80351e5d004e01683a100263da43708aeb0e61004e0168c85000201c47c98c81095a09a40328171044e00ac6fb8425249a4ecc57281e3075a34442b2856f091a135c1518f9080230074000400f95d600ac6ff4009800201c40cd80090056380a006c019004900260f3843310be05cc3768684800b00040238135003a003c0008047026a068c038817104c2004400c816f03be00340a18005182a256c47782f91d123a3c7468e7726263a12002c39d234600040238135034601c40b88261002200640b781df001a30040a187d70c820024315825d0b4e188c36381d3029201045f08fa31f4a15ec00240098622))) (q (ReplayFast.packedGroup 6 0x44003400d803a001e60b802b0042003400780151bee059c010800d001e00040038e41043a399427a8e58802b003c00080071c82087473284f5134e3962007c007001e000400d89a702ce0a12007c00f000e00040238015006241448338319084a30948ee813304090056003800100e2005487a8161220100560078001002a251440d8016802b0004212808d075a03342698016801f002c0038001001e005403889e9249a006c4a24015801e001c000804700624144833821d0049003e1cf8001134e005410d400d801a002c8a78001001e1802006c00b1cb6008400390f7001610942028001031e02940389163008e2d3c20680410ac20ad408b8872800f002c000818f000e02946bc8d751cb601c48b1800d229e109457293b3249a271c1d6853f0baa12342b2884b109e211438c84db04d2473c1f2400d801600040c780a5073e269412340078002009c0168007128a0e7c4d2821a800f00b4003800d0ef23962003c02d0052009c00f871b000e496c476862d1cb235c46b68bf504c21a6426384b3096a0eb41d585ad0ad610b429c8838805b13d4014c001004e01c473280191e02003c8ac8425075a271c1a384c715de3e4a013c001008e009c838817b0156419a013c00b0002011c70e816120ce0e7c013401f8002011c014817b003e38740b09070803f0004014817b003200b400f8f0102c23782016d16f02c2398a00fc00b000200a40bd801f23861fa417c8c25000a00b4732924d02522d52016c0010052007c122804714ee0c1428380af012500a6005801f0002011c8ab9067054e01c48ac8b7f23863e1c00c82f9060a3bd40948058803f002c0008047073e007c013d25b0129007e1cf89a5003e00540b24021801644940108001016a00ac72780191dca00341cb9122804300840b391228043002c8928001016a15d48e38020803700ac007801b003a009c012c00b004a27a49268c5f1c19009e023804300e2021a012c0252202058472040258452005a00dc01d21ea087400d80170632120455b401b801645644f48059156e2ddc7c391eb098e001c6759154802f0c6461280050222496a00ad25b001b002c006400f80160e7c92d800d80de0022005c001003a305c006800f005a286c7bc800b1f1e1b4c57580148017002c0008795002d003600b800b04ce0d1c000400b801628bc0008047001e101400680410dc2005c038802d003602d40158aeb1cc9006e007802d25b6006c214802080371b8400d400d80020f1c006400b801e00b41d0802b1c82305c872800b24b63da2010c02b1c9d006e9b6800e802f000400e802b0002011c01680170002011c018800f005a387450d820509ca077c7a2840500c21094049935b018241b200bcc1720ad003e000801d005a005c0158e59005a0004023801720ce079c50d8f87001e1b84923915502e6353413091230b4e10cc8d48040802f00040078047143600ec004400f805a003c87a8001008e419c1d0801722ae0a9c5bf925b1f0d005e007802d0056305c30d8e590b66448a007c00f14360022007c001002e006c00c800e803700040238017006219d401683a124b62fdc1424017800202ac02384e5184a085c4308473066e46cc349400f805a009476a400b884a4d6c0c990fc80130004023800911de00c4007800b001223bc002800119ba00646f4886f01ed003e00488ef0012002c00280f50002003c00c89a71dd9003e10880008017006c0048cdd0002011c0c7867511de19541318005002e0e7c0108a8112b607e400783130015003e36a8d39001e0a7412d826102e2068c661400f803206540d18e9e801700040c7800919ba19d400d802d015623bc002839f002e1954023826300422a04110838d0b42003c309938112b609b40fc80330896002c013863f00fa00a2019c0010156020c904402989ce2b5421d86592069009e8f083f70cd20b6c0cb402183be491c0b781a300323a7c51980f6802f00244778009002e29ec6338675003e028407a8009000a03dc35f93e0802f337400d800911de005c0168005003e009c36a80f719720082013c8ef005a300c17c80210862269c6ef40219dd224f46f2401780020014004802d01560aec4778cdd00323bcc78b881b1bd9004e17c84308013006c00b8011000a0024010915d1a3e0be429b8561002647a472f4021800202ac8b48579096a134c2d09128802f0014008801b0002011c1028009002e008436d8c0305f2009c2d08033023210c401440338056393c4d38e5a804f00040558026804300040558021004f458c4d385a1225d008601085a10056396c4f78e4e8043009c2d08119004215e4014c8732249008601082f918061b548af8ab722550086988916113de44b200bc0050022006c00080090a6e347c2b082f9023e004c00b931123d2398a00bc0ab23d23992009c021003629ec00b4009801200840008047040a006c0088675000a009c0d88029201a1b5460182f906260c2c01990070a6e15842c59311201e075c0f48013028900ce2d089a71fe900a602a801a804f26b432c819b10de13aa004c001008e081400d801101560014808812f001245b432c80b480430004002801b00220064010402396c60882010c0251dee269c60b8ee48037008c01380110046006c4a680008037008c014801b0002007c66e809c803f0064000401b8052) (q (ReplayFast.packedGroup 4 0x7c13789b102e215d43b4401f801a305c000800f043a007c4e0914a803f005c002800d182e0004023800f012e1b544e0801e8043003c00080470b29007e0058c17000208740068047228e068c0b88261005609742d38e5705f2010454e91e8802f00140068c170002003c10e801723c2141c5be87a92295005e0078001008e000c2ca80158daa48b400080470632169c5fd827d0732295c0278cac8007000460b800d0b1a00040238003001e005c0158a1d0029005e0208be1001d000e0058c17001e000410e800d1842141c00b800308ca0f5425484b70e6e2a72001c00b001e305c0008047001a005c1ce861318420874305859f0006010400c8ee707e22f2a001c001031e000c18382b501aa25ac92b862b00ea02fc3468310802f11741c1401580120004023818f0632005c00a80750906185c92180d512d618ac1888933045e008a00ac001031e0c6400b8075062e185a006c0150002007400392c50016000400e80070032003400f8f0300422874741401f8016000400e800708f20e7492d8005001a007c015821d008e0084733893d005d0086000801d11c6001a00fc39d0002011c92d809a801b0004006801b943a00261e78008802f0004023818f24ae169c680862b0622195c4994015802a00440038045143a002200ac0fd001f) (ReplayFast.packedGroup 3 0x8011143a001a000c0030002007400380090089000e002800f00060f3c23c8c170002087400680190376062a002c00b0002003c0018479182e004a001c00b0006003460b800f002e23bc898801b073a000400a8ff9008e416c92d802b000a46ac729401b8016003c60b80030002011c006905b073a44fc92d802b000a21bc72940178016305c0018001002700346824003801e006c00b800d182e003c0018001008e416410e913b005639441ce925b000a26b40f3913702e6098400a8ae90026010200bc003002e002c000821d00420c640944017801e305c000821d001a011c04b8005002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42083 : (runProg 6 (evenMask 217) (s42083,get4 s42083 0) p42083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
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
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h54 h57 h68 h69 h73 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s42083 := ⟨⟨⟨⟨⟨⟨(R u65 Z23 65),Z3399,Z7451,(R u65 Z23 65)⟩,⟨(R Z1172 u21 21),Z5255,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u68 Z1864 68),Z5883,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u48 Z2466 48),Z6914,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3884,Z7548,(R (R Z349 u67 67) u69 69)⟩,⟨Z1342,Z5414,Z1342,Z1342⟩,⟨Z2026,Z6197,Z2026,Z2026⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7044,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4741,Z7704,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1479,Z5634,Z1479,Z1479⟩,⟨Z2186,Z6410,Z2186,Z2186⟩,⟨Z2985,Z7144,Z2985,Z2985⟩⟩,⟨⟨Z927,Z5083,Z7813,Z927⟩,⟨(R u96 Z1646 96),Z5775,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2327,Z6586,Z2327,Z2327⟩,⟨Z3132,Z7253,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3512,Z7470,(R u68 Z179 68)⟩,⟨Z1199,Z5287,Z1199,Z1199⟩,⟨(R u54 Z1927 54),Z6052,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u112 Z2485 112),Z6952,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z403,Z4200,Z7587,Z403⟩,⟨Z1364,Z5482,Z1364,Z1364⟩,⟨(R u112 Z2067 112),Z6294,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2822,Z7078,Z2822,Z2822⟩⟩,⟨⟨Z694,Z4829,Z7729,Z694⟩,⟨Z1515,Z5684,Z1515,Z1515⟩,⟨Z2226,Z6436,Z2226,Z2226⟩,⟨Z3009,Z7170,Z3009,Z3009⟩⟩,⟨⟨Z989,Z5139,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5801,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2343,Z6622,Z2343,Z2343⟩,⟨(R u54 Z3166 54),Z7272,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩⟩,⟨⟨⟨Z262,Z3656,Z7493,Z262⟩,⟨(R u96 Z1247 96),Z5348,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1972,Z6118,Z1972,Z1972⟩,⟨Z2628,Z6983,Z2628,Z2628⟩⟩,⟨⟨Z503,Z4444,Z7605,Z503⟩,⟨(R u75 Z1400 75),Z5531,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R Z2133 u73 73),Z6324,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2865,Z7097,Z2865,Z2865⟩⟩,⟨⟨Z739,Z4916,Z7752,Z739⟩,⟨(R u96 Z1558 96),Z5713,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),Z6504,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3050 u115 115),Z7204,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u68 Z1029 68),Z5178,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1762,Z5826,Z1762,Z1762⟩,⟨(R u112 Z2377 112),Z6670,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3225,Z7402,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3858,Z7528,(R Z296 u69 69)⟩,⟨Z1307,Z5388,Z1307,Z1307⟩,⟨Z2007,Z6158,Z2007,Z2007⟩,⟨(R Z2675 u115 115),Z7006,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z565,Z4644,Z7631,Z565⟩,⟨(R u32 Z1432 32),Z5577,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,Z6368,Z2165,Z2165⟩,⟨(R u113 Z2939 113),Z7126,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5057,Z7780,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5742,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,Z6556,Z2295,Z2295⟩,⟨Z3093,Z7224,Z3093,Z3093⟩⟩,⟨⟨(R u54 Z1108 54),Z5227,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1832,Z5854,Z1832,Z1832⟩,⟨(R u48 Z2409 48),Z6892,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7421,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3436,Z7455,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u85 Z1178 85),Z5260,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5922,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2473 112),Z6935,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z357,Z4016,Z7553,Z357⟩,⟨Z1349,Z5427,Z1349,Z1349⟩,⟨Z2030,Z6205,Z2030,Z2030⟩,⟨Z2795,Z7049,Z2795,Z2795⟩⟩,⟨⟨Z654,Z4759,Z7709,Z654⟩,⟨(R Z1490 u21 21),Z5645,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2191,Z6414,Z2191,Z2191⟩,⟨Z2989,Z7149,Z2989,Z2989⟩⟩,⟨⟨(R Z932 u81 81),Z5097,Z7819,(R Z932 u81 81)⟩,⟨(R u96 Z1650 96),Z5784,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2331,Z6594,Z2331,Z2331⟩,⟨Z3146,Z7258,Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3564,Z7475,(R u68 Z183 68)⟩,⟨(R u32 Z1215 32),Z5291,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u54 Z1934 54),Z6066,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2509 113),Z6958,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z475,Z4240,Z7591,Z475⟩,⟨Z1378,Z5494,Z1378,Z1378⟩,⟨(R u112 Z2074 112),Z6300,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2833,Z7082,Z2833,Z2833⟩⟩,⟨⟨Z704,Z4859,Z7737,Z704⟩,⟨(R u32 Z1523 32),Z5696,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2230 75),Z6442,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7189,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z1015 u4 4),Z5143,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5808,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2347,Z6632,Z2347,Z2347⟩,⟨Z3181,Z7280,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3735,Z7498,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5363,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R Z1976 u118 118),Z6130,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2648,Z6988,Z2648,Z2648⟩⟩,⟨⟨(R Z508 u73 73),Z4464,Z7610,(R Z508 u73 73)⟩,⟨Z1404,Z5543,Z1404,Z1404⟩,⟨Z2138,Z6336,Z2138,Z2138⟩,⟨(R Z2888 u118 118),Z7101,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z749 u11 11),Z4929,Z7766,(R Z749 u11 11)⟩,⟨(R u32 Z1573 32),Z5723,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),Z6520,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3055,Z7208,Z3055,Z3055⟩⟩,⟨⟨(R u68 Z1035 68),Z5184,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u3 Z1772 3),Z5830,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2387 112),Z6698,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3234,Z7407,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3862,Z7532,(R u3 Z305 3)⟩,⟨Z1316,Z5393,Z1316,Z1316⟩,⟨Z2014,Z6166,Z2014,Z2014⟩,⟨(R Z2679 u115 115),Z7010,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4664,Z7690,(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1446 96),Z5584,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2169,Z6375,Z2169,Z2169⟩,⟨Z2959,Z7130,Z2959,Z2959⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5061,Z7793,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5746,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2306,Z6566,Z2306,Z2306⟩,⟨Z3101,Z7239,Z3101,Z3101⟩⟩,⟨⟨(R u85 Z1122 85),Z5233,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1845,Z5858,Z1845,Z1845⟩,⟨(R u112 Z2429 112),Z6897,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7436,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3452,Z7460,(R u65 Z68 65)⟩,⟨(R u85 Z1187 85),Z5264,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1899,Z6030,Z1899,Z1899⟩,⟨(R u112 Z2477 112),Z6939,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z379 u4 4),Z4072,Z7578,(R Z379 u4 4)⟩,⟨Z1354,Z5441,Z1354,Z1354⟩,⟨(R u48 Z2041 48),Z6218,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7068,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z668 u69 69),Z4771,Z7714,(R Z668 u69 69)⟩,⟨Z1502,Z5651,Z1502,Z1502⟩,⟨(R Z2211 u11 11),Z6418,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2994,Z7154,Z2994,Z2994⟩⟩,⟨⟨Z941,Z5116,Z7832,Z941⟩,⟨(R u96 Z1654 96),Z5788,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2335,Z6602,Z2335,Z2335⟩,⟨Z3153,Z7263,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3614,Z7484,(R u68 Z187 68)⟩,⟨(R u96 Z1232 96),Z5303,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1942,Z6080,Z1942,Z1942⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6963,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4304,Z7596,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u75 Z1389 75),Z5503,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6312,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z2838 u115 115),Z7087,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z716,Z4874,Z7741,Z716⟩,⟨(R u32 Z1534 32),Z5701,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2234 75),Z6448,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3032,Z7194,Z3032,Z3032⟩⟩,⟨⟨Z1019,Z5147,Z1019,Z1019⟩,⟨Z1750,Z5812,Z1750,Z1750⟩,⟨(R u48 Z2352 48),Z6644,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3206 u118 118),Z7288,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z287,Z3761,Z7513,Z287⟩,⟨Z1281,Z5370,Z1281,Z1281⟩,⟨Z1989,Z6137,Z1989,Z1989⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6993,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u75 Z545 75),Z4512,Z7616,(R u75 Z545 75)⟩,⟨Z1413,Z5560,Z1413,Z1413⟩,⟨Z2144,Z6344,Z2144,Z2144⟩,⟨(R u113 Z2924 113),Z7106,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z765,Z4935,Z7770,Z765⟩,⟨(R u32 Z1577 32),Z5730,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),Z6533,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3077,Z7214,Z3077,Z3077⟩⟩,⟨⟨(R u85 Z1077 85),Z5191,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1796,Z5835,Z1796,Z1796⟩,⟨Z2399,Z6708,Z2399,Z2399⟩,⟨Z3252,Z7412,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z310,Z3875,Z7538,Z310⟩,⟨Z1333,Z5401,Z1333,Z1333⟩,⟨Z2018,Z6181,Z2018,Z2018⟩,⟨(R u113 Z2724 113),Z7018,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u68 Z605 68),Z4700,Z7695,(R u68 Z605 68)⟩,⟨(R u96 Z1456 96),Z5603,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2176,Z6390,Z2176,Z2176⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7135,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5065,Z7797,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1628 32),Z5757,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2310,Z6571,Z2310,Z2310⟩,⟨Z3108,Z7244,Z3108,Z3108⟩⟩,⟨⟨(R u85 Z1129 85),Z5240,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u68 Z1851 68),Z5864,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2433 112),Z6904,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3331,Z7441,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3460,Z7465,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1191,Z5272,Z1191,Z1191⟩,⟨(R Z1920 u69 69),Z6044,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u112 Z2481 112),Z6948,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z389,Z4148,Z7582,Z389⟩,⟨Z1358,Z5464,Z1358,Z1358⟩,⟨(R u112 Z2058 112),Z6224,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2815,Z7073,Z2815,Z2815⟩⟩,⟨⟨Z676,Z4780,Z7719,Z676⟩,⟨(R u85 Z1509 85),Z5668,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u75 Z2219 75),Z6424,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2998,Z7159,Z2998,Z2998⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5122,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1658 96),Z5797,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2339,Z6608,Z2339,Z2339⟩,⟨Z3157,Z7268,Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3618,Z7488,(R u68 (R Z191 u67 67) 68)⟩,⟨(R u96 Z1241 96),Z5307,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1955,Z6100,Z1955,Z1955⟩,⟨(R u113 Z2556 113),Z6968,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z498,Z4404,Z7601,Z498⟩,⟨(R u75 Z1396 75),Z5507,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2110,Z6318,Z2110,Z2110⟩,⟨(R u54 Z2843 54),Z7092,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z721,Z4903,Z7746,Z721⟩,⟨(R u96 Z1548 96),Z5705,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2247 48),Z6500,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3044,Z7199,Z3044,Z3044⟩⟩,⟨⟨Z1024,Z5163,Z1024,Z1024⟩,⟨Z1757,Z5816,Z1757,Z1757⟩,⟨(R u48 Z2363 48),Z6652,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3211,Z7292,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z292,Z3829,Z7523,Z292⟩,⟨(R Z1302 u81 81),Z5380,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1996,Z6142,Z1996,Z1996⟩,⟨Z2671,Z7001,Z2671,Z2671⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4596,Z7627,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1425 32),Z5565,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2156,Z6358,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z7121,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z777,Z5028,Z7775,Z777⟩,⟨(R u32 Z1581 32),Z5738,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2285 112),Z6540,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3086,Z7219,Z3086,Z3086⟩⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5211,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5850,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),Z6887,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3260,Z7416,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z336,Z3880,Z7543,Z336⟩,⟨Z1338,Z5408,Z1338,Z1338⟩,⟨Z2022,Z6192,Z2022,Z2022⟩,⟨(R u54 Z2749 54),Z7039,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z628,Z4716,Z7699,Z628⟩,⟨Z1466,Z5622,Z1466,Z1466⟩,⟨Z2182,Z6400,Z2182,Z2182⟩,⟨Z2979,Z7139,Z2979,Z2979⟩⟩,⟨⟨Z922,Z5069,Z7802,Z922⟩,⟨(R u32 Z1642 32),Z5764,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2314,Z6575,Z2314,Z2314⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7248,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1148,Z5245,Z1148,Z1148⟩,⟨Z1856,Z5868,Z1856,Z1856⟩,⟨(R u112 Z2437 112),Z6909,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3339,Z7446,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z3432,Z7452,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨Z1173,Z5256,Z1173,Z1173⟩,⟨Z1865,Z5887,Z1865,Z1865⟩,⟨(R u48 Z2467 48),Z6916,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3885,Z7549,(R Z351 u67 67)⟩,⟨Z1343,Z5415,Z1343,Z1343⟩,⟨Z2027,Z6198,Z2027,Z2027⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7045,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4751,Z7705,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1482,Z5636,Z1482,Z1482⟩,⟨Z2187,Z6411,Z2187,Z2187⟩,⟨Z2986,Z7145,Z2986,Z2986⟩⟩,⟨⟨Z928,Z5091,Z7815,Z928⟩,⟨(R u96 Z1647 96),Z5776,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2328,Z6588,Z2328,Z2328⟩,⟨Z3133,Z7254,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3514,Z7471,(R u68 Z180 68)⟩,⟨(R u32 Z1206 32),Z5288,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u54 Z1930 54),Z6060,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u112 Z2487 112),Z6953,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z459,Z4212,Z7588,Z459⟩,⟨Z1369,Z5487,Z1369,Z1369⟩,⟨(R u112 Z2070 112),Z6296,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2823,Z7079,Z2823,Z2823⟩⟩,⟨⟨Z695,Z4836,Z7733,Z695⟩,⟨(R u32 Z1520 32),Z5686,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2227,Z6438,Z2227,Z2227⟩,⟨Z3018,Z7171,Z3018,Z3018⟩⟩,⟨⟨Z993,Z5140,Z993,Z993⟩,⟨Z1712,Z5803,Z1712,Z1712⟩,⟨Z2344,Z6624,Z2344,Z2344⟩,⟨(R u54 Z3167 54),Z7274,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩⟩,⟨⟨⟨Z263,Z3688,Z7494,Z263⟩,⟨Z1250,Z5353,Z1250,Z1250⟩,⟨(R Z1973 u118 118),Z6120,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2645,Z6984,Z2645,Z2645⟩⟩,⟨⟨Z505,Z4452,Z7606,Z505⟩,⟨Z1401,Z5537,Z1401,Z1401⟩,⟨(R Z2134 u73 73),Z6326,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2873,Z7098,Z2873,Z2873⟩⟩,⟨⟨Z740,Z4923,Z7753,Z740⟩,⟨(R u96 Z1559 96),Z5714,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),Z6506,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3051 u115 115),Z7205,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z1030,Z5179,Z1030,Z1030⟩,⟨Z1763,Z5827,Z1763,Z1763⟩,⟨(R u112 Z2378 112),Z6672,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3228,Z7403,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3859,Z7529,(R Z297 u69 69)⟩,⟨Z1311,Z5389,Z1311,Z1311⟩,⟨Z2009,Z6160,Z2009,Z2009⟩,⟨(R Z2676 u115 115),Z7007,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R Z588 u11 11),Z4648,Z7632,(R Z588 u11 11)⟩,⟨(R u96 Z1440 96),Z5580,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2166,Z6372,Z2166,Z2166⟩,⟨Z2942,Z7127,Z2942,Z2942⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5058,Z7781,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5743,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2300,Z6557,Z2300,Z2300⟩,⟨Z3094,Z7225,Z3094,Z3094⟩⟩,⟨⟨Z1112,Z5230,Z1112,Z1112⟩,⟨Z1839,Z5855,Z1839,Z1839⟩,⟨(R u48 Z2410 48),Z6893,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7422,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3437,Z7457,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1181,Z5261,Z1181,Z1181⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5930,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2474 112),Z6936,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z375 u4 4),Z4032,Z7555,(R Z375 u4 4)⟩,⟨Z1350,Z5429,Z1350,Z1350⟩,⟨(R u48 Z2032 48),Z6206,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2796,Z7050,Z2796,Z2796⟩⟩,⟨⟨Z660,Z4763,Z7710,Z660⟩,⟨(R u85 Z1497 85),Z5647,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2200,Z6415,Z2200,Z2200⟩,⟨Z2990,Z7150,Z2990,Z2990⟩⟩,⟨⟨(R Z933 u81 81),Z5103,Z7821,(R Z933 u81 81)⟩,⟨(R u96 Z1651 96),Z5785,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2332,Z6596,Z2332,Z2332⟩,⟨Z3147,Z7259,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3572,Z7476,(R u68 Z184 68)⟩,⟨(R u32 Z1218 32),Z5293,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u54 Z1936 54),Z6072,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u113 Z2515 113),Z6960,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z478,Z4248,Z7593,Z478⟩,⟨(R Z1383 u11 11),Z5499,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2076 112),Z6306,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2834 u115 115),Z7084,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z706,Z4865,Z7738,Z706⟩,⟨(R u32 Z1531 32),Z5698,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2231 75),Z6443,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7191,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z1016,Z5144,Z1016,Z1016⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5809,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2349 48),Z6638,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3190,Z7281,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3758,Z7499,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5364,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1977,Z6132,Z1977,Z1977⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6989,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z509 u73 73),Z4480,Z7611,(R Z509 u73 73)⟩,⟨(R u75 Z1405 75),Z5555,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2139,Z6338,Z2139,Z2139⟩,⟨(R Z2890 u118 118),Z7103,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 Z761 75),Z4932,Z7767,(R u75 Z761 75)⟩,⟨(R u32 Z1574 32),Z5724,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2269 112),Z6524,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3056,Z7209,Z3056,Z3056⟩⟩,⟨⟨Z1037,Z5185,Z1037,Z1037⟩,⟨(R u3 Z1774 3),Z5831,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2388 112),Z6700,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3235,Z7408,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3863,Z7535,(R u3 Z307 3)⟩,⟨Z1317,Z5394,Z1317,Z1317⟩,⟨Z2015,Z6168,Z2015,Z2015⟩,⟨(R u113 Z2718 113),Z7012,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u75 Z594 75),Z4668,Z7691,(R u75 Z594 75)⟩,⟨(R u96 Z1450 96),Z5585,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z6376,Z2170,Z2170⟩,⟨Z2962,Z7131,Z2962,Z2962⟩⟩,⟨⟨Z883,Z5062,Z7794,Z883⟩,⟨(R u96 Z1606 96),Z5747,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2307,Z6568,Z2307,Z2307⟩,⟨Z3103,Z7240,Z3103,Z3103⟩⟩,⟨⟨(R u85 Z1124 85),Z5236,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1846,Z5860,Z1846,Z1846⟩,⟨(R u112 Z2430 112),Z6899,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7437,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3454,Z7461,(R u65 Z69 65)⟩,⟨(R u85 Z1188 85),Z5265,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1900,Z6034,Z1900,Z1900⟩,⟨(R u112 Z2478 112),Z6940,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u68 Z380 68),Z4096,Z7579,(R u68 Z380 68)⟩,⟨Z1355,Z5453,Z1355,Z1355⟩,⟨(R u48 Z2047 48),Z6220,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7069,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4773,Z7715,(R (R Z669 u69 69) u73 73)⟩,⟨(R u85 Z1503 85),Z5652,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R Z2214 u11 11),Z6419,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2995,Z7155,Z2995,Z2995⟩⟩,⟨⟨(R u3 Z944 3),Z5118,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1655 96),Z5792,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2336,Z6604,Z2336,Z2336⟩,⟨Z3154,Z7264,Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3615,Z7485,(R u68 (R Z188 u67 67) 68)⟩,⟨(R u96 Z1235 96),Z5304,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u54 Z1943 54),Z6088,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2550 113),Z6964,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4344,Z7597,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1390,Z5504,Z1390,Z1390⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6314,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2839 u115 115),Z7088,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z718,Z4875,Z7742,Z718⟩,⟨(R u32 Z1535 32),Z5702,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2235 75),Z6494,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3035,Z7195,Z3035,Z3035⟩⟩,⟨⟨(R u68 Z1021 68),Z5148,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1751,Z5813,Z1751,Z1751⟩,⟨(R u48 Z2359 48),Z6646,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3207,Z7289,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z289,Z3762,Z7514,Z289⟩,⟨Z1284,Z5374,Z1284,Z1284⟩,⟨Z1990,Z6138,Z1990,Z1990⟩,⟨Z2668,Z6994,Z2668,Z2668⟩⟩,⟨⟨(R u75 Z548 75),Z4520,Z7617,(R u75 Z548 75)⟩,⟨(R u32 Z1418 32),Z5561,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2145,Z6346,Z2145,Z2145⟩,⟨(R u113 Z2927 113),Z7118,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z767 75),Z4969,Z7772,(R u75 Z767 75)⟩,⟨(R u32 Z1578 32),Z5731,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),Z6534,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3078,Z7216,Z3078,Z3078⟩⟩,⟨⟨(R u85 Z1083 85),Z5192,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1812 u115 115),Z5836,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2402 48),Z6710,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3255,Z7413,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z3877,Z7539,(R u3 Z317 3)⟩,⟨Z1335,Z5404,Z1335,Z1335⟩,⟨Z2019,Z6182,Z2019,Z2019⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7021,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z618,Z4704,Z7696,Z618⟩,⟨(R u96 Z1457 96),Z5617,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2177,Z6392,Z2177,Z2177⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7136,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5066,Z7799,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1629 32),Z5758,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2311,Z6572,Z2311,Z2311⟩,⟨Z3109,Z7245,Z3109,Z3109⟩⟩,⟨⟨Z1133,Z5242,Z1133,Z1133⟩,⟨Z1852,Z5865,Z1852,Z1852⟩,⟨(R u112 Z2434 112),Z6906,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3333,Z7442,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3465,Z7466,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1192,Z5274,Z1192,Z1192⟩,⟨(R Z1922 u69 69),Z6046,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u112 Z2482 112),Z6949,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u68 Z391 68),Z4164,Z7584,(R u68 Z391 68)⟩,⟨Z1359,Z5476,Z1359,Z1359⟩,⟨(R u112 Z2061 112),Z6228,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2816,Z7074,Z2816,Z2816⟩⟩,⟨⟨Z677,Z4781,Z7720,Z677⟩,⟨(R u85 Z1510 85),Z5669,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2223,Z6426,Z2223,Z2223⟩,⟨Z2999,Z7160,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5127,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5798,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2340,Z6614,Z2340,Z2340⟩,⟨Z3158,Z7269,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3619,Z7490,(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1242 96),Z5308,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1957,Z6102,Z1957,Z1957⟩,⟨(R u113 Z2557 113),Z6969,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z499,Z4428,Z7602,Z499⟩,⟨Z1397,Z5508,Z1397,Z1397⟩,⟨Z2115,Z6319,Z2115,Z2115⟩,⟨(R u54 Z2844 54),Z7093,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z723,Z4904,Z7747,Z723⟩,⟨(R u96 Z1549 96),Z5706,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),Z6501,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3046 u115 115),Z7200,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u68 Z1025 68),Z5164,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1759,Z5823,Z1759,Z1759⟩,⟨(R u48 Z2364 48),Z6660,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3222,Z7398,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z293,Z3830,Z7524,Z293⟩,⟨(R (R Z1304 u73 73) u81 81),Z5381,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2002,Z6144,Z2002,Z2002⟩,⟨Z2672,Z7002,Z2672,Z2672⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4604,Z7628,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5572,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2159,Z6360,Z2159,Z2159⟩,⟨(R u113 Z2934 113),Z7122,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5047,Z7776,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5739,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2286 112),Z6541,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3087,Z7220,Z3087,Z3087⟩⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5217,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1818,Z5851,Z1818,Z1818⟩,⟨(R u48 Z2406 48),Z6888,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3261,Z7417,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z346,Z3881,Z7544,Z346⟩,⟨Z1339,Z5409,Z1339,Z1339⟩,⟨Z2023,Z6193,Z2023,Z2023⟩,⟨(R u54 Z2750 54),Z7040,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z634,Z4720,Z7701,Z634⟩,⟨Z1473,Z5624,Z1473,Z1473⟩,⟨Z2183,Z6406,Z2183,Z2183⟩,⟨Z2982,Z7141,Z2982,Z2982⟩⟩,⟨⟨Z924,Z5070,Z7806,Z924⟩,⟨(R u96 Z1643 96),Z5765,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2315,Z6576,Z2315,Z2315⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7249,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1167,Z5247,Z1167,Z1167⟩,⟨(R u68 Z1859 68),Z5869,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u48 Z2457 48),Z6910,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,Z7447,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3433,Z7453,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u85 Z1175 85),Z5258,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1871,Z5895,Z1871,Z1871⟩,⟨(R u48 Z2471 48),Z6932,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3886,Z7550,(R (R Z352 u67 67) u69 69)⟩,⟨Z1347,Z5416,Z1347,Z1347⟩,⟨Z2028,Z6199,Z2028,Z2028⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7046,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z647,Z4757,Z7706,Z647⟩,⟨Z1485,Z5640,Z1485,Z1485⟩,⟨Z2188,Z6412,Z2188,Z2188⟩,⟨Z2987,Z7146,Z2987,Z2987⟩⟩,⟨⟨(R Z930 u81 81),Z5092,Z7816,(R Z930 u81 81)⟩,⟨(R u96 Z1648 96),Z5777,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2329,Z6590,Z2329,Z2329⟩,⟨Z3141,Z7256,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3536,Z7472,(R u68 Z181 68)⟩,⟨(R u32 Z1209 32),Z5289,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1931,Z6062,Z1931,Z1931⟩,⟨(R u113 Z2507 113),Z6955,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z471,Z4224,Z7589,Z471⟩,⟨Z1373,Z5490,Z1373,Z1373⟩,⟨(R u112 Z2071 112),Z6297,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2827,Z7080,Z2827,Z2827⟩⟩,⟨⟨Z697,Z4850,Z7734,Z697⟩,⟨(R u32 Z1521 32),Z5692,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2228 75),Z6440,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7172,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z1002,Z5141,Z1002,Z1002⟩,⟨Z1723,Z5805,Z1723,Z1723⟩,⟨Z2345,Z6626,Z2345,Z2345⟩,⟨(R u54 Z3175 54),Z7277,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨Z267,Z3708,Z7495,Z267⟩,⟨Z1254,Z5359,Z1254,Z1254⟩,⟨(R Z1974 u118 118),Z6126,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2646,Z6985,Z2646,Z2646⟩⟩,⟨⟨(R Z506 u73 73),Z4456,Z7608,(R Z506 u73 73)⟩,⟨(R u75 Z1402 75),Z5540,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R Z2135 u73 73),Z6328,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2885,Z7099,Z2885,Z2885⟩⟩,⟨⟨(R Z747 u11 11),Z4926,Z7757,(R Z747 u11 11)⟩,⟨(R u96 Z1560 96),Z5720,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),Z6508,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3052,Z7206,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z1031 68),Z5180,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1765,Z5828,Z1765,Z1765⟩,⟨(R u112 Z2385 112),Z6692,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3229,Z7404,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3860,Z7530,(R Z298 u69 69)⟩,⟨Z1312,Z5391,Z1312,Z1312⟩,⟨Z2010,Z6162,Z2010,Z2010⟩,⟨(R Z2677 u115 115),Z7008,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4656,Z7688,(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1444 96),Z5582,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2167,Z6373,Z2167,Z2167⟩,⟨Z2946,Z7128,Z2946,Z2946⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5059,Z7785,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5744,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2303,Z6560,Z2303,Z2303⟩,⟨Z3098,Z7226,Z3098,Z3098⟩⟩,⟨⟨(R u54 Z1113 54),Z5231,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1843 u4 4),Z5856,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2411 48),Z6894,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7434,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3439,Z7458,(R u65 Z66 65)⟩,⟨(R u85 Z1185 85),Z5262,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5942,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2475 112),Z6937,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z377,Z4060,Z7562,Z377⟩,⟨Z1352,Z5436,Z1352,Z1352⟩,⟨(R u48 Z2035 48),Z6208,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2797,Z7051,Z2797,Z2797⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4767,Z7711,(R (R Z665 u69 69) u73 73)⟩,⟨(R u85 Z1500 85),Z5648,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2201,Z6416,Z2201,Z2201⟩,⟨Z2991,Z7151,Z2991,Z2991⟩⟩,⟨⟨(R Z934 u81 81),Z5104,Z7822,(R Z934 u81 81)⟩,⟨(R u96 Z1652 96),Z5786,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2333,Z6598,Z2333,Z2333⟩,⟨Z3150,Z7261,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3589,Z7477,(R u68 Z185 68)⟩,⟨(R u32 Z1221 32),Z5294,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨(R u113 Z2516 113),Z6961,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4288,Z7594,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R Z1385 u11 11),Z5500,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨(R Z2835 u115 115),Z7085,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z714,Z4871,Z7739,Z714⟩,⟨(R u32 Z1532 32),Z5699,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2232,Z6444,Z2232,Z2232⟩,⟨Z3028,Z7192,Z3028,Z3028⟩⟩,⟨⟨Z1017,Z5145,Z1017,Z1017⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5810,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2350 48),Z6640,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3191,Z7282,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z284,Z3759,Z7500,Z284⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5368,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1980,Z6134,Z1980,Z1980⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6991,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R Z510 u73 73),Z4492,Z7614,(R Z510 u73 73)⟩,⟨(R u75 Z1406 75),Z5557,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2141,Z6340,Z2141,Z2141⟩,⟨(R Z2892 u118 118),Z7104,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 Z762 75),Z4933,Z7768,(R u75 Z762 75)⟩,⟨(R u32 Z1575 32),Z5726,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),Z6528,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3066,Z7211,Z3066,Z3066⟩⟩,⟨⟨(R u85 Z1070 85),Z5186,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u3 Z1783 3),Z5832,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2389 112),Z6702,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3236,Z7409,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z308,Z3864,Z7536,Z308⟩,⟨Z1321,Z5396,Z1321,Z1321⟩,⟨Z2016,Z6174,Z2016,Z2016⟩,⟨(R u113 Z2719 113),Z7013,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4676,Z7693,(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1451 96),Z5586,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2171,Z6380,Z2171,Z2171⟩,⟨Z2965,Z7133,Z2965,Z2965⟩⟩,⟨⟨Z894,Z5063,Z7795,Z894⟩,⟨(R u96 Z1607 96),Z5748,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2308,Z6569,Z2308,Z2308⟩,⟨Z3104,Z7241,Z3104,Z3104⟩⟩,⟨⟨(R u85 Z1126 85),Z5238,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1847,Z5861,Z1847,Z1847⟩,⟨(R u112 Z2431 112),Z6900,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7438,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3455,Z7462,(R u65 Z70 65)⟩,⟨(R u85 Z1189 85),Z5266,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1918,Z6036,Z1918,Z1918⟩,⟨(R u112 Z2479 112),Z6944,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u68 Z385 68),Z4104,Z7580,(R u68 Z385 68)⟩,⟨Z1356,Z5455,Z1356,Z1356⟩,⟨(R u48 Z2048 48),Z6221,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7071,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4776,Z7716,(R (R Z670 u69 69) u73 73)⟩,⟨(R u85 Z1506 85),Z5658,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2217,Z6420,Z2217,Z2217⟩,⟨Z2996,Z7156,Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5119,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1656 96),Z5794,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2337,Z6605,Z2337,Z2337⟩,⟨Z3155,Z7265,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3616,Z7486,(R u68 (R Z189 u67 67) 68)⟩,⟨(R u96 Z1236 96),Z5305,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1951,Z6092,Z1951,Z1951⟩,⟨(R u113 Z2551 113),Z6965,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z496,Z4352,Z7598,Z496⟩,⟨(R u75 Z1394 75),Z5505,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6316,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2840,Z7089,Z2840,Z2840⟩⟩,⟨⟨Z719,Z4882,Z7744,Z719⟩,⟨(R u96 Z1546 96),Z5703,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2236,Z6496,Z2236,Z2236⟩,⟨Z3037,Z7196,Z3037,Z3037⟩⟩,⟨⟨Z1022,Z5152,Z1022,Z1022⟩,⟨Z1754,Z5814,Z1754,Z1754⟩,⟨(R u48 Z2360 48),Z6648,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3208 u118 118),Z7290,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z290,Z3763,Z7515,Z290⟩,⟨Z1293,Z5376,Z1293,Z1293⟩,⟨Z1991,Z6139,Z1991,Z1991⟩,⟨Z2669,Z6997,Z2669,Z2669⟩⟩,⟨⟨(R u75 Z557 75),Z4536,Z7619,(R u75 Z557 75)⟩,⟨(R u32 Z1419 32),Z5562,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2146,Z6348,Z2146,Z2146⟩,⟨(R u113 Z2928 113),Z7119,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u75 Z768 75),Z4992,Z7773,(R u75 Z768 75)⟩,⟨(R u32 Z1579 32),Z5733,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),Z6535,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3080,Z7217,Z3080,Z3080⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5197,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5847,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),Z6712,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3258,Z7414,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3878,Z7540,(R u3 Z318 3)⟩,⟨Z1336,Z5405,Z1336,Z1336⟩,⟨Z2020,Z6184,Z2020,Z2020⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7025,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z621,Z4708,Z7697,Z621⟩,⟨(R u96 Z1458 96),Z5618,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2179,Z6396,Z2179,Z2179⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7137,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z920,Z5067,Z7800,Z920⟩,⟨(R u32 Z1631 32),Z5759,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2312,Z6573,Z2312,Z2312⟩,⟨Z3115,Z7246,Z3115,Z3115⟩⟩,⟨⟨Z1138,Z5243,Z1138,Z1138⟩,⟨(R u68 Z1853 68),Z5866,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2435 112),Z6907,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3335,Z7444,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3467,Z7467,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1193,Z5280,Z1193,Z1193⟩,⟨(R Z1923 u69 69),Z6048,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u112 Z2483 112),Z6950,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u68 Z392 68),Z4172,Z7585,(R u68 Z392 68)⟩,⟨Z1360,Z5478,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z6230,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2817,Z7075,Z2817,Z2817⟩⟩,⟨⟨Z678,Z4782,Z7721,Z678⟩,⟨Z1511,Z5679,Z1511,Z1511⟩,⟨(R u75 Z2224 75),Z6428,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3005,Z7167,Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5133,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5799,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2341,Z6616,Z2341,Z2341⟩,⟨(R u54 Z3163 54),Z7270,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩⟩,⟨⟨⟨Z247,Z3620,Z7491,Z247⟩,⟨(R u96 Z1244 96),Z5310,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1959,Z6110,Z1959,Z1959⟩,⟨(R u113 Z2558 113),Z6970,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z500,Z4432,Z7603,Z500⟩,⟨(R u75 Z1398 75),Z5526,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2121,Z6320,Z2121,Z2121⟩,⟨(R u54 Z2852 54),Z7094,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z724,Z4910,Z7750,Z724⟩,⟨(R u96 Z1556 96),Z5707,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),Z6502,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3047 u115 115),Z7201,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u68 Z1027 68),Z5167,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1760,Z5824,Z1760,Z1760⟩,⟨(R u112 Z2375 112),Z6664,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3223,Z7400,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3831,Z7525,(R Z294 u69 69)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5386,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2004,Z6148,Z2004,Z2004⟩,⟨Z2673,Z7003,Z2673,Z2673⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4620,Z7629,(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1430 32),Z5574,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,Z6362,Z2162,Z2162⟩,⟨(R u113 Z2936 113),Z7124,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5052,Z7778,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5740,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2287 112),Z6544,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3088,Z7221,Z3088,Z3088⟩⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5222,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1821,Z5852,Z1821,Z1821⟩,⟨(R u48 Z2407 48),Z6890,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3262,Z7419,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3882,Z7545,(R (R Z347 u67 67) u69 69)⟩,⟨Z1340,Z5412,Z1340,Z1340⟩,⟨Z2024,Z6194,Z2024,Z2024⟩,⟨(R u54 Z2754 54),Z7042,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4724,Z7702,(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1476,Z5628,Z1476,Z1476⟩,⟨Z2184,Z6408,Z2184,Z2184⟩,⟨Z2983,Z7142,Z2983,Z2983⟩⟩,⟨⟨Z925,Z5071,Z7807,Z925⟩,⟨(R u96 Z1644 96),Z5767,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2319,Z6578,Z2319,Z2319⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7250,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1169 u21 21),Z5253,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u68 Z1860 68),Z5871,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2458 48),Z6911,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3395,Z7449,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3434,Z7454,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u85 Z1177 85),Z5259,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1873,Z5914,Z1873,Z1873⟩,⟨(R u112 Z2472 112),Z6933,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z353,Z3984,Z7551,Z353⟩,⟨Z1348,Z5417,Z1348,Z1348⟩,⟨Z2029,Z6200,Z2029,Z2029⟩,⟨Z2787,Z7047,Z2787,Z2787⟩⟩,⟨⟨Z648,Z4758,Z7708,Z648⟩,⟨(R Z1488 u21 21),Z5643,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2189,Z6413,Z2189,Z2189⟩,⟨Z2988,Z7148,Z2988,Z2988⟩⟩,⟨⟨(R Z931 u81 81),Z5093,Z7817,(R Z931 u81 81)⟩,⟨(R u96 Z1649 96),Z5779,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2330,Z6592,Z2330,Z2330⟩,⟨Z3145,Z7257,Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3542,Z7473,(R u68 Z182 68)⟩,⟨(R u32 Z1212 32),Z5290,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u54 Z1932 54),Z6064,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2508 113),Z6956,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z472,Z4236,Z7590,Z472⟩,⟨Z1375,Z5492,Z1375,Z1375⟩,⟨(R u112 Z2073 112),Z6298,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2828,Z7081,Z2828,Z2828⟩⟩,⟨⟨Z702,Z4854,Z7735,Z702⟩,⟨(R u32 Z1522 32),Z5694,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2229,Z6441,Z2229,Z2229⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7188,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z1014 u4 4),Z5142,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5807,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2346,Z6628,Z2346,Z2346⟩,⟨(R u54 Z3176 54),Z7279,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3716,Z7497,(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1255,Z5360,Z1255,Z1255⟩,⟨(R Z1975 u118 118),Z6128,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2647,Z6986,Z2647,Z2647⟩⟩,⟨⟨(R Z507 u73 73),Z4460,Z7609,(R Z507 u73 73)⟩,⟨(R u75 Z1403 75),Z5541,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2136,Z6334,Z2136,Z2136⟩,⟨(R Z2887 u118 118),Z7100,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z748,Z4927,Z7758,Z748⟩,⟨(R u96 Z1561 96),Z5722,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),Z6512,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3054,Z7207,Z3054,Z3054⟩⟩,⟨⟨(R u68 Z1034 68),Z5183,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1770,Z5829,Z1770,Z1770⟩,⟨(R u112 Z2386 112),Z6696,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3233,Z7405,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z300,Z3861,Z7531,Z300⟩,⟨Z1315,Z5392,Z1315,Z1315⟩,⟨Z2013,Z6164,Z2013,Z2013⟩,⟨(R Z2678 u115 115),Z7009,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R Z591 u4 4),Z4660,Z7689,(R Z591 u4 4)⟩,⟨(R u96 Z1445 96),Z5583,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2168,Z6374,Z2168,Z2168⟩,⟨Z2958,Z7129,Z2958,Z2958⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5060,Z7791,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5745,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2305,Z6564,Z2305,Z2305⟩,⟨Z3099,Z7238,Z3099,Z3099⟩⟩,⟨⟨(R u54 Z1114 54),Z5232,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1844 u4 4),Z5857,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2428 112),Z6895,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7435,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3451,Z7459,(R u65 Z67 65)⟩,⟨(R u85 Z1186 85),Z5263,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5951,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2476 112),Z6938,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z378 u4 4),Z4064,Z7563,(R Z378 u4 4)⟩,⟨Z1353,Z5440,Z1353,Z1353⟩,⟨(R u48 Z2039 48),Z6212,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2807,Z7052,Z2807,Z2807⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4770,Z7712,(R (R Z666 u69 69) u73 73)⟩,⟨(R u85 Z1501 85),Z5650,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2203,Z6417,Z2203,Z2203⟩,⟨Z2993,Z7152,Z2993,Z2993⟩⟩,⟨⟨Z936,Z5110,Z7828,Z936⟩,⟨(R u96 Z1653 96),Z5787,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2334,Z6600,Z2334,Z2334⟩,⟨Z3152,Z7262,Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3595,Z7478,(R u68 Z186 68)⟩,⟨(R u96 Z1229 96),Z5298,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u54 Z1941 54),Z6076,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2518 113),Z6962,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4296,Z7595,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1388,Z5501,Z1388,Z1388⟩,⟨Z2084,Z6310,Z2084,Z2084⟩,⟨(R Z2836 u115 115),Z7086,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z715,Z4873,Z7740,Z715⟩,⟨(R u32 Z1533 32),Z5700,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2233 75),Z6446,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3031,Z7193,Z3031,Z3031⟩⟩,⟨⟨(R u68 Z1018 68),Z5146,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1749,Z5811,Z1749,Z1749⟩,⟨(R u48 Z2351 48),Z6641,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3194,Z7287,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z285,Z3760,Z7512,Z285⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5369,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1988,Z6136,Z1988,Z1988⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6992,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u75 Z544 75),Z4496,Z7615,(R u75 Z544 75)⟩,⟨Z1408,Z5558,Z1408,Z1408⟩,⟨Z2142,Z6342,Z2142,Z2142⟩,⟨(R u113 Z2921 113),Z7105,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z763 75),Z4934,Z7769,(R u75 Z763 75)⟩,⟨(R u32 Z1576 32),Z5727,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),Z6532,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3075,Z7212,Z3075,Z3075⟩⟩,⟨⟨(R u85 Z1072 85),Z5188,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5833,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2390 112),Z6704,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3248,Z7410,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z309,Z3874,Z7537,Z309⟩,⟨Z1327,Z5399,Z1327,Z1327⟩,⟨Z2017,Z6178,Z2017,Z2017⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7014,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4696,Z7694,(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1452 96),Z5597,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2172,Z6388,Z2172,Z2172⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7134,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5064,Z7796,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1608 96),Z5752,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2309,Z6570,Z2309,Z2309⟩,⟨Z3105,Z7242,Z3105,Z3105⟩⟩,⟨⟨(R u85 Z1127 85),Z5239,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u68 Z1848 68),Z5863,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2432 112),Z6903,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7440,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3456,Z7464,(R u65 Z71 65)⟩,⟨(R u85 Z1190 85),Z5267,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z1919 u69 69),Z6042,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u112 Z2480 112),Z6946,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u68 Z386 68),Z4124,Z7581,(R u68 Z386 68)⟩,⟨Z1357,Z5459,Z1357,Z1357⟩,⟨(R u48 Z2050 48),Z6222,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7072,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z671,Z4779,Z7717,Z671⟩,⟨(R u85 Z1507 85),Z5661,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2218,Z6422,Z2218,Z2218⟩,⟨Z2997,Z7157,Z2997,Z2997⟩⟩,⟨⟨Z967,Z5120,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5795,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2338,Z6607,Z2338,Z2338⟩,⟨Z3156,Z7266,Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3617,Z7487,(R u68 (R Z190 u67 67) 68)⟩,⟨(R u96 Z1238 96),Z5306,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1954,Z6096,Z1954,Z1954⟩,⟨(R u113 Z2552 113),Z6967,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z497,Z4360,Z7599,Z497⟩,⟨Z1395,Z5506,Z1395,Z1395⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6317,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z2841 54),Z7091,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z720,Z4899,Z7745,Z720⟩,⟨(R u96 Z1547 96),Z5704,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),Z6498,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3041,Z7198,Z3041,Z3041⟩⟩,⟨⟨(R u68 Z1023 68),Z5160,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1756,Z5815,Z1756,Z1756⟩,⟨(R u48 Z2361 48),Z6650,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3210 u118 118),Z7291,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z291,Z3764,Z7522,Z291⟩,⟨(R (R Z1301 u73 73) u81 81),Z5377,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1993,Z6140,Z1993,Z1993⟩,⟨Z2670,Z7000,Z2670,Z2670⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4572,Z7622,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1420 32),Z5563,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2150,Z6352,Z2150,Z2150⟩,⟨(R u113 Z2930 113),Z7120,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z774,Z5007,Z7774,Z774⟩,⟨(R u32 Z1580 32),Z5734,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2281 112),Z6536,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3081,Z7218,Z3081,Z3081⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5203,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5848,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),Z6884,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3259,Z7415,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z334,Z3879,Z7542,Z334⟩,⟨Z1337,Z5407,Z1337,Z1337⟩,⟨Z2021,Z6190,Z2021,Z2021⟩,⟨(R u54 Z2748 54),Z7038,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z622,Z4712,Z7698,Z622⟩,⟨Z1463,Z5621,Z1463,Z1463⟩,⟨Z2180,Z6398,Z2180,Z2180⟩,⟨Z2978,Z7138,Z2978,Z2978⟩⟩,⟨⟨Z921,Z5068,Z7801,Z921⟩,⟨(R u32 Z1636 32),Z5760,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2313,Z6574,Z2313,Z2313⟩,⟨Z3121,Z7247,Z3121,Z3121⟩⟩,⟨⟨(R Z1147 u118 118),Z5244,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u68 Z1854 68),Z5867,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2436 112),Z6908,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3337,Z7445,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z3510,Z7468,(R u68 Z178 68)⟩,⟨Z1194,Z5283,Z1194,Z1194⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨(R u112 Z2484 112),Z6951,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u68 Z398 68),Z4176,Z7586,(R u68 Z398 68)⟩,⟨Z1362,Z5480,Z1362,Z1362⟩,⟨(R u112 Z2065 112),Z6232,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2821,Z7076,Z2821,Z2821⟩⟩,⟨⟨Z679,Z4803,Z7728,Z679⟩,⟨(R u85 Z1512 85),Z5681,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u75 Z2225 75),Z6434,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3006,Z7169,Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5135,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5800,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2342,Z6620,Z2342,Z2342⟩,⟨Z3165,Z7271,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z261,Z3654,Z7492,Z261⟩,⟨(R u96 Z1245 96),Z5312,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z1971 u118 118),Z6114,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2574 u118 118),Z6982,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z502,Z4440,Z7604,Z502⟩,⟨Z1399,Z5529,Z1399,Z1399⟩,⟨(R Z2131 u73 73),Z6322,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u54 Z2853 54),Z7096,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z738,Z4911,Z7751,Z738⟩,⟨(R u96 Z1557 96),Z5712,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2253 48),Z6503,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3049 u115 115),Z7202,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z1028,Z5173,Z1028,Z1028⟩,⟨Z1761,Z5825,Z1761,Z1761⟩,⟨(R u112 Z2376 112),Z6668,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3224,Z7401,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3832,Z7527,(R Z295 u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5387,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2006,Z6156,Z2006,Z2006⟩,⟨Z2674,Z7005,Z2674,Z2674⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4632,Z7630,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5576,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,Z6364,Z2164,Z2164⟩,⟨(R u113 Z2937 113),Z7125,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5056,Z7779,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5741,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2292,Z6548,Z2292,Z2292⟩,⟨Z3092,Z7223,Z3092,Z3092⟩⟩,⟨⟨Z1095,Z5224,Z1095,Z1095⟩,⟨Z1830,Z5853,Z1830,Z1830⟩,⟨(R u48 Z2408 48),Z6891,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3264,Z7420,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3883,Z7546,(R (R Z348 u67 67) u69 69)⟩,⟨Z1341,Z5413,Z1341,Z1341⟩,⟨Z2025,Z6196,Z2025,Z2025⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7043,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4732,Z7703,(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1478,Z5630,Z1478,Z1478⟩,⟨Z2185,Z6409,Z2185,Z2185⟩,⟨Z2984,Z7143,Z2984,Z2984⟩⟩,⟨⟨Z926,Z5072,Z7812,Z926⟩,⟨(R u96 Z1645 96),Z5771,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2326,Z6580,Z2326,Z2326⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7251,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1170 u21 21),Z5254,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u68 Z1863 68),Z5872,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u48 Z2461 48),Z6913,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3397,Z7450,Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42083 ok42083)
