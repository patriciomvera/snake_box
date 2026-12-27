import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s24889 : Store4 := (node (node (node (node (node (node (lf 1220745) (lf 9298122875837170237480) (lf 1220745) (lf 1220745)) (node (lf 6936804533563976614036) (lf 1157554860700041298) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384979) (lf 1098959682469265428) (lf 14564384979) (lf 14564384979)) (node (lf 3473689) (lf 9002956957358282653738) (lf 3473689) (lf 3473689))) (node (node (lf 14362591384) (lf 9371927876426256826426) (lf 14362591384) (lf 14362591384)) (node (lf 138001260044443) (lf 81372988162068) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353243) (lf 129751902437484) (lf 16980353243) (lf 16980353243)) (node (lf 3391869) (lf 1062957272118689860) (lf 3391869) (lf 3391869))) (node (node (lf 1319065) (lf 129749620105228) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 1098993766927073362) (lf 2105529) (lf 2105529)) (node (lf 139104396091565) (lf 7231862351899992031258) (lf 139104396091565) (lf 139104396091565)) (lf 8855139800492854706200)) (node (node (lf 61026184060971) (lf 1062939679260966945) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858300559) (lf 1125990074983677964) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827377979483) (lf 801730900605157412) (lf 69827377979483) (lf 69827377979483)) (lf 8855220867485170778140))) (node (node (node (lf 110512261243017) (lf 9372080991117006307372) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564855) (lf 1126029660020228204) (lf 1564855) (lf 1564855)) (node (lf 16711885013) (lf 882795696448110628) (lf 16711885013) (lf 16711885013)) (node (lf 3359023) (lf 9224471008630530801706) (lf 3359023) (lf 3359023))) (node (node (lf 50029859676187) (lf 9298086866831360507980) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 765702105733611556) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 6567779561946705330196) (lf 14967070927) (lf 14967070927)) (node (lf 7526956208386795044880) (lf 9224434997425697816650) (lf 7526956208386795044880) (lf 7526956208386795044880))) (node (node (lf 1499311) (lf 141301338194002) (lf 1499311) (lf 1499311)) (node (lf 712777) (lf 137448081277046) (lf 712777) (lf 712777)) (node (lf 1974385) (lf 801725403047018522) (lf 1974385) (lf 1974385)) (lf 9297870665461944008728)) (node (node (lf 7583703087) (lf 93465468026913) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 97863917256716) (lf 14027432081) (lf 14027432081)) (node (lf 68727732084845) (lf 9002920925262728740900) (lf 68727732084845) (lf 68727732084845)) (lf 8043699236229295472668))) (node (node (node (lf 1187857) (lf 9371765743541136310324) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 107761266884620) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439179) (lf 1125993374861443114) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375433) (lf 9224281861844227407922) (lf 3375433) (lf 3375433))) (node (node (lf 15944730714125) (lf 9372026971011221946454) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228243487) (lf 1062942979675488298) (lf 4228243487) (lf 4228243487)) (node (lf 106390194915959185433296928) (lf 765693307895758868) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 6641539514444890226704) (lf 134148338385000) (lf 6641539514444890226704) (lf 6641539514444890226704))) (node (node (lf 3087368235) (lf 141297177133076) (lf 3087368235) (lf 3087368235)) (node (lf 50033081294923) (lf 738671705165299724) (lf 50033081294923) (lf 50033081294923)) (node (lf 68177774944340) (lf 8707773014585280905242) (lf 68177774944340) (lf 68177774944340)) (lf 8043618169236979400728)) (node (node (lf 1466419) (lf 97867340251186) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 111058593857548) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445872513899808129212) (lf 1098968476817408036) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 6862963501421172195358))) (node (node (node (lf 46182978256917) (lf 9372026953419035902006) (lf 46182978256917) (lf 46182978256917)) (node (lf 94905178124558541550600218) (lf 115458251489362) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 107761669947460) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3514795) (lf 97864454619186) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613844549658) (lf 97867340513330) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 499745) (lf 107761267179588) (lf 499745) (lf 499745)) (node (lf 66528037642313) (lf 7748542319452104507412) (lf 66528037642313) (lf 66528037642313)) (lf 8043699229632225706000)) (node (node (lf 90673421238059478307651620) (lf 1062938033081122842) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458639373) (lf 909811792090447884) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826975031351) (lf 1125984577426145306) (lf 69826975031351) (lf 69826975031351)) (lf 9297870667660967264284)) (node (node (lf 64324987297813) (lf 1098986069003108385) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 1126029657402867724) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105597) (lf 882798992432857130) (lf 2105597) (lf 2105597)) (lf 9150566932148176764958)))) (node (node (node (node (lf 1613973) (lf 7822230229749414133804) (lf 1613973) (lf 1613973)) (node (lf 9002857884217955877012) (lf 141301337997394) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 765696608578125850) (lf 5973401685) (lf 5973401685)) (node (lf 3473693) (lf 93465871188010) (lf 3473693) (lf 3473693))) (node (node (lf 1253401) (lf 9372062984415078187066) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 738675010411200538) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 137448483930230) (lf 14832803997) (lf 14832803997)) (node (lf 3506557) (lf 1098986069137719364) (lf 3506557) (lf 3506557))) (node (node (lf 28590255439909) (lf 137449758998540) (lf 28590255439909) (lf 28590255439909)) (node (lf 9445588753034933305504) (lf 134149546344552) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138554573168812) (lf 738675008666370074) (lf 138554573168812) (lf 138554573168812)) (lf 6346391613663047041048)) (node (node (lf 11879702699) (lf 1157559255659610148) (lf 11879702699) (lf 11879702699)) (node (lf 122059751022734) (lf 945849385739436044) (lf 122059751022734) (lf 122059751022734)) (node (lf 69277555056730) (lf 7453367401470543560740) (lf 69277555056730) (lf 69277555056730)) (lf 9150395794262824747036))) (node (node (node (lf 42334217707533) (lf 8043618181331607306286) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 137449758998638) (lf 3825639465) (lf 3825639465)) (node (lf 16711884953) (lf 1062939681543258148) (lf 16711884953) (lf 16711884953)) (node (lf 3424565) (lf 882803390479368242) (lf 3424565) (lf 3424565))) (node (node (lf 49481915793435) (lf 9372062994310682837068) (lf 49481915793435) (lf 49481915793435)) (node (lf 12685058221) (lf 945846090828759076) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 738671709728833556) (lf 17114587351) (lf 17114587351)) (node (lf 8855121781696298680336) (lf 1126015363751673938) (lf 8855121781696298680336) (lf 8855121781696298680336))) (node (node (lf 57728185999397) (lf 141303619895412) (lf 57728185999397) (lf 57728185999397)) (node (lf 5973286981) (lf 93468018163724) (lf 5973286981) (lf 5973286981)) (node (lf 111225898279995991730552880) (lf 801725403986542618) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 7600833261072361553944)) (node (node (lf 7583703081) (lf 1157559256062263338) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 909834881834975244) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658419804) (lf 8707809048879858073636) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 7896161312436369653788))) (node (node (node (lf 97316511015049) (lf 9372026952319524274228) (lf 97316511015049) (lf 97316511015049)) (node (lf 1531963) (lf 129751499767820) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 97866065182770) (lf 121510733373595) (lf 121510733373595)) (node (lf 3539273) (lf 9002956961756329164850) (lf 3539273) (lf 3539273))) (node (node (lf 85837127663781805736230924) (lf 9372081028500401651824) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 1125993374458789930) (lf 12819325103) (lf 12819325103)) (node (lf 2105567) (lf 7231925398996240449556) (lf 2105567) (lf 2105567)) (node (lf 7822131135164449013776) (lf 134148338385006) (lf 7822131135164449013776) (lf 7822131135164449013776))) (node (node (lf 102266259734699) (lf 738678859909857306) (lf 102266259734699) (lf 102266259734699)) (node (lf 120410416455883) (lf 909808493555515404) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104933028053) (lf 945840591525789722) (lf 139104933028053) (lf 139104933028053)) (lf 9298122867041077215256)) (node (node (lf 3892756531) (lf 141299190448178) (lf 3892756531) (lf 3892756531)) (node (lf 64327672045637) (lf 115456103563276) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827243728959) (lf 1125990074984349732) (lf 69827243728959) (lf 69827243728959)) (lf 7379535385880762466334))) (node (node (node (lf 12147957909) (lf 9150485882748046737466) (lf 12147957909) (lf 12147957909)) (node (lf 103916399583387) (lf 134149949161588) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 1062960572264185930) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3441009) (lf 909834883848290372) (lf 3441009) (lf 3441009))) (node (node (lf 105014032031887) (lf 141303619846260) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788214909369626001440) (lf 107761267294276) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 65978214719560) (lf 8707809040083765051412) (lf 65978214719560) (lf 65978214719560)) (lf 9372026932528314974224)) (node (node (lf 103915460059301) (lf 1125988427864424474) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114897932) (lf 84669777526796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69277219209270) (lf 6567806592340562624548) (lf 69277219209270) (lf 69277219209270)) (lf 6641602571436743295004)) (node (node (lf 101716973740181) (lf 1157540566511796298) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206549) (lf 134148338384908) (lf 134705007206549) (lf 134705007206549)) (node (lf 3449251) (lf 882798993372381226) (lf 3449251) (lf 3449251)) (lf 9372080983420424912926)))) (node (node (node (node (lf 11342585993) (lf 9371783753541599313964) (lf 11342585993) (lf 11342585993)) (node (lf 65425170161715) (lf 17247944808) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901717) (lf 84671925649434) (lf 8120901717) (lf 8120901717)) (node (lf 3490079) (lf 1062942977930657834) (lf 3490079) (lf 3490079))) (node (node (lf 10268876937) (lf 8855401035659521736776) (lf 10268876937) (lf 10268876937)) (node (lf 4094124077) (lf 909811796251590682) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 7231817312605183361044) (lf 6376087639) (lf 6376087639)) (node (lf 5756068777307456864272) (lf 945866979804856394) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 99517413531813) (lf 84671925854234) (lf 99517413531813) (lf 99517413531813)) (node (lf 5637734469) (lf 1099008060578234476) (lf 5637734469) (lf 5637734469)) (node (lf 69826572574799) (lf 7748398207562563272730) (lf 69826572574799) (lf 69826572574799)) (lf 7379409281792660979736)) (node (node (lf 11745452175) (lf 801734202965245994) (lf 11745452175) (lf 11745452175)) (node (lf 7583965257) (lf 1098971775351734284) (lf 7583965257) (lf 7583965257)) (node (lf 139105067032763) (lf 882795694300626980) (lf 139105067032763) (lf 139105067032763)) (lf 7600896313666168111132))) (node (node (node (lf 96217938927759) (lf 9371873826633658515502) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 1126034055449444385) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195803) (lf 882798994982993962) (lf 67626341195803) (lf 67626341195803)) (node (lf 3506491) (lf 882803391418892338) (lf 3506491) (lf 3506491))) (node (node (lf 120409073885339) (lf 9371927887421373104206) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091053) (lf 1098968478159634468) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 738671710668357652) (lf 17114587295) (lf 17114587295)) (node (lf 6862891436130552741904) (lf 115456640663634) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 11879653541) (lf 738678859507204116) (lf 11879653541) (lf 11879653541)) (node (lf 57730333745221) (lf 115458251046924) (lf 57730333745221) (lf 57730333745221)) (node (lf 140753663525040) (lf 882790196339834906) (lf 140753663525040) (lf 140753663525040)) (lf 7379481339386699038744)) (node (node (lf 11879702673) (lf 882803388063301665) (lf 11879702673) (lf 11879702673)) (node (lf 6040502355) (lf 1098986069003108364) (lf 6040502355) (lf 6040502355)) (node (lf 139105067245805) (lf 9224317882944665042980) (lf 139105067245805) (lf 139105067245805)) (lf 9371909845535072895004))) (node (node (node (lf 1220629) (lf 9150422830154240180278) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 137448081276940) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003676356811) (lf 97866065297458) (lf 138003676356811) (lf 138003676356811)) (node (lf 3391829) (lf 97863917699122) (lf 3391829) (lf 3391829))) (node (node (lf 846764701413228692) (lf 17247879201) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819292319) (lf 97865662529586) (lf 12819292319) (lf 12819292319)) (node (lf 2105565) (lf 8707664924895688933396) (lf 2105565) (lf 2105565)) (lf 9297870661063897497616)) (node (node (lf 12483674283) (lf 801729254693158938) (lf 12483674283) (lf 12483674283)) (node (lf 14631403723) (lf 81371242594316) (lf 14631403723) (lf 14631403723)) (node (lf 138555110105300) (lf 84669778165786) (lf 138555110105300) (lf 138555110105300)) (lf 6862900449926877265948)) (node (node (lf 12215287987) (lf 1157562555134066738) (lf 12215287987) (lf 12215287987)) (node (lf 119311307530437) (lf 129749620686860) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153061709118423230) (lf 801734199140040746) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 8043618172535514284062))) (node (node (node (lf 117110136348821) (lf 8043708259921224646714) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276699) (lf 738671711876317204) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 115458251227218) (lf 6241869853) (lf 6241869853)) (node (lf 3539313) (lf 909834884787814468) (lf 3539313) (lf 3539313))) (node (node (lf 8191210140627843104910) (lf 88521021014028) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 1062960571861532746) (lf 1564833) (lf 1564833)) (node (lf 68727060930637) (lf 81371780153364) (lf 68727060930637) (lf 68727060930637)) (lf 6346382606463792283672)) (node (node (lf 130304812884133) (lf 801730896981164065) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629963) (lf 882795691481792524) (lf 130306960629963) (lf 130306960629963)) (node (lf 113643749955258445950943320) (lf 765702103586127908) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 7822194192156302082076)) (node (node (lf 134702859460787) (lf 141300801060938) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406036) (lf 765693310043242516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3375377) (lf 8707773023381373927466) (lf 3375377) (lf 3375377)) (lf 9150404808059149271080)))) (node (node (node (node (lf 13490266249) (lf 8855364991469339918380) (lf 13490266249) (lf 13490266249)) (node (lf 1515703) (lf 141303082762348) (lf 1515703) (lf 1515703)) (node (lf 14564384981) (lf 84671925764122) (lf 14564384981) (lf 14564384981)) (node (lf 3522857) (lf 1098971775352291370) (lf 3522857) (lf 3522857))) (node (node (lf 14564139161) (lf 9372026963314640552008) (lf 14564139161) (lf 14564139161)) (node (lf 8389107765) (lf 84671523045402) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 693635713857699860) (lf 6376054815) (lf 6376054815)) (node (lf 6420151563962208682000) (lf 1062960569982451786) (lf 6420151563962208682000) (lf 6420151563962208682000))) (node (node (lf 98967590600869) (lf 93468018163745) (lf 98967590600869) (lf 98967590600869)) (node (lf 14295867589) (lf 9127772270) (lf 14295867589) (lf 14295867589)) (node (lf 69276749652046) (lf 9002776804577094483994) (lf 69276749652046) (lf 69276749652046)) (lf 7895918115857467949080)) (node (node (lf 1450033) (lf 909820591874850858) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 909824986230177804) (lf 14027448521) (lf 14027448521)) (node (lf 1144052860663316666) (lf 7748542328248197529636) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9150422815860589019164))) (node (node (node (lf 95668115996815) (lf 9371909855430677545006) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416639129) (lf 84671522357260) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 1062942980078141482) (lf 67626072629275) (lf 67626072629275)) (node (lf 3473729) (lf 8707773027779420438578) (lf 3473729) (lf 3473729))) (node (node (lf 981886983952629915) (lf 9372026969911710318676) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341791) (lf 882798994580340778) (lf 4228341791) (lf 4228341791)) (node (lf 761937) (lf 7453250299084138692628) (lf 761937) (lf 761937)) (node (lf 9371648630159615164432) (lf 129749754937448) (lf 9371648630159615164432) (lf 9371648630159615164432))) (node (node (lf 828759099802157192) (lf 882786895388745748) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 118760746287240) (lf 134149948997644) (lf 118760746287240) (lf 118760746287240)) (node (lf 68727597867093) (lf 882790197279359002) (lf 68727597867093) (lf 68727597867093)) (lf 7379535382582227583000)) (node (node (lf 16174686381) (lf 909824992068845618) (lf 16174686381) (lf 16174686381)) (node (lf 14363033811) (lf 111057654333452) (lf 14363033811) (lf 14363033811)) (node (lf 139104664527037) (lf 90167873175588) (lf 139104664527037) (lf 139104664527037)) (lf 9371927859933582409756))) (node (node (node (lf 46732801187861) (lf 9371864823832450269238) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924949019) (lf 93468018933802) (lf 67623924949019) (lf 67623924949019)) (node (lf 120410684874907) (lf 107761669832772) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375457) (lf 9003074055346641010738) (lf 3375457) (lf 3375457))) (node (node (lf 990895282853224596) (lf 81372988317716) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 17114325151) (lf 97865662644274) (lf 17114325151) (lf 17114325151)) (node (lf 1777825) (lf 7453367392674450538516) (lf 1777825) (lf 1777825)) (lf 7527109330774125920272)) (node (node (lf 33538124898317) (lf 1157532866709061658) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551710789) (lf 738675003700232204) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135043461982617780) (lf 1062934181837635610) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7895918118056491204636)) (node (node (lf 33538661834789) (lf 1062957271447273505) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206611) (lf 137447141605388) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056893) (lf 801734200079564842) (lf 1056893) (lf 1056893)) (lf 9371783745845017919518))) (node (node (node (lf 14429708441) (lf 9371873833230728282170) (lf 14429708441) (lf 14429708441)) (node (lf 138001528610971) (lf 909808497716707348) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369933) (lf 1126015365093998674) (lf 8389369933) (lf 8389369933)) (node (lf 3473785) (lf 945863681806843972) (lf 3473785) (lf 3473785))) (node (node (lf 270361) (lf 107756703195148) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 1126010966644834378) (lf 1548449) (lf 1548449)) (node (lf 68177238007852) (lf 9224470996535902896148) (lf 68177238007852) (lf 68177238007852)) (lf 7379400274593406222360)) (node (node (lf 1062952877965025450) (lf 1157532867380150308) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1062970472298815684) (lf 1062939679260966924) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140754200461528) (lf 9224137738959569895460) (lf 140754200461528) (lf 140754200461528)) (lf 9150359765465805717532)) (node (node (lf 134702591025317) (lf 141300801126474) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 945837295138390036) (lf 1761367) (lf 1761367)) (node (lf 3522833) (lf 9224281857446180896810) (lf 3522833) (lf 3522833)) (lf 9371864816135868874792))))) (node (node (node (node (node (lf 1351817) (lf 9372026945722454507560) (lf 1351817) (lf 1351817)) (node (lf 9002857885867424759972) (lf 141301337931858) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038163) (lf 81373390880788) (lf 14967038163) (lf 14967038163)) (node (lf 3490073) (lf 945849388155682858) (lf 3490073) (lf 3490073))) (node (node (lf 14362787992) (lf 9150666026733141884986) (lf 14362787992) (lf 14362787992)) (node (lf 7010609527555859234970) (lf 1098959682066612244) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853149) (lf 1126029658745159788) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 9224434994127162933316) (lf 3416479) (lf 3416479))) (node (node (lf 1319057) (lf 141303082745868) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 1126015364691345490) (lf 1450145) (lf 1450145)) (node (lf 132507057627309) (lf 7748371185964799000602) (lf 132507057627309) (lf 132507057627309)) (lf 9150287705672744402968)) (node (node (lf 61027123585067) (lf 90167335747617) (lf 61027123585067) (lf 61027123585067)) (node (lf 122609439694991) (lf 801734195516096524) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827377979451) (lf 801730901007810596) (lf 69827377979451) (lf 69827377979451)) (lf 9371729701549977747484))) (node (node (node (lf 900812294652559497) (lf 7896026214343152943150) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825655861) (lf 1157562559026380908) (lf 3825655861) (lf 3825655861)) (node (lf 14564368537) (lf 909817294212382756) (lf 14564368537) (lf 14564368537)) (node (lf 3457327) (lf 1125993373519233066) (lf 3457327) (lf 3457327))) (node (node (lf 50031738724379) (lf 9371900864724097204300) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 801730902752641060) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 7231862348601457147924) (lf 17114587355) (lf 17114587355)) (node (lf 7822104113566684741648) (lf 111058594152522) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 12215238824) (lf 17248141416) (lf 12215238824) (lf 12215238824)) (node (lf 712783) (lf 81373390077964) (lf 712783) (lf 712783)) (node (lf 62129856946281) (lf 8707664928194223816730) (lf 62129856946281) (lf 62129856946281)) (lf 9371657641756916432920)) (node (node (lf 3288702993) (lf 141298653528106) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 1098976173398310924) (lf 16174948553) (lf 16174948553)) (node (lf 68727732019261) (lf 909817292601770020) (lf 68727732019261) (lf 68727732019261)) (lf 9298077833243826683932))) (node (node (node (lf 10035389090458612408332) (lf 9371783757939645825076) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12416524441) (lf 111059801817100) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139091) (lf 882803393029505074) (lf 138003542139091) (lf 138003542139091)) (node (lf 3424585) (lf 945853785262669874) (lf 3424585) (lf 3424585))) (node (node (lf 51129237069837) (lf 9372081014206750490710) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341871) (lf 93467616067626) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 9002776801278559600660) (lf 1827037) (lf 1827037)) (node (lf 6862900443329807499280) (lf 129750291824748) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 3892674603) (lf 1098959680723755028) (lf 3892674603) (lf 3892674603)) (node (lf 5235114059) (lf 765693303332175884) (lf 5235114059) (lf 5235114059)) (node (lf 68177774944308) (lf 9002920919765170602010) (lf 68177774944308) (lf 68177774944308)) (lf 7896107267041817853976)) (node (node (lf 32439284441139) (lf 141299190399026) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 1126010965704917004) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872510601273245884) (lf 90167873224740) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 8043555122140730982430))) (node (node (node (lf 10537345173) (lf 9372062982216054931510) (lf 10537345173) (lf 10537345173)) (node (lf 103916399648939) (lf 9530572904) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675162) (lf 1126007668512604228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3539297) (lf 9224471013028577312818) (lf 3539297) (lf 3539297))) (node (node (lf 1288081174635479071) (lf 141300398620740) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 466993) (lf 1062957273326649412) (lf 466993) (lf 466993)) (node (lf 66528037642281) (lf 9002920916466635718676) (lf 66528037642281) (lf 66528037642281)) (lf 9298077826646756917264)) (node (node (lf 90673421238059478307651596) (lf 1157554856941944858) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 945840589646282764) (lf 59928551661581) (lf 59928551661581)) (node (lf 69277286588502) (lf 1098962979393536026) (lf 69277286588502) (lf 69277286588502)) (lf 9371657643955939688476)) (node (node (lf 93091568025198314593337364) (lf 141300398473284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 134148204118028) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105593) (lf 8707746001783609655338) (lf 2105593) (lf 2105593)) (lf 9298140884738121613342)))) (node (node (node (node (lf 1613989) (lf 9371765739143089799212) (lf 1613989) (lf 1613989)) (node (lf 9002857885867424645268) (lf 141303082745960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 801725405597155354) (lf 5973401673) (lf 5973401673)) (node (lf 3490077) (lf 1098971775352242218) (lf 3490077) (lf 3490077))) (node (node (lf 10330573028833030774804) (lf 8855355999663247949896) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9224218816401005428890) (lf 765696608175472666) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353229) (lf 6051225691885624573972) (lf 16980353229) (lf 16980353229)) (node (lf 3539325) (lf 1126007667170394180) (lf 3539325) (lf 3539325))) (node (node (lf 2953117733) (lf 141304022384652) (lf 2953117733) (lf 2953117733)) (node (lf 1613893) (lf 9127772264) (lf 1613893) (lf 1613893)) (node (lf 131957301805228) (lf 738675009203240986) (lf 131957301805228) (lf 131957301805228)) (lf 6420178589958019465240)) (node (node (lf 97318524510351) (lf 141298250989604) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465169) (lf 93465468026892) (lf 5436465169) (lf 5436465169)) (node (lf 69277555056698) (lf 7748515306650433257508) (lf 69277555056698) (lf 69277555056698)) (lf 9371765730346996776988))) (node (node (node (lf 42334217805837) (lf 8855274920576303972398) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825639449) (lf 137447611514990) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 90169483837476) (lf 1794139) (lf 1794139)) (node (lf 3359031) (lf 8707746006181656166450) (lf 3359031) (lf 3359031))) (node (node (lf 49481915809819) (lf 9372081008709192351820) (lf 49481915809819) (lf 49481915809819)) (node (lf 12685058205) (lf 90169081135140) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 8707601874500905631764) (lf 14967038111) (lf 14967038111)) (node (lf 9150269686876188377104) (lf 1062964968163213394) (lf 9150269686876188377104) (lf 9150269686876188377104))) (node (node (lf 1333096279248805924) (lf 17248141430) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 7047028805) (lf 97866064740364) (lf 7047028805) (lf 7047028805)) (node (lf 111225898279994892218925104) (lf 9224173762259030786074) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7822194189957278826520)) (node (node (lf 7583703057) (lf 93466407551009) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 945863679390810124) (lf 50033618231379) (lf 50033618231379)) (node (lf 114852675792889672658288700) (lf 945846089083928612) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043735265026314502172))) (node (node (node (lf 114908697059465) (lf 9372080995515052818484) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487979) (lf 9127706636) (lf 33539064487979) (lf 33539064487979)) (node (lf 122610245066955) (lf 1062947378124652594) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391821) (lf 945853786202193970) (lf 3391821) (lf 3391821))) (node (node (lf 103914386186389) (lf 9372081032898448162936) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325087) (lf 882803392626851890) (lf 12819325087) (lf 12819325087)) (node (lf 1826977) (lf 7453286327881157722132) (lf 1826977) (lf 1826977)) (node (lf 7895918111459421437968) (lf 137447141720174) (lf 7895918111459421437968) (lf 7895918111459421437968))) (node (node (lf 102266259734699) (lf 765696601867165722) (lf 102266259734699) (lf 102266259734699)) (node (lf 119860593524939) (lf 945837291111350284) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104933028021) (lf 9002956948562189631514) (lf 139104933028021) (lf 139104933028021)) (lf 9372026936926361485336)) (node (node (lf 102816619602099) (lf 1157559256599134258) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135043605) (lf 1098993765584617484) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138711704186097745982) (lf 7231925411090868355114) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 7527109338470707314718))) (node (node (node (lf 117110136316053) (lf 9371846811632964010042) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001394393259) (lf 9530572918) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241869909) (lf 1098989369283215434) (lf 6241869909) (lf 6241869909)) (node (lf 3457393) (lf 8707773037675025088580) (lf 3457393) (lf 3457393))) (node (node (lf 122606218076303) (lf 17248092278) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564861) (lf 1126007668109951044) (lf 1564861) (lf 1564861)) (node (lf 61579698176040) (lf 9002956945263654748180) (lf 61579698176040) (lf 61579698176040)) (lf 9372080975723843518480)) (node (node (lf 130303739125925) (lf 1157562553523453978) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 1125984577425457164) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 7231889378995314442276) (lf 2039929) (lf 2039929)) (lf 6715389547731715719196)) (node (node (lf 134702591025331) (lf 141300801011786) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 137447141720076) (lf 134704470204565) (lf 134704470204565)) (node (lf 3482023) (lf 9224254835848416624682) (lf 3482023) (lf 3482023)) (lf 7895990182247599030312)))) (node (node (node (node (lf 13490069641) (lf 8855337969871575646252) (lf 13490069641) (lf 13490069641)) (node (lf 1396180759832100919) (lf 137449758998632) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 5973385241) (lf 1062934183985119258) (lf 5973385241) (lf 5973385241)) (node (lf 3408169) (lf 9003074050948594499626) (lf 3408169) (lf 3408169))) (node (node (lf 12416393365) (lf 9150548940839411433544) (lf 12416393365) (lf 12416393365)) (node (lf 4094124061) (lf 945840593270620186) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 7453178241490100633620) (lf 6376087631) (lf 6376087631)) (node (lf 5829855753602429288464) (lf 9002956974950468698186) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 11611218085) (lf 90170759168036) (lf 11611218085) (lf 11611218085)) (node (lf 5637767237) (lf 129751499849836) (lf 5637767237) (lf 5637767237)) (node (lf 69826572574767) (lf 765696606027989018) (lf 69826572574767) (lf 69826572574767)) (lf 7526983234382605828120)) (node (node (lf 105015105904783) (lf 1157522972178006058) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436416017) (lf 93466407550988) (lf 5436416017) (lf 5436416017)) (node (lf 140204578660539) (lf 9002893903664964468772) (lf 140204578660539) (lf 140204578660539)) (lf 7822257242551085383708))) (node (node (node (lf 113810124972175) (lf 7896161322331974303790) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639513) (lf 141304022384758) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 909820592747266090) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375425) (lf 9224254840246463135794) (lf 3375425) (lf 3375425))) (node (node (lf 120409073901723) (lf 9372062995410194464846) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 90169081249828) (lf 16980091037) (lf 16980091037)) (node (lf 778333) (lf 9224110708565712601108) (lf 778333) (lf 778333)) (node (lf 7379400270195359711248) (lf 1126015363751723090) (lf 7379400270195359711248) (lf 7379400270195359711248))) (node (node (lf 12416524453) (lf 1157515274120101908) (lf 12416524453) (lf 12416524453)) (node (lf 12101532535098593321028) (lf 9530310668) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 140753663295664) (lf 8707745992987516633114) (lf 140753663295664) (lf 140753663295664)) (lf 7527055291976643887128)) (node (node (lf 16174686383) (lf 882803394304573490) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 107760058925068) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067245757) (lf 1062939679261524004) (lf 139105067245757) (lf 139105067245757)) (lf 8855419025868775440412))) (node (node (node (lf 29139004497941) (lf 8855337975369133785142) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624193450027) (lf 81373391028244) (lf 67624193450027) (lf 67624193450027)) (node (lf 122610245001371) (lf 1125997772907954226) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424597) (lf 97864454570034) (lf 3424597) (lf 3424597))) (node (node (lf 990879889489084564) (lf 17248092172) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114325175) (lf 1062947377721999410) (lf 17114325175) (lf 17114325175)) (node (lf 1810593) (lf 801722104914788372) (lf 1810593) (lf 1810593)) (lf 7379472327789397770256)) (node (node (lf 1417261) (lf 1157522971104264218) (lf 1417261) (lf 1417261)) (node (lf 14631420107) (lf 1098959680723648524) (lf 14631420107) (lf 14631420107)) (node (lf 138555110105268) (lf 1098962979259219994) (lf 138555110105268) (lf 138555110105268)) (lf 7379409283991684235292)) (node (node (lf 12483723443) (lf 945863679390810145) (lf 12483723443) (lf 12483723443)) (node (lf 134704738771155) (lf 7382827020) (lf 134704738771155) (lf 134704738771155)) (node (lf 140754602934462) (lf 8707664936990316838954) (lf 140754602934462) (lf 140754602934462)) (lf 8855274911780210950174))) (node (node (node (lf 14295670933) (lf 8855364999165921312826) (lf 14295670933) (lf 14295670933)) (node (lf 138001528610995) (lf 765693309640589332) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241820749) (lf 115458251276370) (lf 6241820749) (lf 6241820749)) (node (lf 3408249) (lf 9224281871739832057924) (lf 3408249) (lf 3408249))) (node (node (lf 1318945) (lf 90162369667084) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 111059802112074) (lf 2105535) (lf 2105535)) (node (lf 68727060930605) (lf 9003074038853966594068) (lf 68727060930605) (lf 68727060930605)) (lf 6420169582758764707864)) (node (node (lf 846773498580123812) (lf 801730904430362660) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 130306155323589) (lf 909817289648668684) (lf 130306155323589) (lf 130306155323589)) (node (lf 113643749955258445950943288) (lf 765702103988781092) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 7895981168451274506268)) (node (node (lf 99517816152213) (lf 1098989367538040865) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 801722107062272020) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3440913) (lf 909820590599782442) (lf 3440913) (lf 3440913)) (lf 9371765736944066543656)))) (node (node (node (node (lf 92919001391241) (lf 7896161321232462676012) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819292339) (lf 1157559260491448428) (lf 12819292339) (lf 12819292339)) (node (lf 14564384969) (lf 1125984578768420890) (lf 14564384969) (lf 14564384969)) (node (lf 3391789) (lf 93466408108074) (lf 3391789) (lf 3391789))) (node (node (lf 7969822190145161560200) (lf 9372062992111659581512) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094009373) (lf 1098962980601495578) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 9002704743684521541652) (lf 8523603999) (lf 8523603999)) (node (lf 6641512492847125954576) (lf 111058594103370) (lf 6641512492847125954576) (lf 6641512492847125954576))) (node (node (lf 12282355881) (lf 97867340562482) (lf 12282355881) (lf 12282355881)) (node (lf 116561924391109) (lf 137448081277038) (lf 116561924391109) (lf 116561924391109)) (node (lf 69276749652014) (lf 765696606967513114) (lf 69276749652014) (lf 69276749652014)) (lf 8043492068447412797464)) (node (node (lf 3288719405) (lf 1157536166317735978) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 945853783786012684) (lf 16174948559) (lf 16174948559)) (node (lf 138555311210682) (lf 909817291662245924) (lf 138555311210682) (lf 138555311210682)) (lf 9297996768450533867548))) (node (node (node (lf 113260302041231) (lf 9371927869829187059758) (lf 113260302041231) (lf 113260302041231)) (node (lf 16711622839) (lf 90169080578060) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961290) (lf 93468018720810) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3506497) (lf 909824988646293554) (lf 3506497) (lf 3506497))) (node (node (lf 119859250954395) (lf 9372081013107238862932) (lf 119859250954395) (lf 119859250954395)) (node (lf 8523341883) (lf 909820592344612906) (lf 8523341883) (lf 8523341883)) (node (lf 761889) (lf 7748398204264028389396) (lf 761889) (lf 761889)) (node (lf 6198817656675055681552) (lf 1126029657402867816) (lf 6198817656675055681552) (lf 6198817656675055681552))) (node (node (lf 1400875) (lf 909808493555621908) (lf 1400875) (lf 1400875)) (node (lf 118761216090248) (lf 9530425356) (lf 118761216090248) (lf 118761216090248)) (node (lf 68727597867061) (lf 9224254827052323602458) (lf 68727597867061) (lf 68727597867061)) (lf 7600896311467144855576)) (node (node (lf 11879653521) (lf 909824989921361970) (lf 11879653521) (lf 11879653521)) (node (lf 14631469267) (lf 1062960569982205964) (lf 14631469267) (lf 14631469267)) (node (lf 9445872513900345131228) (lf 1125990074984235044) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 9372026939125384740892))) (node (node (node (lf 28589181566997) (lf 9371900852629469298742) (lf 28589181566997) (lf 28589181566997)) (node (lf 67623924883483) (lf 97866065444914) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407855771) (lf 1062957273729302596) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408225) (lf 1062947376514039858) (lf 3408225) (lf 3408225))) (node (node (lf 1302559) (lf 141297177395220) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 1125997772505301042) (lf 516153) (lf 516153)) (node (lf 2105553) (lf 7748515297854340235284) (lf 2105553) (lf 2105553)) (lf 8043618164838932889616)) (node (node (lf 59926403964941) (lf 909815645750247450) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 765696601867108364) (lf 42336231399437) (lf 42336231399437)) (node (lf 69827109511255) (lf 1062934182374506522) (lf 69827109511255) (lf 69827109511255)) (lf 8043492070646436053020)) (node (node (lf 29140480991253) (lf 1157554859760517188) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330785941) (lf 129749754937356) (lf 121510330785941) (lf 121510330785941)) (node (lf 1056889) (lf 9224173771055123808298) (lf 1056889) (lf 1056889)) (lf 8043699237328807100446))) (node (node (node (lf 14429905049) (lf 8855419042361449857082) (lf 14429905049) (lf 14429905049)) (node (lf 102816351084699) (lf 945837294735736852) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369885) (lf 129751902421096) (lf 8389369885) (lf 8389369885)) (node (lf 3506553) (lf 9224317900536851087428) (lf 3506553) (lf 3506553))) (node (node (lf 270353) (lf 107762944606220) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 115457848574034) (lf 2105533) (lf 2105533)) (node (lf 61579966644268) (lf 1125981278891327508) (lf 61579966644268) (lf 61579966644268)) (lf 7600761203478323494936)) (node (node (lf 1062952877763674276) (lf 945846087204503585) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1695823) (lf 90167335747596) (lf 1695823) (lf 1695823)) (node (lf 1153058410180837560) (lf 7231925407792333471780) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 9297933718055750565916)) (node (node (lf 134702591025301) (lf 1157562556744679498) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401683) (lf 81373390766100) (lf 5973401683) (lf 5973401683)) (node (lf 3375385) (lf 945849387216158762) (lf 3375385) (lf 3375385)) (lf 7896161319033439420456))))) (node (node (node (node (node (lf 1613961) (lf 9372062974519473537064) (lf 1613961) (lf 1613961)) (node (lf 9002857885867424759956) (lf 1098993765584617505) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122060287959250) (lf 1125981280233537556) (lf 122060287959250) (lf 122060287959250)) (node (lf 3522841) (lf 9224317886243199926314) (lf 3522841) (lf 3522841))) (node (node (lf 117659959279768) (lf 9298239979323086733370) (lf 117659959279768) (lf 117659959279768)) (node (lf 9224227824150620029098) (lf 81372988227604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832804045) (lf 137448483930222) (lf 14832804045) (lf 14832804045)) (node (lf 3441021) (lf 107760059269188) (lf 3441021) (lf 3441021))) (node (node (lf 1351717) (lf 7382245388) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 129751499767912) (lf 2105521) (lf 2105521)) (node (lf 139104127393965) (lf 738675008263716890) (lf 139104127393965) (lf 139104127393965)) (lf 9371648634557661675544)) (node (node (lf 11142328850567662002218) (lf 90168611422244) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 122059751022794) (lf 882798990016725004) (lf 122059751022794) (lf 122059751022794)) (node (lf 68727731871803) (lf 801730901544681508) (lf 68727731871803) (lf 68727731871803)) (lf 6862999529118679597084))) (node (node (node (lf 24740957921293) (lf 9150404811357684154414) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655833) (lf 17247944814) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 945846091231412260) (lf 16711885001) (lf 16711885001)) (node (lf 3522863) (lf 7453367409167124955186) (lf 3522863) (lf 3522863))) (node (node (lf 50031738740763) (lf 9371927886321861476428) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 882795696045457444) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 7453223277486374420500) (lf 14967070879) (lf 14967070879)) (node (lf 7895891089861657165840) (lf 9224471026222716846154) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 1384489) (lf 141303083024492) (lf 1384489) (lf 1384489)) (node (lf 5772001352) (lf 84671925010444) (lf 5772001352) (lf 5772001352)) (node (lf 62129722695729) (lf 801725403449671706) (lf 62129722695729) (lf 62129722695729)) (lf 6641602569237720039448)) (node (node (lf 7583703085) (lf 1157554858015686698) (lf 7583703085) (lf 7583703085)) (node (lf 14027399313) (lf 97864454127628) (lf 14027399313) (lf 14027399313)) (node (lf 68727329366109) (lf 9224281854147646013476) (lf 68727329366109) (lf 68727329366109)) (lf 9371864809538799108124))) (node (node (node (lf 1225023082331373585) (lf 7822320306140008218676) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 16711622825) (lf 115457848393740) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 909824990793777202) (lf 121510733439131) (lf 121510733439131)) (node (lf 3457353) (lf 8707809056576439468082) (lf 3457353) (lf 3457353))) (node (node (lf 85837127663781805736280084) (lf 9372026973210245202010) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 1098971776694517802) (lf 8523341855) (lf 8523341855)) (node (lf 1827033) (lf 765693308432629780) (lf 1827033) (lf 1827033)) (node (lf 7379409277394614468624) (lf 1099008059370274924) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 3892690987) (lf 1157559254585868308) (lf 3892690987) (lf 3892690987)) (node (lf 6040420427) (lf 801722100888010764) (lf 6040420427) (lf 6040420427)) (node (lf 65978550091828) (lf 945840591123136538) (lf 65978550091828) (lf 65978550091828)) (lf 9371864807339775852568)) (node (node (lf 3624304691) (lf 1062947379399721010) (lf 3624304691) (lf 3624304691)) (node (lf 64327135158293) (lf 115455700910092) (lf 64327135158293) (lf 64327135158293)) (node (lf 2089087) (lf 1125990074984284196) (lf 2089087) (lf 2089087)) (lf 6862972508620426952734))) (node (node (node (lf 99516339658901) (lf 9372080996614564446262) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916399648923) (lf 129751902650476) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 945866981952340042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375473) (lf 1125997771565744178) (lf 3375473) (lf 3375473))) (node (node (lf 10671579279) (lf 17248092264) (lf 10671579279) (lf 10671579279)) (node (lf 466977) (lf 107761267228740) (lf 466977) (lf 466977)) (node (lf 62129453998121) (lf 9224281845351552991252) (lf 62129453998121) (lf 62129453998121)) (lf 9371864802941729341456)) (node (node (lf 97318390292645) (lf 141297579835418) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 84669374873612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69277286588470) (lf 9224470999834437779482) (lf 69277286588470) (lf 69277286588470)) (lf 7895963154052764991516)) (node (node (lf 93091568025198314593222676) (lf 1126007669787672644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 7919747084) (lf 134704738771093) (lf 134704738771093)) (node (lf 2105585) (lf 882798992835510314) (lf 2105585) (lf 2105585)) (lf 9371927861033094037534)))) (node (node (node (node (lf 107763146588296) (lf 7896044227642150830124) (lf 107763146588296) (lf 107763146588296)) (node (lf 1499191) (lf 17247879272) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 882790198889971738) (lf 8120901719) (lf 8120901719)) (node (lf 3359007) (lf 93466408058922) (lf 3359007) (lf 3359007))) (node (node (lf 1261056277933719577) (lf 9371864833728054919240) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 9224227823600260169882) (lf 801725405194502170) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832738461) (lf 6272586620770541846548) (lf 14832738461) (lf 14832738461)) (node (lf 3359103) (lf 945866979402203210) (lf 3359103) (lf 3359103))) (node (node (lf 3489988645) (lf 88520619311124) (lf 3489988645) (lf 3489988645)) (node (lf 46734412161093) (lf 137448081277032) (lf 46734412161093) (lf 46734412161093)) (node (lf 138554371571884) (lf 9224110711864247484442) (lf 138554371571884) (lf 138554371571884)) (lf 6641539518842936737816)) (node (node (lf 11879702671) (lf 1125990074983677985) (lf 11879702671) (lf 11879702671)) (node (lf 5436448841) (lf 1062942977795899404) (lf 5436448841) (lf 5436448841)) (node (lf 68177976049722) (lf 882795693897973796) (lf 68177976049722) (lf 68177976049722)) (lf 7379535384781250838556))) (node (node (node (lf 41784394776589) (lf 9297996778346138517550) (lf 41784394776589) (lf 41784394776589)) (node (lf 8120639541) (lf 141304022384750) (lf 8120639541) (lf 8120639541)) (node (lf 51133398278219) (lf 90169483903012) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359035) (lf 882803390882021426) (lf 3359035) (lf 3359035))) (node (node (lf 102815008792731) (lf 9371909873022863589454) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 1062939681140604964) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 738671710131486740) (lf 17114587343) (lf 17114587343)) (node (lf 9297843639466133225488) (lf 1062964968700084306) (lf 9297843639466133225488) (lf 9297843639466133225488))) (node (node (lf 1333122668064800809) (lf 141304022548602) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 7047094345) (lf 107761669537804) (lf 7047094345) (lf 7047094345)) (node (lf 132507057660081) (lf 7453367395972985421850) (lf 132507057660081) (lf 132507057660081)) (lf 7895981166252251250712)) (node (node (lf 11879702701) (lf 141298653642794) (lf 11879702701) (lf 11879702701)) (node (lf 5772050515) (lf 1062957271447273484) (lf 5772050515) (lf 5772050515)) (node (lf 114852675792889672121417788) (lf 9002956954059747770404) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9150539909450900865052))) (node (node (node (lf 936845490254913678) (lf 7379535399074901999670) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 33539064487963) (lf 134149546344460) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003676356819) (lf 97866065231922) (lf 138003676356819) (lf 138003676356819)) (node (lf 3457357) (lf 9224317890641246437426) (lf 3457357) (lf 3457357))) (node (node (lf 121508719730843) (lf 10805583884) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 909824990391124018) (lf 17114325179) (lf 17114325179)) (node (lf 1810649) (lf 7748434233061047418900) (lf 1810649) (lf 1810649)) (lf 8043492064049366286352)) (node (node (lf 11678351531) (lf 765700457674129434) (lf 11678351531) (lf 11678351531)) (node (lf 119860593524939) (lf 81370839941132) (lf 119860593524939) (lf 119860593524939)) (node (lf 136905641074869) (lf 945840592062660634) (lf 136905641074869) (lf 136905641074869)) (lf 9372080980121890029592)) (node (node (lf 102266796671155) (lf 141299190513714) (lf 102266796671155) (lf 102266796671155)) (node (lf 102762974726248130400632852) (lf 115456640434188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754603163870) (lf 7453286339975785627690) (lf 140754603163870) (lf 140754603163870)) (lf 7600896314765679738910))) (node (node (node (lf 12147990677) (lf 8043699252721969889338) (lf 12147990677) (lf 12147990677)) (node (lf 138001394393243) (lf 137448484044922) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869901) (lf 111060204830794) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 909834884250943556) (lf 3482023) (lf 3482023))) (node (node (lf 12819095695) (lf 9529729036) (lf 12819095695) (lf 12819095695)) (node (lf 1564857) (lf 945866981549686858) (lf 1564857) (lf 1564857)) (node (lf 65977744687144) (lf 9224317874148572020756) (lf 65977744687144) (lf 65977744687144)) (lf 5829873772398985314328)) (node (node (lf 130304812884139) (lf 765702099425329185) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323595) (lf 765702099425329164) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528440393833) (lf 7453250307880231714852) (lf 66528440393833) (lf 66528440393833)) (lf 6862963500321660567580)) (node (node (lf 103915996995749) (lf 1062960569982205985) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 693635716005183508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 7748542331546732412970) (lf 3514795) (lf 3514795)) (lf 7379517376979811090472)))) (node (node (node (node (lf 11342651529) (lf 7600977387255553949740) (lf 11342651529) (lf 11342651529)) (node (lf 12416639155) (lf 141304022384744) (lf 12416639155) (lf 12416639155)) (node (lf 8120901705) (lf 84671925698586) (lf 8120901705) (lf 8120901705)) (node (lf 3424553) (lf 1062942978467528746) (lf 3424553) (lf 3424553))) (node (node (lf 14563877013) (lf 9150666034429723279432) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 84671522996250) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 7748326146669990330388) (lf 8523604059) (lf 8523604059)) (node (lf 6198790635077291409424) (lf 945866980341727306) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 12148088997) (lf 90169483993124) (lf 12148088997) (lf 12148088997)) (node (lf 117111747322053) (lf 1126029658342506604) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856700463) (lf 8707628899397204787226) (lf 62129856700463) (lf 62129856700463)) (lf 7600770210677578252312)) (node (node (lf 12819226767) (lf 882798990016725025) (lf 12819226767) (lf 12819226767)) (node (lf 7583965201) (lf 1125993373518610444) (lf 7583965201) (lf 7583965201)) (node (lf 139654890217690) (lf 882795694837497892) (lf 139654890217690) (lf 139654890217690)) (lf 8043618171436002656284))) (node (node (node (lf 113811198713999) (lf 8855401021365870575662) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 9530572812) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 945849389766295594) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408193) (lf 7748542335944778924082) (lf 3408193) (lf 3408193))) (node (node (lf 102265185861787) (lf 9298122900026426048596) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341815) (lf 1125990075923906596) (lf 4228341815) (lf 4228341815)) (node (lf 778329) (lf 6567806583544469602324) (lf 778329) (lf 778329)) (node (lf 7822122127965194256400) (lf 9224471030620763357266) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 11879653513) (lf 765693303332282388) (lf 11879653513) (lf 11879653513)) (node (lf 118761216090308) (lf 129751902421004) (lf 118761216090308) (lf 118761216090308)) (node (lf 1153054011597390000) (lf 882790196742488090) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 7822203197156533583896)) (node (node (lf 11879686313) (lf 882803392157089842) (lf 11879686313) (lf 11879686313)) (node (lf 119861130461395) (lf 1126007667169984524) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067180253) (lf 90167336304676) (lf 139105067180253) (lf 139105067180253)) (lf 9150566931048665137180))) (node (node (node (lf 46731190542357) (lf 9150485880549023481910) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439015923739) (lf 84671925911578) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003676356763) (lf 909834886398427204) (lf 138003676356763) (lf 138003676356763)) (node (lf 3359067) (lf 1125997771565629490) (lf 3359067) (lf 3359067))) (node (node (lf 8117414157133615939732) (lf 10805690504) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819226783) (lf 97865662578738) (lf 12819226783) (lf 12819226783)) (node (lf 1777873) (lf 9002812830075578630164) (lf 1777873) (lf 1777873)) (lf 9371720687753653223440)) (node (node (lf 24741897609229) (lf 882790193923629082) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 81371779465228) (lf 1679437) (lf 1679437)) (node (lf 136355885252788) (lf 84670315036698) (lf 136355885252788) (lf 136355885252788)) (lf 7526983236581629083676)) (node (node (lf 12483739827) (lf 1157540566109143108) (lf 12483739827) (lf 12483739827)) (node (lf 119311307530389) (lf 134148204068876) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105473) (lf 801734199542693930) (lf 2105473) (lf 2105473)) (lf 9150422816960100646942))) (node (node (node (lf 954862087519273109) (lf 9150512904345811009594) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 105015911211163) (lf 801722106659618836) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369941) (lf 1098993767329726546) (lf 8389369941) (lf 8389369941)) (node (lf 3424633) (lf 8707809066472044118084) (lf 3424633) (lf 3424633))) (node (node (lf 270367) (lf 141298250317836) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 1098989368880562250) (lf 1548473) (lf 1548473)) (node (lf 62129722466349) (lf 1062930883839623188) (lf 62129722466349) (lf 62129722466349)) (lf 6641530511643681980440)) (node (node (lf 8707709976289488486564) (lf 882795691481792545) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990906280989769924) (lf 945846087204503564) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 113643749955258445950812216) (lf 9002776810074652622884) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043555121041219354652)) (node (node (lf 134702322573477) (lf 111058593857569) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 882786900355088404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3457297) (lf 9002920928561263624234) (lf 3457297) (lf 3457297)) (lf 9371783751342576058408)))) (node (node (node (node (lf 110511187435657) (lf 9298122878036193493036) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819292339) (lf 141303082827884) (lf 12819292339) (lf 12819292339)) (node (lf 16711885015) (lf 765702106136264740) (lf 16711885015) (lf 16711885015)) (node (lf 3440941) (lf 1125993373519167530) (lf 3440941) (lf 3440941))) (node (node (lf 1269787) (lf 9372081006510169096264) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 84671523110938) (lf 8389107757) (lf 8389107757)) (node (lf 4649007398023202455582) (lf 693635714394570772) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 6862873421732043227152) (lf 9003074068540780544074) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 1433769) (lf 141299190710322) (lf 1433769) (lf 1433769)) (node (lf 5839118409) (lf 134149546360948) (lf 5839118409) (lf 5839118409)) (node (lf 61580100878382) (lf 7231925402294775332890) (lf 61580100878382) (lf 61580100878382)) (lf 8855148807692109463576)) (node (node (lf 3288719401) (lf 945849385739436065) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 97863514603532) (lf 14027448465) (lf 14027448465)) (node (lf 139654822838458) (lf 8707773020082839044132) (lf 139654822838458) (lf 139654822838458)) (lf 9371783744745506291740))) (node (node (node (lf 113261375783055) (lf 9372062977818008420398) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416622761) (lf 93467615510540) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 1098971777097170986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522881) (lf 9002920932959310135346) (lf 3522881) (lf 3522881))) (node (node (lf 119859250970779) (lf 9371927891819419615318) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228309039) (lf 945849389363642410) (lf 4228309039) (lf 4228309039)) (node (lf 729121) (lf 765693307493105684) (lf 729121) (lf 729121)) (node (lf 6346391609265000529936) (lf 7919747176) (lf 6346391609265000529936) (lf 6346391609265000529936))) (node (node (lf 32438747504683) (lf 945837291111456788) (lf 32438747504683) (lf 32438747504683)) (node (lf 972891882211803272) (lf 137448483930124) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66528305913909) (lf 7748542322750639390746) (lf 66528305913909) (lf 66528305913909)) (lf 7822257240352062128152)) (node (node (lf 16174686377) (lf 1157536166854606898) (lf 16174686377) (lf 16174686377)) (node (lf 14631485651) (lf 111058056986636) (lf 14631485651) (lf 14631485651)) (node (lf 9445872513900345131196) (lf 1062939679395774500) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 9372080982320913285148))) (node (node (node (lf 46181367611413) (lf 9371927874227233570870) (lf 46181367611413) (lf 46181367611413)) (node (lf 94905178124558541550665770) (lf 107761670094916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407790235) (lf 107761669881924) (lf 138003407790235) (lf 138003407790235)) (node (lf 3473761) (lf 9224434984231558283314) (lf 3473761) (lf 3473761))) (node (node (lf 1288063580436160538) (lf 88521021915162) (lf 1288063580436160538) (lf 1288063580436160538)) (node (lf 516129) (lf 909834885995774020) (lf 516129) (lf 516129)) (node (lf 1712289) (lf 8707745989688981749780) (lf 1712289) (lf 1712289)) (lf 7600959357463881646096)) (node (node (lf 59926403915789) (lf 1157536165243994138) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 801725399422943244) (lf 59928551710733) (lf 59928551710733)) (node (lf 69827109511223) (lf 9224434971037418749978) (lf 69827109511223) (lf 69827109511223)) (lf 8855148809891132719132)) (node (node (lf 64324987412517) (lf 107759522054177) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 1099008059235991564) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056881) (lf 7453367404769078444074) (lf 1056881) (lf 1056881)) (lf 8043735266125826129950))) (node (node (node (lf 14429905055) (lf 9150566947541339553850) (lf 14429905055) (lf 14429905055)) (node (lf 138001260109995) (lf 81372988112916) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853205) (lf 9530359912) (lf 14832853205) (lf 14832853205)) (node (lf 3539321) (lf 107759522349124) (lf 3539321) (lf 3539321))) (node (node (lf 1319071) (lf 141300398063628) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 1062964969908043858) (lf 1515697) (lf 1515697)) (node (lf 68177036410924) (lf 6272631660065350516762) (lf 68177036410924) (lf 68177036410924)) (lf 7895909108658213191704)) (node (node (lf 1062952877965025444) (lf 945846090358997028) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6375989323) (lf 1098968476816801804) (lf 6375989323) (lf 6375989323)) (node (lf 140754200232120) (lf 7453286336677250744356) (lf 140754200232120) (lf 140754200232120)) (lf 9371720694350722990108)) (node (node (lf 134702859460773) (lf 141301337882706) (lf 134702859460773) (lf 134702859460773)) (node (lf 65427317907539) (lf 1062930885450235924) (lf 65427317907539) (lf 65427317907539)) (node (lf 3408153) (lf 8707809052178392956970) (lf 3408153) (lf 3408153)) (lf 8855401018067335692328))))) (node (node (node (node (node (lf 1351829) (lf 9372080988917983051816) (lf 1351829) (lf 1351829)) (node (lf 9002839869819446395028) (lf 1157559258746617938) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 738675010813853722) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 1062942977796407338) (lf 3391773) (lf 3391773))) (node (node (lf 14362787998) (lf 9298276008120105762874) (lf 14362787998) (lf 14362787998)) (node (lf 9224227824150620029082) (lf 1125981279830884372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 134149949014132) (lf 16980353237) (lf 16980353237)) (node (lf 3473789) (lf 1126007667170328644) (lf 3473789) (lf 3473789))) (node (node (lf 29140078370853) (lf 141303619682316) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 9127706728) (lf 2105505) (lf 2105505)) (node (lf 138554573168844) (lf 8707601877799440515098) (lf 138554573168844) (lf 138554573168844)) (lf 6198817661073102192664)) (node (node (lf 1360147564766560303) (lf 1098968476816801825) (lf 1360147564766560303) (lf 1360147564766560303)) (node (lf 999913480378728590) (lf 909820588183601164) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827243499579) (lf 9224173767756588924964) (lf 69827243499579) (lf 69827243499579)) (lf 8043591149838238384156))) (node (node (node (lf 42333143965709) (lf 9371765740242601426990) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639543) (lf 137447141654561) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 90169483788324) (lf 14564270233) (lf 14564270233)) (node (lf 3391797) (lf 7748515314347014651954) (lf 3391797) (lf 3391797))) (node (node (lf 31887850700827) (lf 9372026965513663807564) (lf 31887850700827) (lf 31887850700827)) (node (lf 16980091067) (lf 909817293809729572) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 7748371182666264117268) (lf 14967038159) (lf 14967038159)) (node (lf 8043465042451602014224) (lf 1126010965705277514) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 57727649128485) (lf 17248141422) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 90169483231244) (lf 1646665) (lf 1646665)) (node (lf 111225898279995991998988336) (lf 9002812833374113513498) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 7379472332187444281368)) (node (node (lf 3288670225) (lf 141298653577258) (lf 3288670225) (lf 3288670225)) (node (lf 16174948497) (lf 1125997771565187084) (lf 16174948497) (lf 16174948497)) (node (lf 68727329366077) (lf 945846088681275428) (lf 68727329366077) (lf 68727329366077)) (lf 8043708243428550230044))) (node (node (node (lf 10035389090458612408332) (lf 9371864822732938641460) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16711622809) (lf 9127657484) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139083) (lf 945853787812806706) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490121) (lf 945853785665323058) (lf 3490121) (lf 3490121))) (node (node (lf 85837127663781805736280076) (lf 9372063014101892137072) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 93467616133162) (lf 12819325111) (lf 12819325111)) (node (lf 1827025) (lf 9224137730163476873236) (lf 1827025) (lf 1827025)) (node (lf 7526983229984559317008) (lf 1126029657402949740) (lf 7526983229984559317008) (lf 7526983229984559317008))) (node (node (lf 102816082665643) (lf 141297177247764) (lf 102816082665643) (lf 102816082665643)) (node (lf 6040436811) (lf 882786895388639244) (lf 6040436811) (lf 6040436811)) (node (lf 68177573347380) (lf 8707809043382299934746) (lf 68177573347380) (lf 68177573347380)) (lf 7896161310237346398232)) (node (node (lf 3892740147) (lf 97863917256737) (lf 3892740147) (lf 3892740147)) (node (lf 48933972254741) (lf 1062964968028782604) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827243729007) (lf 1098968476951674916) (lf 69827243729007) (lf 69827243729007)) (lf 8043591150937750011934))) (node (node (node (lf 117108525703317) (lf 8855337977568157040698) (lf 117108525703317) (lf 117108525703317)) (node (lf 138001394393267) (lf 9530572910) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224362949183415074970) (lf 111060204716106) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408241) (lf 7748542345840383574084) (lf 3408241) (lf 3408241))) (node (node (lf 14966579355) (lf 141303082975340) (lf 14966579355) (lf 14966579355)) (node (lf 401441) (lf 1098986070345678916) (lf 401441) (lf 401441)) (node (lf 66527500509225) (lf 945837292588253204) (lf 66527500509225) (lf 66527500509225)) (lf 9298122862643030704144)) (node (node (lf 130304007577771) (lf 1157559254988521498) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 1062934181702746124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 65978684325942) (lf 1125984577426210842) (lf 65978684325942) (lf 65978684325942)) (lf 8043537106642709839900)) (node (node (lf 101716973740197) (lf 1157562556342026308) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 137447141654540) (lf 134705007206597) (lf 134705007206597)) (node (lf 3416479) (lf 9002893906963499352106) (lf 3416479) (lf 3416479)) (lf 9372026940224896368670)))) (node (node (node (node (lf 10268844169) (lf 8043618180232095678508) (lf 10268844169) (lf 10268844169)) (node (lf 65424767508531) (lf 141303619682408) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385289) (lf 945840593673273370) (lf 5973385289) (lf 5973385289)) (node (lf 3408159) (lf 1125993373519118378) (lf 3408159) (lf 3408159))) (node (node (lf 10330573028833030774804) (lf 9371873840927309676616) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094124085) (lf 882790198487318554) (lf 4094124085) (lf 4094124085)) (node (lf 16980353181) (lf 6567734525950431543316) (lf 16980353181) (lf 16980353181)) (node (lf 3383707) (lf 8707809069770579001418) (lf 3383707) (lf 3383707))) (node (node (lf 3490021413) (lf 88521021964314) (lf 3490021413) (lf 3490021413)) (node (lf 5100863557) (lf 129751499784300) (lf 5100863557) (lf 5100863557)) (node (lf 1135039063399170220) (lf 7231889373497756303386) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 6862900447727854010392)) (node (node (lf 12819226795) (lf 801734195516096545) (lf 12819226795) (lf 12819226795)) (node (lf 5436448785) (lf 93465870680076) (lf 5436448785) (lf 5436448785)) (node (lf 69277487677498) (lf 8707745998485074772004) (lf 69277487677498) (lf 69277487677498)) (lf 7527109337371195686940))) (node (node (node (lf 41784394874893) (lf 9371783754641110941742) (lf 41784394874893) (lf 41784394874893)) (node (lf 3825541145) (lf 141303619698804) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905995) (lf 1125990076326559780) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473723) (lf 9002893911361545863218) (lf 3473723) (lf 3473723))) (node (node (lf 120407194837147) (lf 9298140911126400680014) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 90169081184292) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 9002749779680795328532) (lf 14966972575) (lf 14966972575)) (node (lf 5829873768000938803216) (lf 1098993765584846930) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 10920940896786848227364) (lf 738671705165406228) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 57729796874309) (lf 111060204470284) (lf 57729796874309) (lf 57729796874309)) (node (lf 140753663525072) (lf 7748515301152875118618) (lf 140753663525072) (lf 140753663525072)) (lf 6862972505321892069400)) (node (node (lf 11879702697) (lf 1157562554597195818) (lf 11879702697) (lf 11879702697)) (node (lf 6040485971) (lf 107759522054156) (lf 6040485971) (lf 6040485971)) (node (lf 114852675792886373586534460) (lf 945846089620799524) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9298122869240100470812))) (node (node (node (lf 936845490254913672) (lf 8855274924974350483510) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 33539064422427) (lf 9127772172) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245066907) (lf 1098976175143682098) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375445) (lf 1062947375842918450) (lf 3375445) (lf 3375445))) (node (node (lf 121508719730837) (lf 88520619204628) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819292335) (lf 945853787410153522) (lf 12819292335) (lf 12819292335)) (node (lf 1810641) (lf 801722104512135188) (lf 1810641) (lf 1810641)) (lf 8855148803294062952464)) (node (node (lf 12483657899) (lf 1157518573057687578) (lf 12483657899) (lf 12483657899)) (node (lf 13826097355) (lf 1062930883167813644) (lf 13826097355) (lf 13826097355)) (node (lf 139104664330421) (lf 9224317877447106904090) (lf 139104664330421) (lf 139104664330421)) (lf 6346391615862070296604)) (node (node (lf 102266796671155) (lf 1125997774183022642) (lf 102266796671155) (lf 102266796671155)) (node (lf 102762974726248130400518164) (lf 1126015363751493644) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754603163838) (lf 7748434245155675324458) (lf 140754603163838) (lf 140754603163838)) (lf 7822257243650597011486))) (node (node (node (lf 14295474325) (lf 9371864826031473524794) (lf 14295474325) (lf 14295474325)) (node (lf 105015911276715) (lf 693635715602530324) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369947) (lf 1126010967047487562) (lf 8389369947) (lf 8389369947)) (node (lf 3506545) (lf 9002920942854914785348) (lf 3506545) (lf 3506545))) (node (node (lf 14966579343) (lf 84664610144268) (lf 14966579343) (lf 14966579343)) (node (lf 1564849) (lf 111059802062922) (lf 1564849) (lf 1564849)) (node (lf 1941613) (lf 1098959680724336660) (lf 1941613) (lf 1941613)) (lf 6198808653873847435288)) (node (node (lf 130304007577765) (lf 1157518573728776228) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 801730896981164044) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528440295513) (lf 7748398213060121411620) (lf 66528440295513) (lf 66528440295513)) (lf 7379472334386467536924)) (node (node (lf 103915996995733) (lf 1157554860163170378) (lf 103915996995733) (lf 103915996995733)) (node (lf 8117540287063797563540) (lf 738671712278970388) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3547567) (lf 909820590197129258) (lf 3547567) (lf 3547567)) (lf 8855256902879259574312)))) (node (node (node (node (lf 13490135177) (lf 9371864818334892130348) (lf 13490135177) (lf 13490135177)) (node (lf 12416639155) (lf 129749754937377) (lf 12416639155) (lf 12416639155)) (node (lf 8120901657) (lf 1098962981004148762) (lf 8120901657) (lf 8120901657)) (node (lf 3457321) (lf 9224434979833511772202) (lf 3457321) (lf 3457321))) (node (node (lf 14563877001) (lf 9298239987019668127816) (lf 14563877001) (lf 14563877001)) (node (lf 4094074925) (lf 1062934183582466074) (lf 4094074925) (lf 4094074925)) (node (lf 6376087583) (lf 693635713455046676) (lf 6376087583) (lf 6376087583)) (node (lf 6346364587667236257808) (lf 9224317903835385970762) (lf 6346364587667236257808) (lf 6346364587667236257808))) (node (node (lf 12148121765) (lf 141298251186212) (lf 12148121765) (lf 12148121765)) (node (lf 13758963909) (lf 134149546344558) (lf 13758963909) (lf 13758963909)) (node (lf 69826438094895) (lf 765696606430642202) (lf 69826438094895) (lf 69826438094895)) (lf 7822131139562495524888)) (node (node (lf 855780697969082510) (lf 1157532867782803498) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027448525) (lf 882803388063301644) (lf 14027448525) (lf 14027448525)) (node (lf 139654890217658) (lf 9224254832549881741348) (lf 139654890217658) (lf 139654890217658)) (lf 8855274910680699322396))) (node (node (node (lf 113811198828687) (lf 9150548926545760272430) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 81372987424780) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 93468018671658) (lf 67626072694811) (lf 67626072694811)) (node (lf 3440961) (lf 909824988243640370) (lf 3440961) (lf 3440961))) (node (node (lf 119857371906203) (lf 9371909876321398472788) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228341807) (lf 801734201287524394) (lf 4228341807) (lf 4228341807)) (node (lf 778273) (lf 7231889370199221420052) (lf 778273) (lf 778273)) (node (lf 8043483056850111528976) (lf 1126015363751788626) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 12416524425) (lf 801729254290505748) (lf 12416524425) (lf 12416524425)) (node (lf 114362699776136) (lf 9530359820) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007157) (lf 9002893898167406329882) (lf 2007157) (lf 2007157)) (lf 9371765728147973521432)) (node (node (lf 11879686289) (lf 909824986230177825) (lf 11879686289) (lf 11879686289)) (node (lf 119861130461395) (lf 945866977925742604) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067180221) (lf 1098968476817358884) (lf 139105067180221) (lf 139105067180221)) (lf 9298140883638609985564))) (node (node (node (lf 46732801155093) (lf 9371846809433940754486) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924949035) (lf 90169484050468) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855819) (lf 945863683417456708) (lf 138003407855819) (lf 138003407855819)) (node (lf 3391835) (lf 1062947375977168946) (lf 3391835) (lf 3391835))) (node (node (lf 990895282853224602) (lf 81372987531284) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325167) (lf 1098976174741028914) (lf 17114325167) (lf 17114325167)) (node (lf 2105561) (lf 9224173758960495902740) (lf 2105561) (lf 2105561)) (lf 9371765723749927010320)) (node (node (lf 59926403964965) (lf 882790198017556506) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162635) (lf 1125981278890524684) (lf 59928820162635) (lf 59928820162635)) (node (lf 138554908508340) (lf 1125984577426096154) (lf 138554908508340) (lf 138554908508340)) (lf 7822131141761518780444)) (node (node (lf 1482805) (lf 141300398358596) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 7919697932) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056895) (lf 9002812842170206535722) (lf 1056895) (lf 1056895)) (lf 9297996769550045495326))) (node (node (node (lf 12282224793) (lf 9298086856935755857978) (lf 12282224793) (lf 12282224793)) (node (lf 138001528610987) (lf 882786899952435220) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 115458251341906) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9002956971651933814852) (lf 3449251) (lf 3449251))) (node (node (lf 270365) (lf 97867339808780) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 111059802177610) (lf 1548465) (lf 1548465)) (node (lf 68726792233005) (lf 1098959680858652692) (lf 68726792233005) (lf 68726792233005)) (lf 6862891440528599253016)) (node (node (lf 1062946280693907620) (lf 882795697723179044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062970472298815690) (lf 90166933094412) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 113643749955257345633878072) (lf 765702104525652004) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8855211860285916020764)) (node (node (lf 134702322573461) (lf 111059332415562) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834291348) (lf 909808498119360532) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3490065) (lf 909820591136653354) (lf 3490065) (lf 3490065)) (lf 9371846801737359360040)))) (node (node (node (node (lf 110512261177481) (lf 9372026947921477763116) (lf 110512261177481) (lf 110512261177481)) (node (lf 1499315) (lf 1126029657402867745) (lf 1499315) (lf 1499315)) (node (lf 14564384921) (lf 801730903155294244) (lf 14564384921) (lf 14564384921)) (node (lf 3457325) (lf 1098971775486558250) (lf 3457325) (lf 3457325))) (node (node (lf 32437673631771) (lf 8855365009061525962828) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 1125984578365767706) (lf 8389107741) (lf 8389107741)) (node (lf 14967070935) (lf 6272631656766815633428) (lf 14967070935) (lf 14967070935)) (node (lf 7379382255796850196496) (lf 1062960570653573194) (lf 7379382255796850196496) (lf 7379382255796850196496))) (node (node (lf 1499305) (lf 141300801323082) (lf 1499305) (lf 1499305)) (node (lf 647241) (lf 1126034056389017716) (lf 647241) (lf 647241)) (node (lf 69276682272814) (lf 7748434236359582302234) (lf 69276682272814) (lf 69276682272814)) (lf 9150296712871999160344)) (node (node (lf 3288719377) (lf 1157540564364312618) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 1062947375842476044) (lf 16174948557) (lf 16174948557)) (node (lf 2072701) (lf 909817292064899108) (lf 2072701) (lf 2072701)) (lf 9371846795140289593372))) (node (node (node (lf 113261375897743) (lf 9372080992216517935150) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416622745) (lf 97865662087180) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357895706) (lf 93468018786346) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 909824989183164466) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 9150666042126304673878) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 93467616018474) (lf 4228309023) (lf 4228309023)) (node (lf 663585) (lf 8707628896098669903892) (lf 663585) (lf 663585)) (node (lf 6420178585559972954128) (lf 137447141654632) (lf 6420178585559972954128) (lf 6420178585559972954128))) (node (node (lf 31888924573739) (lf 1157540562887917588) (lf 31888924573739) (lf 31888924573739)) (node (lf 1663051) (lf 693635708220506124) (lf 1663051) (lf 1663051)) (node (lf 68727329169461) (lf 909811794104107034) (lf 68727329169461) (lf 68727329169461)) (lf 7896044216647034552344)) (node (node (lf 16174686353) (lf 1157540564901183538) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1098989367538040844) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345000124) (lf 1062939679932645412) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 8043537107742221467678))) (node (node (node (lf 46182978224149) (lf 9150666024534118629430) (lf 46182978224149) (lf 46182978224149)) (node (lf 94905178124558541550665754) (lf 111060204978250) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 1098986070748332100) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490145) (lf 1098976173398802482) (lf 3490145) (lf 3490145))) (node (node (lf 10551960982613844549658) (lf 93467615510561) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 499761) (lf 945863683014803524) (lf 499761) (lf 499761)) (node (lf 9445732885817342951584) (lf 9224254823753788719124) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 7896107262643771342864)) (node (node (lf 59927477723149) (lf 141297579786266) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 882790193923571724) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528440148023) (lf 84670315085850) (lf 66528440148023) (lf 66528440148023)) (lf 9150296715071022415900)) (node (node (lf 64324987412501) (lf 141300398407748) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 129750291808268) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105599) (lf 7748515309948968140842) (lf 2105599) (lf 2105599)) (lf 8855419026968287068190))) (node (node (node (lf 12215107736) (lf 9298140900131284402234) (lf 12215107736) (lf 12215107736)) (node (lf 138001260109979) (lf 1062930885047582740) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853197) (lf 9530425448) (lf 14832853197) (lf 14832853197)) (node (lf 3375485) (lf 1062957271581818948) (lf 3375485) (lf 3375485))) (node (node (lf 1319069) (lf 17247830028) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 115457848623186) (lf 1515681) (lf 1515681)) (node (lf 139104396091597) (lf 6567779565245240213530) (lf 139104396091597) (lf 139104396091597)) (lf 8043483061248158040088)) (node (node (lf 1433647) (lf 141298250874916) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 90167872618508) (lf 7449731147) (lf 7449731147)) (node (lf 2056315) (lf 7748434241857140441124) (lf 2056315) (lf 2056315)) (lf 7895990175650529263644)) (node (node (lf 134702859460757) (lf 1062964968028782625) (lf 134702859460757) (lf 134702859460757)) (node (lf 7986667603) (lf 81373390815252) (lf 7986667603) (lf 7986667603)) (node (lf 3424537) (lf 945849387618811946) (lf 3424537) (lf 3424537)) (lf 9150548923247225389096))))))
set_option maxRecDepth 524288 in
private def p24889 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ac3f98617035204ba42dc5df0bc6218c2f0886510b614e442e80091e8e241a42ec5e10bbe219442d85e510c21b5c42b831709b6134442e84f1061a276a7a3c5e30bc21542473c4db09ae0cea36bc3170bbe178c43185e510c2178443284db09ae0c1418086d709c61fcc7a388e7067a04e427984f11016216408883151082156429d88e89e8f177c2f288610bc6218c36b84e300321fca4f4c0470be6209e2f485ff01191b5e18b85df0bca21842f0886509b613444f484f110b23d1c36b882706f13d1e2ef85e510c2178443284f310160c5c2f18863060a0bec118822d0fe6210476fc11102f91b5e2ef85e310c6216c2f088650a721b5c2a888e88daf177c2f1886310b610442f088650a7217542bb86790bd6185c2f2886113d213cc4058317060a0bec36b817d020a283c097855902221fca4f4c317141521761bc88588daf06a40d587f3003e1b5a413c3170bbe179443085e110ca0c542f6c85909e2282a18bc5df0bc6218c2f285e109ae13442838827062e104420a841710b6215c39b831507da0fbc0358552862f209c2f285e10a0e13bc2ef85e310c621942ea84d709a2132476f8051062e14dc29c853b10b621041f6806b00e20dbc39b878b01f211ec14f85ed0bce181c34080c50b5a0274230885d086e10e44f445ed8bbe178c431823301f217f40454317862e13bc2ef85e310c6179443085e110ca175426d8307060a17b43c5847b053e3d1c2d782e3046208cc34087f30e6e179c333852b07220e5442b86d70042013a2f6cedf00a20c5c27785df0bc6218c2ea8f490aee19cc33d85e70bda1a043018f4d0e6e3d4607c808e9e9f06ac1ca852a9e9b17842ef88650baa019c032885b108211d47a5c2990b5d3d26119822d0e6e01944204edf904e177c268830705f63d2476f831709de177c2f188630bca21842f088650baa135c183830108f60a7c2d78f470d020b8c11882330bce1fcc39b8667013614ac010839110ad3d262ef85e310c6178443284d709a214dc29c83f110b53d1e14f847b0aee16bc79fc67313af1a0c34048278bca178418b84ef0bbe178c431886110ca1754268830705f6209c3f982310352275c0288f3f1e8e15dc33986750bce17a434086690a5612e42d7829f1dbd3d1e4eb80510bbe178c43184d7060e0c0420a841710ae1cdc00b809a9e7f275c02885e50bc214240a983170bbe178c431886506020bec29b853b1082081410581d51dca09240a189a293af17542f085df10ca178c43183170752209c3f982311e7e275a7a1c6690bd218540974f3f8a72104423a8577079a3c7c33949d78bca17842838355062e177c42d894107be259e18989d6904f17942f0850902a60c5c2f18125104e154c0eb811112cd209e2ef85e310c63cfc42b84150bca21841c885e10a120c5c432830105f63d0c4208f0f0222082c0ea8051141e14e442d806b104e1cda4b3c10912fd209e2f085df0bc6218c11980f90bca1424088831709de21842ea808f0bfe17a4334852b0342209c4b34f438bbe178c43185e1062e219429d8a0e9e7f177c2f285e10a0e3d0c18b85e310c62194507853b1e7e21027a1c5e30bc2136c26b8f429e8b141c7a1c5511e830c5419a4f3f8bca178418283010a1204444e5c01902710c5e2ef85e510c2178c43184e110ae17842838317139518a63148f3d8cee1a12302c5ef0c093b7e06c878a9397177c2f188630bca2184270885709c61fcc26d84d700320cf24c4c0a30b0a25aa4b3c5e10bca0c1417d81730a11241e2ef82fb09a20c1c06c878b128a241c76f8f3c920f177c268830706020bec4838f3f128a03643c58edf1312082c4e54907920e177c268830705f6259c06b878b0182251479fc00111d1209e0a38826939721040ed89cb04f6073276fc5df09ae0c1c1808edf0006216c04d80550e6d3cf64d489070bbe0c1417d898902e605544054f3b84fe075279cc37f14593cde07280b69e6b134418382fb077602dc03780d89e6707840874f318bca17842834f2f8bbe12b426f477b9e5e0a54148877a9e5f1db414e879a9267189c0f248fd81fe0a94163830891f723ec47e83088a6b179429a4931926624c41844f2d8c6a0ba2795c5230a393ca61a483768d1b1a341744f27822204e2792c5ef0cc53c8e2f486748c371a0c30d4f2181fe123406b4f1f8d06194232fc5ed0cbe1302346c6330d1e1a3278ec6830c4d25e60f282e90c4e1a0c31a497792f225dc1844f1b84b2372a78cc2731e2f086c0ea4f158e4214ec38f4f13836a0aa408881729e2319dc3144f0f82220aa41014f0d855206d41844f0b862a0cf2784c48b0b853c1e16382829e0b0b24144462d8d1e18b2781c27d02a13c0634186069dff0ba4335866d0c713bf62ec85dd09f13bee1ef83ba9df3130432a868f0cb13bde26d84d1000a0de277ac30505f6002c0be48bf8bca178c45f48eb8656278c00288ea90bf17942f184e509ce217a45fc4e509ce22fa779c1dd021d3bc61aa83129ddf17942f08ee29ddb0f041d74ee58bca17847724eeb818202a2774c1d7038d3b9e1ff83b09dcb05ac2844ee386de141a770c35d06893b7e26b84d1000e002c1fb4edd8182018276dc3dd0aa13b660ee81c69daf077c0e3483d8ac220f276ac5e30bc207d42a94ed386b20d12768c0c1005d3b3e1bf83469d9b0e440d484e50a51) (q (ReplayFast.packedGroup 6 0xafe001808b0bce181c2f085df0bca232423d80f70bc6231c26d8307060a013c37483170a6e14ec42483df0192009440f81110dca177c2f284db060a0c1c02786e90bc2232423d80f70116179c30383170a6e0f7c06480270c8a0afc45c84d71e150f7e2f285df057e22e426d8305060e013c37484d709a201441ef83eb07ed0c5e2f285df0116179c15f88b909b60c14183804f0dd21a0430385e111920a7c23d85d509ae16ac2d784ef062e0f7c19e83eb862a191401388d287bf177c2f283070602135c028809b0e96014c42484db060a013c37486e511a60444012881e862f15fc2ef85e509b60c14183804f0dd21784464829f08f603dc26884c901920314013809d0c8a0de446d83eb07be118c503843711890afe2ef85e509b60c14183804f0dd21a0432886070bc2232414f847b01ee178c46385d509a214e420885af09de0afc06483cf004e0c2c1bc8644857f17942ef84d7060e0c04028805501361d2a045c5df0bca03dc2f188c70bfa022c3a5841704660232045c5df0bc6179446382bf1182183c07b808b05b6089c0d280770fce1264071408b8bbe17940458849057e230403485df0bca175433985e3118e103426b830706020bec04d8003111a082c29b8576857f177c2f2808b109218d42f088c9053e03dc2f188c70baa136c183830500f201ec3f381a5044e0afc17483170122013c37481a70346200c32c881e862f177c2f2860f01ee178c46384d7060e0c0404d83170dd221bc4a088ff0182037218bc5e50bbe069c00a88028117183c2fe85df0bca03dc2f188c701161d2c18b84b5081a230403c807b0fce069415f80e2862f177c2f285e3118e17f4045874b045a1784464853b0ce6175426b8307060215dc18b8051111a026a437c01b003a1e2a18bc5df0bc61794463822d0bc2232429d85d50ce615dc2fe808b0e96075c43783171289223600b80150f1521be2ef85e30bca231c1828301012221bc3c58007027121be26d84d700120cf2045c22d01ee105c029808a90c719b430b473781f21cda430c5e30bc23b6a31bc2e9011a18dc2ffc6770bfd217631b82e890b703e4047804710b317fc33b85f290af22e403888488c571a3c31548478656278c1ff89d49083139447240c9853e032240bc53b1e951e96195830e8f1717942ef878b09c21e923c5c5e50bbe1e2c44c4659860a0c0479345f5901619622f5c5eb0be9202e347860c8ff33cf43294737811e1cdc06446298c52078a3fbc3210621189e50083ff143913d62f285e10bbe189c27a88c88f4b139c401478b89c61fda3a2c4e111c913d627a88208c4f17942ef86268dcb17942f185df118e200c44c84e711c9189e27884f7103d17e629d829903c615dc31386830ce517be2f785f88c8b1914798830505f605f43228f310bbe178c45485e11156179445383050602205c2798a0b09c2138c44689cb0ff1191608285e30bbe22a42f088ab0bca229c26d84d709a20c1c17d878b09c2138c44687f910161b9432280fb10820444423829910ae03643d2833b045a00843a2841700a6023c0f28f1d0bf9215e2f185df115208b42f088ab0532179445384e30ff21384446805103ca189c2f385fd11ce00843a28417011d21062ef85e311521794453878b09c2223427187f910161b9479885e11156134418382fb102e13cc48180250f4a001c06c46458bbe178c45485e5114e1e2c270888d09c61fe440586e51e62178445584d1060e0bec29d8539108e228c08888170c8a1e9403880d89017136c1838305003e013a3f9c5f300891e2e17d8f31060a177c2f288a70bc222ac50584f3102e05e42f188a90f16283c29d85a1142a17842ef8597049209f40e389c28f17177c2f088ab0bc63b544e185530aa2075c1df878b13fa0f744b3478b8bc2177c0e383af049216142cb8a148e6f181c34185fc8cd717ac33546d790de16144524649860a0bec08b817c8c8b13cc01289028bdb238c19588e48bd315dc19986790cda191218bc5e30bc2154a0d2c5e50bc617842ef85d509ae1344432886110c61b5c42b8391082a138442d878b10ba1cdc07c8233062e202c0d284f30a5619a42f485ff0c86023c3f98332862f177c2f288610bc6218c36b885709c20c5c2f088650c9217b23f9c30b00a20fda324c5df0bc6218c2f0886510b214ec420885d0e6e08cc2f288610dae215c270841507220c5c26d84d1060a0bec1bc817d0616041408883330fe619240d4812f0c3317bc30c48598bbe178c431885d0e6e08cc3c585e510c21b5c42b84e1082a0e4418b85e110ca175426d84d1143615dc278867910b217ac322833306160de242ec85b0bbe179443085e310c61b5c42b84e1082a0c5c2f088650baa0c1417d885d13b6241c028806b10820a6411685770ce605f42f381051265241e3c5890713b721743c5885b062e177c2f188630bc2219426b84d10a7621040358ef507ed21762ef85e510c2178c43186d710ae138418b85e110ca202c2798a0a8f17177c2f288610bc6218c36b885709c20c5c2f0886509b6134450584f110b20de429b885b07d6177c2f288610bc6218c36b885709c225042f08865062e282c278885909e6202c26b84d1060e0c1418082fb02fa03643c5885d0e6e3bdc04d485d820a177c2f288610bc6218c36b885709c210542ea823300a615dc42086790222) (ReplayFast.packedGroup 6 0x148c2708551124a223c7a085068e97177c1bf88308dd728bc504886113c51ba612481448c8b136c26b83350c1f001419d451d81ca02f218bc4d109920bec179828908ca0c5c28e89af1336253c21c89a7133617842ef84db09920e141bf87b91162160c457451d89a2132423282fb05e60a242f0851d13f6257412d89eb0c1e1d3400c460f93e2047437484b48a3b17942f0874b0c8a0514375825b12c60dfc307851c8c8b17942f0864514461d2e2848153028119165168f390a3a148c50a4317862e26bc4cd894f0872269c1ef8346862f05fc17d82f3051217942f0874b0c8a141c1aa8f21062d1d2e26884c908ca27ec4ae89f104b60f7c3b187b88c8b1344264846505f60bcc14484db0f0219143c1874b07be0e143dc474b8bca178450c874b101e21ec279887e8f7317842ef887110f2160443b47838bca1bac09e825b12c61d8c307837f103119163c08a2d0ec63ce4322478185f60c140bc40198bbe006441d8585105d1d8e26d84c907090e1e26d84c9070d1d36414858110590c5e19f84d1099211941a283430e960c5c1efc5170a2a022a18bc5e507be144441587810b0e0c5a3a5c965087228b23a2c21f03a91bae4b2825b14591ba62e389f88c8b242c2f285e109b61344284837714460d7432246e586fe0d0a36ac4390689191632285e50bc2227c288881509e6228235cc56d13511a0603782af0be919d62ee81a909ca14aa328c4d9099a0aac06c4647836e0132321c4a30ba51906412883d106d0ce610e81d5059601fa19bc33709aa0ce230bc2b30b81183600080d28a5317742944603874a0132293c1a10a4d17de2a784870b7d17d607f80d88ae70c240f381728ae30a7c2d64415901619fa1b4c41b094e0e6426f433d861a0e341b44333898217d407142db8bb211d429f85ae803f0f841dd401985f60c0426884d7060e177c2f0801f00320cf419983f705b622ec06c87bd00b2212c001820a8667177c2f083330e9a024419e4333867a0ccc00082db867a006400f894500060b6a199c019003e17842ef830709ae134417d805107ee0cca19ec4db09ae006419e85df0bc20c1c26b8301113a10543a6809b000e194220ac5e10bbe178c465841509b60c14183804f0dd603ec11988270bbe178426d8305060e013c375808b072a06ac07d87f2866722ec02a80d90f7900662f085df0bc6232c04584db09ae0ccc27084e3113a201c00c833a8667002400583328a7b06440a84333803e283c4bf85e10bbe0c0417d833287fb24a4491856d125508c6118812e8667250410581e110950b6e00f85e10bbe178c46584d709a20c0417d820b07ee212c29e88ba81bf1164202408f8cde023633085f6808f03e4046401f85f61a04268830701b2177c2f084db09ae007c023833d0bda2272023c01f0bbe17842f188cb0116136c26b804709c20cd444e40478bc2177c2f188cb008e105c11986e50f79011e00f84db09ae0cd42ef85e10d72212c29b85e31196022c2ea889d0722138420a8047100e06a411885770cea19e433b866d0cd2185c295812f09de1924410815d11fd011e2ef85e1002a1d3200fc5df0bc21ef407b86810a6e178c465808b0baa0c2c430801f113a0e442708415128227f404785e906660b6c1718227046208cc32086470c862194403874d0d1e198433b801b0c1a19ec2f986eb00f601dc2b8804711861fa406083fd01bd023e04585e10bbe178c3a288ca803f177c2f087bd09b6135c19d85e10bbe178c465801f046208cc40380210e99007e43086810a6e17842ef85e31196022c2ea85730e9a105c37484e3100e007c37581ab072a023c2ba860311560c5445d80550daa24fa301c0f7004e27a2047c08b072a06ac2f085df0bc6232c20b80f70cea19ec33b86610be6180c023808f004e0154455831511751ba62f085df0bc6232c2b9874d082e1b9607b85370baa15dc33d86610c0602322b9c86101ee14dc2f085df0bc6232c04585d5003a0084375880703560e5427189fd0daa15cc33a85510cee0c542f988ab004e011a36ac5e10bbe135c26483ff080a230a2f4c39109c210542f446b98bc617840eb85528d0317842f186598aa601cc2a84651811617842ef84db09ae0c1418081390676201c420889c8c17064401f40c988f603242d786890cc2182a31ac3b11411104620887b90f3a02943b1441188221f6405088808c1f2594291895e8c0f23fc4af80c11281179e2f3860704b2096c4c94607935e09544e845e7929e25ac12b895289eb3bfc29544b58116178c2ef888909c61fd2208c0a3013e1f921efc5df07be1e0a206c25b02850f7e2f085df107e20ec4c4882e862f028c4b542bf857e1ae401586d4857f009c014877c81170bec26883070bbe179404587bb01b2000415f85df0bca022c3dd82fb09a20c1c06c85e30bc201b40378558857f23a417d84d1060e177c2f2808b0f7603642f088c90bc6231c29c853b10ad022e2f085df0bca232414f847b0bc6231c2ea830105f6022c2f38681057e0c5c27788170b5e212429b8539041601cc45c4317862e0f7c77b88d287bf0f7c2ef85e505f60c1415f817d103e136c183802502b60574374896f009a0fae0c8814c87bf177c2f282fb060a0afc0be881f09b60c5c1838903004a1ba477b804e862f0afc2f285df060a0bec3228f3102fa207c27a802b1205))) (q (ReplayFast.packedGroup 6 0x1654215820d0d7207244e189bf07fe068206fc4c90032135c2028191029a0c141808123022604e400a808281b303644e689471dae28ba06cc0d909ae132420285e50bc6157c0d086270ab6148c44a408b860a0bec777817c80e7006426d84c905f60bcc039808b0322054414383fd01ca1d2c06f838487fb01cc17d82f30032022c0c88151050e135c264840501ca0e1e0408387007104760ed810e811701cc00c85e50bc61784496891d124e248c49585c70116148c49285091dca054c48b810f03ae07742a9892880e700642f285e30bc201cc4968927124624ac2e3808b0a4624942848ee502a6245c08781d70aa607441fe820d0ac901ce00c84db099206440a685e7070a01cc1a48f31043e19240e8407389b6132400c819102a209ec2f38385023a05340a9864509a20bec1dd8351077e0c641aa8f21043e0de40e88ee503ae01cc3a686250f061e0418989e28f070c4c4f347818b8e1e0408785df060a0c0417d82f312ee23d4498832b01821e7a3c0c31312b11d3618989de823b006426884c9023a118c375c27b065b054409081d4823b135c26484050bbe136c196892d124e0e244958921023a171c1ff88bc865b00640c8832c8dd310ac1d846258bca178428383551dde259a311c5e50bc20c1c26d84d109920c1417d8385007a013c0be800506ea141a2eac5c70b1d158621c83468a4f10ac2c744b5816a09240e44387860e136c182838687bf10dc1d8411d885610cc1a9891e803317842ef80190b2a10ac08e89ad07be3b9c4cf43df8bbe17844d385950856115c767899a862f05540a1411d80320f7c2ea84d70992189420285e30c8a188c374832d024204742af83170ac2149a196c21f096906862af832d0a2617940d044b58bc6178426b84d1060a0c0417d81d10246045425a46e98bbe17842ca842b01b1188e2ef85e10b2e1654215827f0c4a1ae432284c909a211842f2830505f6284431183490a0e23ac50e8523112e222c27b81791025188e2ef85e10b2e092431146b9944a3b9c5014641843e021a312c5df0bc2165c2ca824909b6132422b83850c47179c303c17f0289179e1828301007a087c0e88123022a004409c45d58bbe17842ca842b027f24ac49385d5123e115c09f45d58bbe17842e4c5950b4710ac76743df8bbe178400c85950856165c26d84d709920bec179828308ba02cc22d8385080a1d34495813f9dce248206ccee713f9006609f8019134e26bc2f285e30bc2177c26d84d7060a0bec4d685c70116268c29189a50a0e14241b78997066a05cc195855f0222226c2a986b88033006410f80d883431ff445f889081b3068400c813f03a20f7c06c81a48abf178c2ef808b0f161ba4272889a8a4f15743ff88bf1125036618384d709a2132417d840508b2039403f80b700d2036225ac139000200141f7855104150f7e0d0813f0bbe136c26b84c9060a0bcc4968927032e24ac1c485c706a61164490840507fe19041ef88ac865b17942f187bc81bf116479a401985f60bcc14281a1027e177c29380190242037c493892b123a157c2e38257105d037e26b84c901bd006609f81a105f60bcc142852709ae132425a85a3065a0c141798197003224aa2d1c13f03420bec17982850a4e12d426b84c9065a157e26d84c90712247412b8782896b135c2648927065b0cb425a452789ae132449680df865a101406f44b5880a0696072808681bf0c1c26882fb0349006626b84c90b8e190406f8018865b116428e41a581ca02d4040806301b1068617d82f305121d142f381450f72179c30382fb05e60a2409f81a1065a069408f84b50b8e07244e6432d8f060f7c2f285e109b6135c26884c9065a171c28988850b0221ec23188eb06920ea44338507066a287418585a10dd50cb62f185df09b6135c04588890a46138443583351dde28742af83248343179c4e487811392289446885e70f72181c17d82f305121f9c2e487bb0342061c31286230c7e19b433886390c8a06842e485e30bc217543f5820f0aba0ba444388690b460cb429347eb90a2138442647e78bc6177c045888909c2191443547b98c0e0bec1798289027e28b43a287b88f7b20dc3f584e310691ee651982fb05e60a242f389d10f721eec28981448f7717942f188830aba07223dcc5e50bc617842ef84db09ae022c444852309c2288c43587b90a0d06962f281a50a26213a3dcc36f06691e0e1ef85e50bbe21cc28988788c0f0bec1798289142a257c12d86068f0308340e446078bbe284450685c7060e1344472860d0002181c3ce474d860e136c182808100760e1e007804e862f17942f1831710be214c2718854862f17942f187ef0fe213843f6413f8bca178c2f085df09b6135c09f89af1336269c3b189a3135a0dfc2e3808b1166148c270856d134a223c7a289a8827f0c5c2f285e1070e247c4fd89f10ec627ac4fc85c70116148c4f7850902a61d343a58121027e092412b81d513791ba62f185df0f1620121c3c317070e1d8c3a6878102421e0c37481d48a3f171c28f478385f60bcc14280e509a20bec05a807f00c617d23c0c7630e9519062f185df0c811d360bf874a8c8319043a6855d0ab6208a3a6c5df0bc619040d2855f10711d2e072803e870f17942f185e10bbe136c26b830505e624b41c389271256065c2e3808b0e960f7c459892307fa) (q (ReplayFast.packedGroup 6 0x1d3c3e180a30f812136140814e8cf319ac33c484b828613dc2c6484982ae042a423c87f013e1eda422c21f00fd21061e08310907f1394085483d88b20d423ecc5810fb120ee1fc83248ab7156c19248398b8e158a41bc1e1021920d60aa8f32906308340eb81d0905f054c087482d8ada158a2fcc35b068508b611685f89057004c027482993ae180a413c43307612096140815086930d2422f482382aa042a410c2570391207e11d857c90330a9406b42d585aa03c240bc0210486026a40ac52309f5204e22d83ba901f00fc01d88078362013a3fec64d0ffa0424372800306ba0d64520480582a6050a401c07f0fff107c04d47fd801604223fac9d71e591fce1ac86668fe30efc3f7c42b07751fb60ad81428c9b0424326800314951fae1df83b88f77116c1de479f855206b4184478b8a9e166a2a1c56d0a851e0e20280808d1b0d741ac8b968c6307b429245e980fe107c20245cb9e4615da2e2c3bf0c89089e34685ca830f07d40e8402d82b600b2084c1870dca042411387828213061c08486e4856f0f741dd410986ba061c1138b7706fe04240c3834708560eec1ee83d709de148c28c85c50f761e2a084c227030e04241bf834306ba2dd2113c187056e055c0a0863106b2050c12484ef06fe0d1c21583bb077a16742cd83f90b8a12a42e084870d7214642b1856905d6089c2e185370bd11e2e1dd83bd0b3616741eb83dd0b8612a43c542b7830e055c0a0863106ba050c124810906fe0d1c215859b0b3e13e42918bc4830f061c3268b7a85330efc1dd418782ae15fc14c814302823bf415b879f1cfa27740c3479f8c9a1e7a3f3c4a90b811ef62cd859705a6177a3ddc595054e170a31fc32b0c7d061e087810b04520a3c093830504f6061a3dcc2551dad199e1a2842b07760efc18943db87b60eea14cc359068a13f427d830f0626043c085846b053214fc333479f800a292a0cec443089a137a0c3c10b033a061a3c5c2eb0b811d361ee83b88ceb0dfc34741098cea1b9408446758cea1d343c1c35906ba2dc23a6c1090dca04241ff874c89d7148c27547819a6e0f146484763873a0e123a6c355075a0efc18d83270d730dfc19246318686145427d46118c2218c2347c3590685199e2e685ab13ae199a341c157021d19de2b685448ce7039401c452584ce074a216c4350689097e136825e86af077c0e2425f84f20c22125c48f056617d20e7c67313ae16aa084c6770212073c0ad8b7a839f04241ff86351a120ec4216842f0856260c4c281430282092415b8307041a16742cd8f3b0b8a167c6c1856309fa13e4125820f0ade0d5c29283ec821315fc0ab8efd02860504124817f07fe18d4183820d0246049408481d70386097c0e789c68cef36d433ac15702860504124817f07fe042c092863d8c7a048a336c35907860c4a31cc143021e092431c466383b60712330c3c5075919761e183ac8cb707740e2465984921d1232bc21f1e7519561e083ac8c9b056c1ae864d02860d142cf82490856166a329c359062519360ad835d09f9192e1ff86348c9309fc0e94647878a19161ff83ac8c870d741a1463f86b20c3a31ec20d060d097e15e8223051e097c3168305024e042a31dc1d7021d18e60eb81d28c6b10d41d84573855215ca064c0f7019117e62ec85f88bd3176c2f4433d88e60cf22b8c5d90ae118ce2ed88168c4f08f478645778bb615da063c0f7018d031607b80c48b97175c2e545758bb615d2021c0fb008514ae2ee852a8b5717642d545af8bb216ba2d4c5d90b5116b62ec85ac8c23198430846258cda193230fc66d0c3d188e33b86528c431a0c32b46178d06192a30ac68f0ca9130633184c08c1b197426046038cb61302174c63b05d117de31c82e881c303d407040dd81ea0372022c0fb0089038e07a80e287230e4433a45ed81fe18322efc5df0c8517862f085f68bcf178430b45e58206191a2f1c1030c050b6e14c82da8ba717747a745d18bc23c222e7c23d1e1d013e081804e81ab03fc06a404d82060132069c0ff01a5034607f80d081af03fc06b45338bca14ca298c5e50a6114be2f2852e8b9b1774766409b8202026a2e1c5e10b8517062ef85d28afb178c2be457b8bc615ea2bcc5e30af103c607e80f08b7f177c2e845bd8bbe173a2ddc5df0b99157e2f085c089b717842df44d78bc216f2268c5e10b7513261578f2087fb19dc30a43f18b3e166a1f6c2e909823c9431e438787fe0c1e2b483b10b8a10ac2ce43058c660ba2180c2e90c7e18f217dc0e500750bce219834684f71a3c310420387f20ec20d0c435068d04fe09c80110071037e0c8874a81b311641a9408b84f60752039c157028500662f085df00e61654215813f0bbe1784039859500320c1c26d83050322053404584570ec6188c01e8003009d022e3228019032205342ef85e100e61654215859704fa09242f180df023e022c7728117000e000c00585530bda036435c408b8992006403985df0bc2165c14084d10b2a11843228191029a10ac13e85e309ae0c0417d8203040206842a98a11139a28244a3898b145e18d41f881db078a022c42388448407037c180801900e6177c2f0859704fa064426b84c9080a0e1c03b82810bc60c1c26882fb0cb2002410183ed01ae01d20d0c01900e6177c2f0859704fa064432284d70992101406f811f0492) (ReplayFast.packedGroup 6 0x3cc07e80ff04621d44238825d02c6104424a84c10466040c3618993045718142f7822a84bb03f411884dd0606177412e428f872a097629a87d284630be4269816307e203fc08880a113121e5c0b185d70b3207d65108a290a46284a0d3c39510b1044608884dd0606069c4cb41cf839e15da0d3c111133e21f408186db03560e5408087410206216436d411181fa21fc0fa809f0222105c12e411181fa07d404f81030d9a21fc17f82f902221efc0d3822f13121f7c1ca899f0fc2138c147885b0086014402985f30f8e3c8c1fe8577046214dc082820a851f08bc0d380fd01fe0be4181802501821d3c7a8817d0c0204144318230822303f40fa809f10fe0444119825d933e1f82088c0fd01fe0444113c2bb02eb10440b1c4cb05e21702088c1f5013e040c07e86cd09ba0c0c08881ab0a6a1f7a088c1f5013e089c07e82930bae136407983010d1609743e381110fc2058c29b854b12fe16ac3f1411183ea027c07e825d0f8e21fc0798227052621742ff89890fbe0c1431683010d160be426981110b86153c0ba87dc84bb03cc0fa809f044e0a4c42e85ff10fe014c7a8417580aa3d42088c1f50526027c2eb80fd01fe0be4181897f0fc615c42d5853b09e614dc3e3874f0b9e04440e0817502760972115cf510182010a113c0fd0bba26243ef41f590fe040c07e80f301fe0be426981010eb61adc15c82270f6e170c0fa854b0a921e1c03a87ab051e08ac02b8413119e26243d981ab122e3d420fac4d305f203fc11387b70b8603f43ad82b910fe137418187b50a6a1ecc1748291051e09343ba878709361d9c27189c103ea05f224dc2f906063b7a174c0ff02061adc1ca81ab0466176c07982e9011a03fc08180450d6d0fc62ce855e844f03f407f875b057221fc14a899f0f6a08cc20b83f10bb203fc08186b701fa1d6c2eb84cb01e6137418182f1144216fc208849b0b4a14d43d981ab0a46089a2d2c0fd01fe1d6c24d85d902061adc07989890f6606ac1ca830107da19f42d28576933f136417f857c9337166c2df45d789960bc42bf85bf0bad264e08180fd0d8606ac3e9479981fa03fc3ea80a10f311e6e07e80ff0f351bde07e80ff02021bdc050870e93171ed404f87e092ff027c23d87e290ff03f407f81010e36027c37f45d789a60be42bf855f020603f407f84dd060610444bf89770db6175c0d589968baf03fc3ca84d305f215fc2af887f08f60a7c07e87d109360b142eb84dd0606264c4c589978a6a21ea4c5c0f302021d0408186db09b20bfc1ca83ed082e262a4c9c1010e82136417f8233131715f443e498989ba0c0c29a498589ba132c0c8838892ff03f407f85870b06211a4bbc0fd01fe16043cdc79b0fad256e4ad88f106ba25824b7c1ad02f925ae4b38caf0786364a4b3c3c1078a328a4b2c26503a5007607b80fb01ea1abc00e875292c708fc03584230135257e057857b8906035a2a6c2410a9a15ea1f3c1b7009d0f8e1f183e7061125761b7835092b30aa41004953856206b40b9494f86a20e5c1a9494786da20f24a2c5b10b3525061cd8532927f018405181c6926712c42df493183ea155a0c9c19303160a32496c5510482155a495c1d3125308d40ea492783b6249608781c702a609240a74883872e1e7c1de88830775248e1e183ae8c231b4c250835081c30ae4130861101c1248626c810309ba040401180050669247e0ed81c6923b168427e49178bfe2172485c29f0b55241e0e58200806b0e7401a490381ca147447fc0b511fb120c2fa417b83a20a840ea417782ee0bdc0bd452983560e5429448598466105c0238859008923d6267833491d7106c2024575846615d2474c8e903aa239e16580f10806239a474c2d100fa03c4473c4a50779239621b83ae91c705c40b7828c8fcf0b4c3f345e1855a178246dc9d70c25234e250838891a30b6425880f0919712042af48c9873a013a463c133047e0462462c55f0aad230e0a7815102d205940c7828c806b06c401a804c918306cc28448bf89860de22c9c4a30b2616fa449c2cf112522a616b88a8917b0d6c18748bb82d61432255c4ab05a922e621983ae91670a042cd48b1891a17d2457c4890be922b62d0858a87470e8c29948ab82d2053a00dc01b013522a625685c0914f04dc09148a586560c42451c457077922860a882a30299227e0b6826b029d227623f8374913305440a681b505460a3244bc3cb062122560918893858e0542422c0fd02022112448c1910071223e14280b4911b142428582ad0916136a445c39b036614ca444c50d110f1424442c39f0a65220e20c84a70611220602788778362053230dc41d0af9058e122857a818f11ec4eb8f010c3616b4063825b02c521ce25482d30b7d21c60a8814d05461dbe0db817c8da70dbc1a746b38852091c04d40298052009c01586d280531dbc01486b290df106c213808290d300042fa4867885215ea432c45706a11e7e23f84850775006600c879e833b00640ce425f8032097a1b4c01906d115ce00c85728c4f006431344df803223f2184c01909bd0a3600c83088517095c12d8c8e84130a2c175828c840f082417a820690c30ffc192485f8a6614bc0d9885782ce053242ac37b069d211e42387e28f3702843cd485384ae0512428c257038d213e1e283ae8f871e843ed809f10d91f0622d80b68e9f)))) (q (q (ReplayFast.packedGroup 6 0x27c11880a301fa040407f80a50dda08cc08186af0bb6038427784d901e61374050846d08d61d543ab84ff0a0a1d743a7829109ea13847a08752814303841188027011a028c05280a1092a027c07e810101fe1bb411984170bb603cc260860501fa040407f80470dd9028607f810301fa1abc1c783950eaa13fc3ae408d813e176c013823101c213bc08180fd01e603fc37b84170466023429b89450186028423886c309e6104424a80c70726089c0b1865f05be068c34485af0e9e14043cd40c7804e03f407f823101c202344a280c3014213cc208849502061b0c2388537013e1bdc20b85db09de03cc063838f06ce197c1a0867b0ab615d2063c0270462030c05080fd0f92136426e87cb018e0c2c19a416381fa040c36180f30fa6264c11540c781fa03fc11880e1011a251401380c3014213cc20881030d8611c429b809f0dee08cc20b82ff05f20c0c17880c70f9e0c544f289770a0a1d3c01288fa818f01547a883cf1e3e17f2061c0fd01fe08c4070808d128a13cc20880270ea2125c08186b10a6e027c37b8233082e176c27780f30186069c3cb80c705be068c3b685030a021e3c300879a818f03fc07981030d6203f43a88497034e1e5c1628163071e031c2e7878e834f06ac1ca8162818703f407f875104620384046894509e61044162802702061ac437b809f0bb603cc237846d08d60a3c3cd878f0f261e5c282854f03561db43c28297034d02360708231004e0a4c06180a101fe11b43c7846b0f26104c3cb809f0dee13bc08180ff0d620e540d58233082e136426980450be602342ff866f1ea2174c02884e107ee0c543c64293820603fc01382310186028435884130f2e0e540d58497013e1bdc20b85db01e6058a147c0ff08de11b43cd84ff0f1d058e26085ef0089031e08180ff0d6213bc07984b9071e1e3c28184ff0ef61e6c180868b0b59030e26e83030186009c07e80ff0ea211c408186c3013e08c437b82330bb6038427780f302c6104414780c7071e0e541c587cb0fa61f3428184ff11161d3c3cd87c5053616b416187f4818f08c401380fd01fe104414784950ea211c404f86f7082e176c07084ef01e60be4269865f0d1215c4063879a851f0be4269857f09b625da113c393044d08ae1ca822784561302061c5331325027e0138231013e028407e80a3133e1f5204fc0270462267c07e80ff0f3202943af402789b20bfc013857d0ad1009e01380c301fe0b8c08086ff082e011c01380c30bae160407f81030d6e068c3ba80e104621e540d585a50a061e8423c82df09de17f44eb809f0b59069e20b82330c6d030e30b80ff0206009c35b80c30202216437f409f8afe132c17880fd01fe08c42c08027013e1e52061c0ff004e1e5408186b704620c0c1ca838b0b4a25043d3409f8b0616fc20840278462069c1478027018603f407f8226804f040c07e8231034e027c36680e10bba17642d287e309fe1f6c01388cc851f040c07e8231034e027c36680e1099603fc17881a303561d3c2d285011336040c07e8231034e027c36681ab0b4a038407f81a30e9e140c3ed80270a0216042cc828f1211030e11881a710fe19f411881a710fe1b5c06140c78b3a136a061c0f3034e0a4c79680c706021a2c2fb85eb020603f4118809f0d9a038427784cb01fe0bc4061804309660094013874f0f8614142c085ad0afe0ae2063c10301fa08c40d3809f0d9a0a4c07084ef01fe0e3c1ca87c30b4a13fc28185810e9e009406340c38bee0fb42f580c30085069e0808741133e15a408186db082621ec0d581a68db311ec2d746d78466185a33ec4170c2f267c2b446018b5e0e3c41444f583560e5427a45d781fe040c35b8795046203840d181ab0eea14042d245cf89fe25da1b3c38f004e180c30b83668b4b03f407f87b3013e1f7a2b4c2310ad221f22c0c23101fa03fc423456981fa03fc4c5454b82aa043a118c23102c61672118c0fd01fe02e448780fd01fe02e4118853d1299104e26e83030a6508c607e80ff017208c43a2895085d3171c2b4423181fa03fc05c89690462097612b8142846303f407f80b911e203f407f80b902aa252400188dc82230d541a840e181fa03fc05c811112c203844a6823102b623c2118c0fd01fe02e408880e1129a243c0a0810301fa08c20afc46f0b0a10fa070c54b082603f407f80b902220ba44ad82f909a623c42c080250f421e3c070857f0b0a157c3d140e184ba104c07e80ff01720444174895b11e2160401287a1092e1e3c4b0815f027603822c0c0fd01fe02e408889610826040c478815f05d2256c09d825d0db21b8424b80e102060be4269857f0b0a157c371454b81fa03fc05c811112c20ba44ad854b12d2166c2cf84fc8a9703f407f80b902220ba44ad896109fa15fc20980fd01fe02e408882e912b6132c17885bf0dae16042c1886c89e7132c17885be8937075c2ab441385d21374269837687e310cc1a242e986a626140a8425d82c6167408880fd01fe02e426582f112d2097415cc5bf051f0a3c2c285830fc90a3e3ec87d084bb03f407f80b9022225a426982f90abe132c17887e30fae161c2df87e8846305fc01c41f593ae16b2088c4cb05e2170407f81110462029407e80a313121d742eb859d03e908c608180fd09ba0c0c11886c3051e1374181853502221bdc4cf8799082e) (q (ReplayFast.packedGroup 6 0x4c388467981f6180407a80f90d2603cc46e80f70dda224c38784bf097a0b9c1728723125213bc0a786af055e08ec11a82370e3e1c3438389331272123c28084db0e3a14dc271852b0cf215da49cc0f501f208ec11a872111e2160c2a98a30926703e407b80f50dda0abc277870f09760b8416e857f0c5e1c842cc86330af619fc04e87b68c5f03e407b80f50dda0abc27784bf05ce0b8416e848f0a02035c38e809d09c614ac3178260925303e407a860111ba03dc37680fb0d26053c157891780061dba300c60111b9243e2788585143d21de0db88768d5f05440a781b1055e0a32300c0770d5e1802436c3a710d91abe3578163091221a4152814e8c0301ec07d80f5002e003c36586c501f603d436486af000a180424183bb121518063008868921703ec07a848d09061b1c366830d0756274a484c07b01a6120c1db48fb91f6274c49e83cb140923ee47d8939078a278247dc3c10786250a46ec00111ba267447d8935078600144ca49078912034a47dc8dd133a19144d548dd91f623744c78001126a076c001896c91f7083446e81c5131d237600088dc91e303e407a8f150e1902e60e583bd077601c403e80b8915f0aac45748dd926a23740eb867091bb03dc07a81d304922374053894a91bb074c46e88f101661aba478c0f901ee03d41de807b00fa1bb246ec1d312ca02c445783ba87b30f641dd46af81f203dc07d80f50dda003c35744e1846a138223ec5b1128a165c251847d08c1233e6e28d090872367a466c26f031e0542453c4030779220e10d81228187220c061466b842a229c0e8462f8cd618ba2ffc5ff016922e668585c71a11229e10b8895847e01fa441c46308fe0d3a440c2d103a921fe1d3853290fb123c06b487b843e048a436c1bf009905960b281890299219e16781b3051921962ab8551084a09042be4863813601fa1fac3f506a1049e093810c90bb11f420c849f0611216e11a823b0aa51ac61e086b090b30574087484782ae2e3a1c7c38f0bad20fe4a7848d06f101b603688b081931764064482985460a0a40bc5b10b291fde5f7800314a51fa61aa837b06951f961ff87e386fe0eb435c830d06851f863228d848fbf086409147dd914a38323edc5b10a111f661e18311065635c23ebc3ff0cb91f561e18311065636e23e9c2490a791f460c887cf8a7a053412481530f4f072410687a702151f3610c88a68f9707243e4c20d02450aee1e082ba8f8f05ac426454783ae151a3e2c18910ad1f0e0a987bf8b6214323dbc62d04c1017607b80f900b91ed61e188b88f670f0c3d0449b877e126c0e347ab841a1e9e09281228937126c2c647a386b60d123d0c7f707591e6e1bf81a0871f0e3c41247998b62141a3cbc5c70b111e560b68269029d1e4e1aa850c8f1f12a42dd478d8b621e1e4a2859711120bbc2ef478583ae1d462d887508ef710ac7754775879619da16cc2d90b811db62d886e3095a16523a8c5570aa6109c3a847678b721562371c5b10dc625123b0c5b10aad1d7e12c875d886e17523adc24912891d5e0ee89248eab096470b44ed83ae13b42aa475383b60b8a19ac2f109a60be414383348ea310841f7474f8b3e15423a0c3c305751bfe12d85d48def035c03a46e38b2a1b8616685c08917122c1bc46db8aae154436bc2410c35126e2cf849a8ae30d8c0ae85708d6f0a9406846b1879632ea344c45d06a10e3e454845d071d1a061aa88148cfb0d8c40a467b86c6057440a467181ee03e402d466f863e0c3a32fc435068e0c8c31a4637879611a2315c15b1da118660aa83630ae1185e0ae8f328c230d8c189460581a2180615285ff855e053a2eec3c30bb917f61e183c119dd17ee0ed8b52825b173409686190ce117de19585808be70d8c3d245ef83ba076c66145e7878222922eec3c11985176e1e58a7a87170f2c0f0838a8baf11741a945d383b60432276c56b09d9173e6f58d3b04aa38ca2dfc25500e516be0ed86828ad315a41a845a584aa050a2c9c32b1555161e12c8ed68ae315c4187458187860c422bcc4c3099e0e122bac1b1051915c641f84fa8ad30d543d2455b88320fba2a6c32b14c50fde20c83f68a8f04940864545899e0e22281c207041609f449444ff8bbe165a27ac0b1098113ce10681c489c30b1c14644c1854a035225cc591054e136a259c2551db112561bf856088df11bc60081db189d11ee12a814488e31204268446f83ba07845f94469821a0c44273854488cf087c0e8442788fa12141a84417884215e2209c4010771104622b886507eb220c1a943f387ea13341f9438f850216721c5c3130a8e13dc087436784ae01ca19ac463004d0c560ee82e384b2071a16fc35308560eba15dc3af06260ae6215811081930a7c064429786de184214ac18f11290a4e1f38880851f11ec485423382b60502118c47b0ae108ae15788b0844f10842a6421385b224ca0d3c24710cd068e166859282eb109c40b416389121a02070c48f0bcd031e1ce804c818711a42618466814b120426d40a1837a250204fcc7d06fe319a046c2fd05ee241a023c047042618ac2fd4027846203fc07e8175013e08c4013808d014603f408080ff014a1bb4119841702061abc2ed80e109de03cc2c38495057602843b0846f052a16b4344868b0cbe0c041c7839503461d543ae85030e9d028604682bb004e) (ReplayFast.packedGroup 6 0x1cea010c00301ea03e40678021009604ec0c580d7006a1c2206bc2af02e500d607a80f901f61a4c008870700261c44000800501e601940af8185019a0a94155870f017a1c3409e81070e1624bc0b080350e3a1c541d380d70e2e217418e871881af03ec07a80f90d260c341e1871312f6116406b418581f203d407d869300261c440008869116206120c5c0fb01ea03e4067869300960bdc0db8709000a0004009886902be22c4388818589121c4c1868716819f0244067416185ce0b942728f43072104be167857481af0e841ba40cf801e01ec11c8021009603ec07a80cf0d7e035c06682af054a0acc15586bd0d861b04097842303a60014001801507de1aec3dd8107131a095c4b841498256236c2d6412f81ea03ec36086d10d9214fc00180150d76041c2ab898681af0b3c07a80fb0d9603cc2fa88b111fa219c1468489091e1b1c36686cf035a1b241da86d109e20582067c07b009603ec07a80d7019e005c36240cf800a033a06bc2af054a1af409e86c2819f03d407d86cb0bea23f424486c9076e242a010c021019e000407d80f501a20abc00786bc819f008407c80f50e120abc070402180420aac07040218bda035c09780cf001e0082097c48901ae03ec07a807b1212003c36486cb000a005c48586c481af052402580f901f603d4349870d009204bc387813d0e160b3c01a80d70bda122424687170e2603d407c82b30e4213dc16d867f0d0e185431285ed06aa03d407c82b30e421c5425f84bb096e033c241834d0e360d042c2893b08760f0c1b240d781ea03e438a80f31e4215ec06b828d0e260d3438d8489091e08ec1a0855911e227ca0afc8f902aa25d2032c15702b623ca010c4bd09760b9417080fb01ea034406b805100ca019c246848f0d821b2436386d109ee14fc16d86851e22188c0f283cf020e0c3435d80210d8905260a4809102bd05b60aa88ec82bf057c06880d305ee133c026415f82be012c09d80fb01ea1af40b680d105d60bdc15286c3027a065c35f416d812205220b0c50f075627fa0afc149009603ec07a82af09920584363813b09760b9417080fb01ea03442bd80d700a2019403386cd091e1b0436486d10a7e057c36182c705120a0c2bf81c10c5216aa0afc53f097a12ec17282e1096e16142d5867f0d0a1854788862303c60f3c12a830d11de22f40af414981f203ec07a86930292058615785e5099e035a0a4c0fb01ea03e4349804b02761c24097870f027a1c2c16781b1032d04be15280e180020342025c60111ba0b9c16e80f901ee03ec070812f02da1a440e78149006200cc024804b0316209437986fb0026004443986f90dde1c1428b818504f619942e685350e0105260e780f701f203ec300816d0d2204bc07088dd00fa1bf400180130df205840a4839d028d058607b80f901f61a44134876f02c200d40a6416181ee03e40b086f8829301342f281b10291073e070807d01ee03e407d860102da1a4409782d103162344078886d09821c142578701036e1bec28886f10006285c482815d1305062e07b80f90dfa03ec348803307fa1bea0b6c0e105a223740b6818b000214040688031054a05420c5c0e102da03cc46e82d1015a054401881b1009a133c43482f50d5d05b607088dd02da062c0e788dc815f02bc24185ec8a0303c426185ec831702b40a7416d825e038430088dd01f203ec157895f0d4e000c000886912de05f4068822b091e20940dc80ad0d421ab4354890f0d3904be30080f901f6038416888dd025e05440a7816d035a03cc146823b031614044af823500fa00042fa800502c6123c2ac83b711f61a8a280c0310bca133c434418b835a03e407b80fb0d2200c42f1818a825f2374070860101f203dc07d8501025e1a42280c0ad039f0004302412f81c2237409781670c02073c03e84c1006603dc07c86fb09c71bf41fec013063a1be20e7c0e111ba04bc0b38601002603940c5c0f701f21be403e80c702c31bf40a3c31d0df504be46e84ef01c20b4430082e705ca0b8407c80f701e605340c581cf0062051c37884c10f2a138414686f5047608dc38186ef020e058430e83fd025e139c00986f889830b4407884c70099051e01882d1028d073e277860109760b9c17080f901ee03cc07d86910d2e02b415284df09c208ec11b869b0d561a5408381610c3e1a1c319887d0d59062e07c80f701f606c40c58691028f02b4078800109861302070c60111ba03e407d80f50d26073c070887709de03e430080f701ea1bb415288dd01e6137c270823b046e1c3438f87070c5e1c240a3850109ce138c38883a30e39140607c80f50e3e1c3427784bd09760b94280872111e218cc79f85768a0313bc07c80f701ea1bb425f84bd05ce0b94247850101ae1c74412852b09b619a429b85ca8c5f03e407a80fb0d260b9c17282e1020e058430e83fd0e4604ba070c0f90c0203dc07a86ed039e0a9446e862f091e038414080d68c5f03e430080f701ea1bb40e782a50c5e1c4c24688688c5f18040e780f501f203dc37682a501f61a4c31789170e1118be1aa860101ea03e439080fb0d2623740a984f7029a00d41a789ed12020d6c00289d8839f24a433c80fb0c0203d407c869301e6237407b86ed11261c3c25e84bb05ca0b840a786af047608d411b871f0e0e16f42bf862f0e4223c40e7872389ce))) (q (q (ReplayFast.packedGroup 6 0x744d0832b00220c8c072801700fd01e61ad86e48023007430180fb00020c8c00b807f00f200c4008812280f303e407b80fb0d221a7c47a80d2802f03ec07a801700f2003c3624323810e020c00b8015001e1b7c0918323006e1b72301c401012e020a048c09100fd180600288de8bff3cdc28e82a50be9017602e89950bfe002449a45ff8bfe25b402e800b132917fe33881d703b6119c4c7405d91be000402e89348bdb07dc0e8405d878601722f2c3c10c89178e0f984668bbf127c23245dd98b631843fe8c54827b085409e45cd894a0b522e5c0db07f2021a2e1c5ab0ff20f3216dc2a105b50ede25083970315097e2dd84a309520eda0d7c1af05fa0bbc12f4593831a048a2bdc36302b613f22bbc27d06590f561ea84128aeb12bc06c4573817a02dc15288b08a6b116416e452b873a062a294c1550281146e0e587bc815b00e4056803e8a2f1fac18845119026116c426828102c602ea287c363061d140610c818489ef3abc0ee8daa89e333ac0008b0089c717cc52243db888a0f6a270c3e11025137622b83ba89b70d7448e448f854e123c43444b1883612c226cc28704120b240a644d787ae0eea269c50712a6142a265c60f06350d361538184811f14a4047834c853f0f841dc4059853e1b62029c0530e4a0154404405380b2014c395436586ca2d6467e815b1a0d067e0cf80448993129c043434d872a0d32260c3971e5112fe15082c9030912f622e88b2897705940c28275051912de2c2814289630e6419d40ad873a02b2246c0e500fd10fe1958aca8877164c552442384b20954564441f84aa095c6b340f1885602ea025c04b01e11066655815b168110464b58d8b1b5a0f2c65343fd8d62377c1e28cb687eb17746f343e39936076c69343b599c6076c71e43a799ae077467c43919c560d6c71c436986d22e9c12a8b6a86d3096c12b8b5c86cb0d940ae81551a290d965b3815716b50d360d58044840b0bdc17e82048683116c79d80b90c91052604080870846052219ac0e501010c3605b82a505090c2625882d8860709a42ff42ff8a46146a17cc09101010ace12d8144826f04d409b818481ab123c15980d485e30b9c5518ab103be29c2173c2e715ae078453a42e783ba076c54142e588321012170cd4f04ae347a026c83b0771009e013804c85bb009c1fa42db804e1382168c02708210b3e01383e2851b009c461427b804e238a0c9c0270325097e01388988033009c00c419d804e067211cc02704bd08ae013836883eb009c2b941e7804e3cba0e7c0270c4d062e0138308830b009c146416d81d6203a0b0c0e5034a057e04081498472026a081c8a90b2904060aa85a481fb09f40ea4027908a03f40e78103004e224448d4027908a009a07fc15709f9009e080802701fa03fc17c82f1016e0a0a080c845020205b4080815f030a073c4dc81490856058447b85911dc20d143c989c482bf116422e818a8203057c17c81cf12a2264421582ff01fa03fc08088f703ce05240fa8009126e030404083b311c2000c4b9820102aa015e3b486f100ae1dc20fac9b911ee1e8c4d941e7839e254422b89cf11c2073c001897303cb055420641cf820603f4080807f039e078e0908038839f235449080030002049448685d3122506b618c83ba82bf136426580fd02bd062e0c580fd01fe0be4178888e8317132c19a4161899603f407f84d3004e02d423041498292058400188d4830b132c17c84d305e20a1422f802682db03f407f82f905e21f04447416185f20c0c0b9415f82021e0a0a4c4cb020603f426e83850075051e2e38518827b079c0e8412f823e0742095c1d505de0b2419c887b012204e2079c2cb1101038625183bc81af135c2e18443090e0eea067c57d0c3610841dc40c78b82177c25483bc815f107c21183b8815b06ec027406584b6095c67f404d8832121c184404b85a2020a019c2ad09b500863018621087d00760198077004200cc00e83210066008407b80f500ee01ec3ac403381f203dc01080f50dda012c019807d0dfa03dc07c80fb0d22000c008801310da1bbc37c8701009a1bc4032816d02c101360db80c7028d00ce07b80f9004203ec34880f50dda00cc37d807d09c500d62d885528043087c01082ab046a000c000820080430614010804b09760b9c17282e101f203ec0c58003015a0a9415980cf006a1a6c34b869d0d2a1ab40328107015e04ac35386130b0a07d201ac04d015a0a94010807d01ca00d2067c0ad054a062c0c2804b01f203ec067404d815a0acc15282f70316000c0c2804b01f203ec02680cf823600440d6404d804201f40c2804b09760b9c17282e101f203ec057804d0d361a5c34e86a70d2a1ab403281070b0a0522056c02100fa086443480ad099a207a01ac18b030a008402580310066001400185ed0026122424680cf01f200d409e872e809b21b402685e3018e0e8428780d7019d02b60108185015a257c0c5804b01f203cc07d80050006000443488b10912123c1db855911f61a8c395873d025e004c09e40ad815a038209ec0f902be04f43998731061a1cd20d6c6990d2e04f434e418b81e6012c09d802105a20abc0c582af051a06e4001800110d205dc115848f0a0d062e17e800302e5061603b802081af01944c081551201033e07c87290e5a0c74393403581f204f439c873f063a) (ReplayFast.packedGroup 6 0x119235dc21f030d110e22183d88d6b3404358c54b16bd1abe303887a884b10940c28c1902ce2a72212c23f03d207ac2128c9d1ac60fe433046ad86a2253c245441b88362ffa355ca4915c60d6c57846a9858e0a12186c30d01791a9e150828489af12b42dd428b82ae05545cf408184b60a2c0f08d268097012c04044d189a2135c3aa8d1489af095c12a8d5c89a3374c72e825b1a4511c6268847109ad011e0e382b5008d0e6e1cd86d28d4b0f743a6822b063515f6771895d0afa142a2e1c3810b8515f615880a48abf077c42845518882135a0afc15f010d0906154857d05ea090446242a98aaa0aa42a8437187a20dc2154c2ad0abd05e615481788d470bbc0be46a18d422f1c0aa8da88d43056c3498b748d3f23340c2469d8db6120415b469b8b3608bc2ca42db9c66171c716416382c60b6a34cc49f094e0d2a0d8c31b07320d3a01dc74b007606c4415469787ba00921ebc3d708860eea0cec18b033a229a34ac25b086e163a349c15d02ae2e221dbc15b0b490dc622583b686db0dc41b6818a8b9f173c348c69104b6095c68e46919e36343a203c4191652101c60e4685826204cc0c24263877e22920c4c18904c6061217fc5c705fd19fe253803a8cf30fe43f545258c4e18a206bc0d7055a149202bc27f0c921a2422e8057017519a61ff83de82cf04d42c940b9877607540e980bb017222ba0a5c167029519961e087a081a7034c24183d8869b057442341cb8542072c783424385920d3200dc24300351416158850512dd08de11b823d03a118ce2ab850d077e3bc2317c56d0ac918a629281d1042a06120f7c1ef030a07a4312c21703a1188e4a7835106e2062a2e1c383031516a62a58bc689eb15b441c44a989522a3a260c8351c5d12e60ad862089532134575447d85fa0bd40be84d9029d0ede220818a87270efc01283f4844b154c2ab8421103d087623e8024808f0894023412b843a04aa16bc53705ad05b6263816c86930d241db419f8726067a251c47f0981118613188aa80db0a9c03643b788fe0eda214c4810971109610f808280d70744035807e8837076c615437787420dda20cc62502aa055c59a441792c6154a203c15502ba30e21e6c32b011d0e961b1802c85b7092c28642d988360e940c542d78c3a0f141e58e2685a706fc43f42c398d2316c1ad8b34853b10640aa8157169d0a6e3db830484e706741de40f999022cdc1b18c5c804b16c43b080250aa2090407c81b90a6613542be423185ae0b242cb422f89521b82100c81709521b8a0ffc59b0946165a0f3c397076e079c40b41a38592006207cc5b10ec21544120857d048e1b5c26280f905b21704169808481f7291c0608a9481f31d842d885510482009428386d70afa13342628597102e219407d824701f20bbc0b78167036a06dc4148023077207dc2308ee3001903e63b085b10aa2090401286d70b2e091c15480f883332e6c0608ccc81f7205c2d885970ec2009415485510482117413f80fb00ab133426a8374808706e429940258ec216c42a882410afa16c42a88425085213143df8055102e11fc2cb8025075214243b0804303ee24c413f827308c2189c1b781bd037e008c00640438b62154402a88170ec2165c1508241008603ee004800b0401010e3df847f0b62010c28440558b6215440d187bf0b6214241cf84170dc500962d88787004a1d840fb82a10b62154428487bf0482170c1cf862f001218a2012c7610b621544284802507f21efc1cf866508fe01540e580fb07f2020a07dc429010e12940c540558f7e1d842d885510a12199415082410402002c02a40f9830a0b6c165808480ab11fc021c39f06ea117431740258b6215443b082410afa1d842d8855103fe19942d88551083a109421484070f7e11fc284839f09de14dc2bf81a30b2e13d42998199037a06cc0df80fb0c66010c40e874910021b9c3d7822f004a0a6c02a8736808717642d486850d0e1a2c31185eb079a010c37e87730eca1dfc07c829d045e0c0416187b0808701543a1872d0d4a00941c9804281f722d407d88b710361fec41987470f52176414e822f05861fd411846658482170e2be84c50dc507fe2e1876103ee07fc3df85b10a120e7c37180090346165c314862e8c6711dc23a87ae8c5f14cc177885f050518a623f845d06e9068e0d1878c8b871efc2d88509073e154420bc4c5082d099623a85c28377087c072866b04ca075413881850b2606340dd803884cb032c13280b48c4f07ac0f881848163116c409864904fe1e2a03ac1f703a60a7c1f0801f00ea02c424188188c4b2c9c0ad8c288bf707042fd81df03ba2d02310c35d1029187e13b818489cb0d6c3378342825b1394096454982ae05021a4c4c5099a0d2207dc0fb01ee1ad220bc57d05fa14ca207c549082d091e21482470af90cf6239840f0c1a189419e42058232001c10243fd95ca2a041e58b1687eb0ff41fa8e008c3b333466a83c1199118566538ceb03ba33322fdcb7d0bf62e8a309cb871776055c5b9406980d208fc100406d8b22232a02bc2ab00d9014e02980568c1f0cac44b42278842089c40f81d08c031284252803e86470a5c16783810da507be0f7852481630ecc0588074811b023416d405d83b624fa02bc5550d66015a00ec399074a00ea00bc381069d0046300899500ba267407d88df1232)) (q (ReplayFast.packedGroup 6 0xf7434e447186de15f20d4c1e10c6d04b60d4812c8257178c09540278986009a06bc0d708e106c61b581b08313063c0c446299e3218a2199c36f0a19014e028805281eb03d419946ff88721bfa222c2710c4d009e240802707750e9e0ed83a687b311141ec470d804a3702385c04900711c0622d88130c931c04324459b877e166a383c3bf078a0094737470380022b3230ec3090b2d0b5e30e82d707863922380c06f1e6d192679b84890bfd00ee072803a8923115407580b6890b12141f7446d96a612cc5a2440b973220d471e438d95c61ff4574402186260c441d683af092211b4205838d0041166e560802515890d0647f80bc846316c4140882503fe165c2e085b1046102c622d80b10c923cec13f83410b3608d410585b701ad05260a483b88df73ae40848ebc8df307dc2f685b104491b163628c5e8b9708342e5433d871a0cf237ac00114b11bce1e183c119c51bc626380428ddf00242ff46d987822932366c0e50ae51416668800115a512f63448825109a141425e4193913e06140c988568d730dbc369895d0b22250428346b580022aca358ccab0ce30efc01284108c5b0d54768442580022b42191c00116990c1e1918024859b23ac011404b898a012a148c21d04c21b0c14886e11ace2a7c3f280050df10a6e2b583bf0e9d0a46361821d04c235146a7837f1a9a171c28c85210a461bcc1488d1106860d54283859f0dea1f4c2c542919a9e0d0c1aa85070b3e162c124874505c10a0e1248306843b098410e8d491abe0ffc54c8001000a326432e8d34843b068c2bf82610d860a44141821d059a10941d5829b124e0024385429b82762a3c000829a884b2a4c21280051a5d0b3668f8a8d1a521f940028d1c843b0a4436181a304c20b3410e83ab0ce20eac1bf88610c8a0c9c1df862d0dca0d5418d86b51a1d0876361829106fe09840d182cd1a220d1c21586ef043a2d8c6a585d383ba152a212c37f0bf22d8a166cd1f1a5218b43f286f100123472141c6c304c235146aa83ff0fc634c40028a94843b08742d88817059a20a414182f71111068e2bb82910346345c31c8b6883470a4436182611e32174c35881a30e8a087c23382670849068e36182610522068c2e986b11e321f941bf83ff0dca21841aa8327075a0efc18d8c0d151e1e0410f816703dd1ac623381d70a962d8a2e9cd111a361f9438141a39e32149417b82fd0ba6068c358821f084a119a358c6c30c5b1f941bf86e507fe21841aa8327075a0efc18d80250d99068e36182611a9a04243728d4715260d5410e8467026e1efc0d1887a8ba73024545821f02cd0a4635886c284c30a4413086c30df618b42e98d671a521ae469c8009193a076c0e38c190492095c29e8d1a8ba71b0c13082910df618b435c85d30012177c3808125000a2a345378a9b0db21c161ab817f0f91174e69d8d1d1a6a0dfc28f8a8f02fe174c0008c908ba7076c2e987ab038918b636182910c5a1ae4338cd39000a2a72316c2910df6098436186b90c5a177c3388701801200145378837153519c613086c3024a001436c817f10f518b669d8d3506fe151e28f83e382fe0c16233854710f50a461488d3104c2355c68283051a42177c6a98ed90492095c608853d1a250c166a886c306fe35541488d310012325c1308d571a0a177c6a9851f02fe20dc14cc12510f50a4638286c284c31b0c1f186b10e0e1ae42bb870104c234d40028a9884c304ec2bf829905361c2c0ed86710ba6043c09381c5038e04a412482b50522098429e862d12220c12385c00514dd0a6e4ab89551a7232440ed85d3021e049c0e281c70252084414d429986fe002469c8b5f0c860d1c385842b03ba0a6214dc29105351c2e0048d331a6e1c261f080248e0f1b0c1f186b10e0a34c40048c970aee34840ed81c70fa63042382cd5106fe17e45b246b18d62340437ec00515111ac668486e506b62d621f1c6c30df61ac437e87030e021c1c38480090e0a05541f1810e8e130adc2158005068e0dfc54c47078e061c0469c86cd1a6a0dfc1a3842b077a100c37186b59a6e077435a47019a3a001454646b18df61c0438186b10e0a18e60aa86388e0b001451c46b188ce075c35847039a1e001454547018d861bf637e86b98656199c45283bf07720fe435c8b688dfb199c5b246fb8d863414684837f068e10ac1de83f90d722a2419580051a011be669d8d2f0dc234d237acc1b182a1b8460746f39aba35643708d4685330a6433b43e383ba0f8a378cd270c8e323a377cd111a9a1ff46a343ab86fe1f8c3d083ab068d1b9e10e82490dcd1bb619c82888dcf00941df831306aa1f0c0a146e186fe0bca2efc3dd0e9a0adc34e85de8dbf0efc33b44b782ae12dc27e46dd87fe209a36cca9f0da22a6236bc35b0f491b461bf851e8d9f10ac367466786b6199a367c3f907791b3669981091a1d1b161df8024895701fc25580828d871b0c3628d2c8a4b3c6429244ed86560c441df84ed02191b163628a908d93074c0e882250492167c2c546c58d8a34fc45283c30002324a363c5c500491b163628d3d0d8e1b22365c1d708cd1b261dc83bf114a34fa363c6c51a7e0cac3638d431522000444b8c928d8f34f42018d3f1a7a0cac3638d4104c61b6c1dd80250d791b1e2878b608d8b34b4361c00515211b0630381228d7f0efc18846bd8902) (ReplayFast.packedGroup 6 0x34041f8c77b05b90d8622c82118c920eea066c0cd1b5635cc10880171b22370c36e8dc50c9a36f41b08644842303346cf8211019a10ec00b8dab1b221cd46154361877e0f043864211819a36ac6c18d730876005c6c88c2b07e20004072872f0e5a08344108dc4819b0844066843b002e00046c58da706560d8461283ed843e059c33f80ed0e650d866c584110621084600b80cd1b1635bc21d8d7f0b96340c1088001194d08465ba80c104aa25ec4be8daf1b4e0cac3d285a503920514188836106be066c0ac8211041e0f1c77580a7092e0fb22e5c0cd0b96366400b837f1b160d0c1ad8b748b9703346bf80cd087635bc612800101ca19fc396820d104236c2066c43b0002033400b8d6b0fb2327a179c5cb0155033600b843b019a0dfc1d5845b1b2a0bcc6cb81091b1e0eb40008670819b005c21d80cd0d52005c21d87350e6300043984735843e059c33f800101da1ccc4b587a08e67189c0e847318f662fba397c0e50cfd1aa66ca86a91b26191400089668d53087c0e88c2102ce19fc0768626819b10ec0668d77002e35ac3eb8001193d0336066801708761aa41f8c43b0002005c3d98c8b168232c465487a50c8a19a41b183f119651aa66bd8d0118422dc40008ca301820954354820d0cfe036e06d80a68cff01fc0438097001e19fc20246a984aa0722066c6a90876033400087b31949033621d8001019a32841e187e0819b10ec06687b30d61033600083ff019a19745f740cd8002039439687b3019a32ca354c43b002e36240008c2101ca1aa4396c68908ba15ca354cd951af6365c066c2570baa10ac28e85ff1e6e130c06686a90bd110ee557843b0e4e0eac5544727802e2a9221dc017154e2aa4552843b07fe2aca21dcaab08761e941aa8855064917a607285e903491c863ff81a488b7362c1ff8d94802f0014557800515420014393845b002e1c845518009043e07540bd872d07ba0adc3a685df0b221b6a396c21f03aa0924233820b046e1aba390c7210a62295a390c45b154514c60dd821f01ca0694335880288b7001455085310e4e005c155800506fe070422d826104aa2acc2b08ab502122ab434b872088b70dfc0048a710e5a2ac476b824904ae147422d8ab48e5b0adc395c42b068d1c9e0028aa9002e14c4002837f03420d1c148842b14ae00ee32480e5001215cc377831b099e15e401d4531800a005c55344b1800a2a9a1e8c00500ad051e1bf8523028d015e5548ab50dc22a9a00bc36b002e015c14d4371800a1c5c1b786d312ba11c41cd8371063612c41dc405787a214c41b780570d12001451d800912ba10ac5388a8904aa3baa390c00905e2071a02bc0050a622ad4559825700ae1752298c5310e411c962e183528a630f4429887250e4e056c2d2872b000a2aaa395c81506aa1a2437e4727800a28ea392c725000a095c3f68a3a84bb056c12e471f81ca057c38f838308091c7e0b0816d080918ae21b8eea8a63005c14d452f87fe0ba214dc0051545015e215895c802f0024393829b00ae1c7c00b822f099614bc0028a708a5f0dbc155800506a210ac427830715610aae0028a56845f0014554401780ae1c7c00b8da71b7635c46548d051b660ffc3308db70a4a2ddc0bb82f705fa03040ad80d10ee6186c3a2821f0ef208bc3b5855d0ef9005e02b871f002e0aac1e8436b800a2aba155c72107fe1bf41d8842b000a0d445388a3b06aa18aa00bcdab1b6236a42918d03194e35bc0bb8b750c6e030400b85310c521ddc15580d0802f340c6538b7501820bdc06887770a5e0dac00b8c2485370a6c39347298b8e1a52393c0570e3e1c9c6e48daf19621ca41b7872b0f7e14940dc87988e57371c427842b06a11ca66dc8dc31b7e148c6588d771a162dfc0bb80c102b61ca46e3852505ee03443bb852f06d6005c6164729909e0ae440a472780ae1c7c6858daf1aee32c421b825b0e3b3bac5bf405780ae001438e8ab5053700145558005053625742158aaf0b8e19642c7429b8e3e001439383d1155e2aa451d8aad07fe148c0ad83ad10720a6c27c472794e22ac43238aa88e3f002429a871f05a21c960028ab48e3f15fc38f87170e47087c156471786de154438b471f8e3e1c860028aac8e3f1bf41e8825b0e3a10340ad8b7b0e3e175421582b68e3f2dec5be85c711591c760028ab287a3001455042ad855a0752139c3d104e5132e1b7895d052e118c26684cf084e132a38dc4710736217a38ccd950faa32c238bc6a50da51ac60008cb08c3b201c17d436d8b860db41a7459984960c242cc404186f6010417d45b383ba2b9a249c2690bea02da235c0e5015903262c680c9015110f62cf857a87e30f0c358433186ba0fc2197c35b06260d141a1846b092622f421e832f06623be2181c281104a2134118896f060616cc30e471580023292389ceed1d911c4617488310a950e861d083788b6b16840ef854289131eec22d881307ee16d434d406f8f76116c40980bb00de12241fb470f885608041de46d586b61b52350ce39173238dc33d8d7c8b771eec22d820081c31e3c07085ba8b3b10ac2ea446588ca0eea156c1d102f6082c1768288842b085410d8629030a0ab428d427f88b61eec13f8f3b0fce167234ec373063516b60ee8676824f16b409387f482c701bc0b143a783820e9a16bc30b05ad18de09d86a08afb))))) (q (q (q (ReplayFast.packedGroup 6 0x4e221dc013067e077a14bc445087601242398c210e2e0a5a239c013009211cc6bd8d971b2a171c1b08d0104b2125e29382dc89130b74220844b00b60db2239c7170e35111622282ab184111c622c80d9129e0e2425383bc883b1074154445b87ba0adc3a685510362112c200818a888b004c02480cd087712c46c440cd8a7a06440a688a10a6a1a8c14340498092370c02480cd1b56191455783c3000232b2024c43b0026012414d8c24842f0bf410b87328877012421d8013185a15dc617832d0dd609243ae8c068877012402bc29b002501260248c250092015c06643d18f4a309a117c389098a129c257815e840f0d441a9894f117e0e2202bc73114ad012602b8013019a01246d3832b155210c45ba850f1b51012602b8013036a081c14880e50026037c448839d070a129c25081a50a3a088410c8269030a0124554400f801e0cd202bc22f00ae004c0c8853d029a2284412827705220f4412fc431026e1dbc091803d112203bc03b83850732008a02bc22f019a015c3d983ab0e2908be066830b045e1ad438c422f802603341ff8191029a054c18581b5045e10c4438889106120ec421586ad0b2908be5558645077e0f045588025147619f455641b5832222840a6853d036a224c10c8287030a03940db8890836b0644450814d0a7a097c0918287036a0bb4165867f02710336066836b1b2103361178c21045e004c0668d7b053723340c8821f029a21ec0e781d0845f033411780130aee033414d422f845e004c21d800515662ad421b85d50fa6295a21dc0051512001452b8531154510c629e819104ee1f340c94413898a026a1afc4cd098a117a14bc6d3052e11c41cd8388853f12842a28462819b004c066829f1b16116c1af8d8906fe068468082810a7a30821afcc21154a14f413b81911142000409b8ca30246086404686610762064c6c9842b0d5a089214fc013019a08bc14f835f052200141e8c79b154d0d7e14080050a7a295a14fc00515522acc1ff8a570322053455581530dd225741a886811559033600980cd1b1636546cb829f0ebe340214fcd8b0dc236246108aa50322039429e889104be228413a80490a01097e06f83830bd1081e6d884951b310336066800515522ad43af8ab2819b03341e841eb893e117c266840483bf064401d80df01ca00e43008762819b004c37e800514ae064406f80e500720e041494075894e05b200acd8b1b2e36543948d008027005400b8013019a36441688d9f00ea2dea03dc5bb091100560098c2b0026005c6c88b7b002a367c03ac35b0f4a36d200ac0cd03d6005201fc5ed053e01ec03a4015802630ac0098d731b8a360c12b80171b2203345578db516f60cac3d2831103920d541ad8363077e08346cf8dbd07760ee4301869908820db2009c015002e033400982d103bd004e00a8c1d002a03340098017007e35b40f5c62703d5004e00a8013002e077e6b6803f9ad62db41ad87a51ae1004e00a8c1d019a00546bc8d6906c233f410482591aee171c550800116da327c0608013007e135c3ce80d31aea081c0ef8842807f21e43c8890704bd004e00a8cfd16da03345508001193e03046bc8d770b8e005c6b5837b063e004c0ca85bd0f3a034c44b8d74802700fc01e8309002621aa02dc3d30825005600b80cd002a016c6108201984e07be19580a71d9d07ae298821f08ce172c0ea817b055a07ac14482ef059204e4441405b80b60054066801704020d7c000837f0cea07bc2fc8b7886bf033402d801506be0cfc130837f0ac20f1e5c0835b0f4a36ea1afc0cd002a0afe2d182108403016c00a837f06860d6c51d41ef8b46060e1de83bb04021a6c24383f68113039428e8f37054a0a1400682c700c601fa02dc015019a005c02d8d950212363c2d18d8d1b2a0ef41dd82010d360efc6c9859f0ada150202dc37f067e365c02d83470856084202dc56104c1005602d8c2300b6125c00a80891afa060c0668da316e6087c23381d50c0605ec0b381d71b3605cc0f78da501c2172c14485c701a20b2419c88830f4a006c15f41ef9e3214940f78da10eea32920c1c00101ca087c335846703aa05ec0b384450415022602d80cd16e60054044826104aa366c19587a50b4a0c4401583bf0fde02a2044c05b019a1c046d2825700b600540668da300cb03d46cd405b892e0054066843b0a6a0194474818311d2087c23385cb00fe075c5938bef180e0224060805a8307115c26e88a30d36087c233866b0a9e05ec048820a80cb005c066800100c903d619585d5014f1fc418840658a6a19246178c2d00ca2fbc48a8b27180e0304613832b0f4a05142ea831108e60d7c0c18431078e03d4053464988ae137445183bf0d36121c1fb85b1164e1844614443b892e033421d862780021924168821f08ce0b740ea860302ce0ab40f586270882170c25f80f3007d10ee06680010c920b443388d8708763612338c67104ae0b74215858f1172171c38e86b08ce334345c08cb304aa0fc2324c45901ca15cc41e4497954e033400b849714ae0b441b0800d0b97087c23381d502f607a40958288892f033452b849706c210ec559449785a22ad221dc0650823167416e4015802e36242088727019a087c29a81d505a2087c0bd82890592220c00a8338882303341688017019a1c9c0008ca31af6365c12b8b710a6a) (q (ReplayFast.packedGroup 6 0x3c14d800f01aa003c0da804e81ab06440a888a1050e0bb41778295059604fa027c19101be03942bc8039073a0e142508200801f003c027816107ea03546f68e05092a37fa06ac04f001e05841fa804901aa11141d086ff05c11116676844508ce075c2a58bce888b393412a891e81ab2bb474b8e9504b63a442e380d5043e059c206858b02a6055c2cf88891d1d0fd61488d4882c3003c027816103ca0fd43258e1b0dc2388a1facdf70cd237e20f2c2911a2d0586027800f00920fd40b084450c96114c37081e517c9114e21a8ecf1d9511161488d5f0dba35820b0c6c302c23a9c0f28bc082c319a4002816087eb11141fa864b16421b8458c44458d862bdc57c843704b6175457941a183420dfc56a43f585222a62152c0e50a3a02dc1528285058e1cba06ace9719c238d40ed8850801f039402780d507da1cbc10c8121096200e40f5800e87db063438541619d4e39cc3eb8ce481ab0394027843b02c217fa029ce251c7e1f5c665404f809e015c02980d51a9237fc75983a1881a05545e440d580a6015c02780d51a9a380c75b82e1881a05545e640d580a6013c06a82e11a2237ec6ef8e05114a1e941fa835506a210ac55e85d507da09646e743838cf62e22170c0d500a6015c02783830b8e0b8412d840d0baa05542158bc50ad22eaa170cd45192a2d8c69781a902aa152c6a5814303ae1b2417043839cf633b475481a91d6a2c0c1f68bcf1c9a0d5e0ed854a81ab014c02b804f000a132c55e84a716061034549405380a6015c02780d506ae0e0c1d087a107862d540f28cfa87432ecc0f28e8a8707355469c85f7193903561ff804f01aa0e0c33483a087070ffc646865d1a1d0356027805701aa0ffc32283b108560d441aa8383092619a466b810116ad0e0e1e185cf123e114a1abccc51c1a17dc6f443278d96043a06ac00d009e087c1f682ac80a7013c265800500ae013c0298b0f15862a6458d834d0819014e0028057009e014c06a8ac708ce075c2a5810f02ae2f7a06ac04f000a014c02b83ff08c60dec43083270c8a0ec41df831b06aa135c25b8a490e222c52029c17700ae118c1c1838106ae11140298d1b1bb233143a98e2280a7055c08781d705ce0b3c2aa85570d66167c06a84f900a6148c678435780ae0ffc1ab83b108560d441aa84d7096f055c25b88151619135e54586691591129e31b86931bf9114e68e8e3305b61a52222cd5b17be38540f28ec686af0ffc22283571a2a374c3af8e16888b2d9c5cf875f17c10d5e02b8155041205dc268880d0f1e20442e38b14809f0d5c02743a1998e19746f54357843e039433f853085f70a7465f815d16850b4e090850b05a600e20f1c1670309025e7218e271c8a01b62f98b9a809f015c07284d70856114c224804f000a1cbc10682190442129c036836d012e111419a83f905ca186c3b383b10a82390c71382d7114901b6002844908a610ac07281e306f6170c04b8445066a0fe4172861b064a0ec417d855900da092c05a42fb86ae15041958e4283c70bec1d0834e809f039426b84530bd2088429384a707020bdc02781e28a8307140e483a704ae17ba293c13509aa1c7a287c3110c8a0cac58544df8f4a17f418944a586562bba231c353069e11fc23184a508e50d5e66d8e2706ae39da26bc57306a112c605e84df016d129e14283408927325c3d28c9088e7131c1c1880e82c307ac22f84c502c1111632886a7016910ee26184cd07e310140af4139847a04e40e7820b037a1f6a1e8c249085614721b5c59f0f2d0aae072829284df128422f4201892602f209ac61d0e95015e02b804900ca004c37588e9043e19ac0ea817b04de08040c2813514ad085e1768216840321ec335818880af015c032408b8012087c0ea808b11ce1904335807f0802001404d406580ca30ac10080651b22004c14b80db1b3e064429e82771b6a18fc6de81930f9a2aba14bc06501b6367c1008d91052e233c3d18b7a852f019461580db0092004c13ac0e5088a0a4a100c06506d5036e02482d100ca30ac009804901b314f40c880cd0a6a2284155829680cb012400980db00ca036410081ef155610c433a8db281b3019406d804900260b4461182d11b360cac553843116e6143c6ce406581b2019406d837f0bf22c9a06cc0d900ca307a06cc27500ca30bc61180490026295c00080d9164e1fdc603825907e10f1e21582dc81b31e5406c8459107a251c45880b70aea0e2213ac0db00ca30a4593836307a1019606d806504ea2dbc36b8d8084eb004c032833f01b601240c8853d114209241e3849504c209d42398001087511ce009819101b60c2c00681370f95111606f80e5088910ee1bf833f052603942b0829080cb01940008aa7002601241b08297832214f414988a101da0a1a032c2970026012406d830b032214f4450800d00ca0aae1b082dd050e110422588930c060db2032cda50a7a368c1248064852f012400980db019a36746cd85f316e5036e0098049052e036c1688d8906fe308455284311b1e190c5b840db852e004c02482ab0a220b441308005001229c451d853d0526030412480da852f0a5c21d8d9708e63082149c60b11220e741494473867e0dfc2b08d0101ca01240098aa50c16111644880010af20e742ff844f070910ee15580130876064429e88a1050e0bb41778295000a) (ReplayFast.packedGroup 6 0x2aec09fc4351dce3b3c70d407580a2005c0078075027e00140b68e11171e3794321831f117905b6767842b01ca14741f6823904321cba09fc0051bee377432283c30223000465c407580a2005c55d8ac31d9e10ac28e824900ea0722028c0170092003c028821d0cbe02f62d281550c25014600b804900a200140078111027e02f47618bdf00f23a0205ec005017a10ac7678ed31d0904fe002800f0ffa04fc37d8bdb0dae39fa09fc0050fca08ec0008cdc822300140888ea31d3e3a6c5e08e7102ae19f2088c3ff1dce10ac05e8bbb0a960c5c0e18282817b01cc124800100d901460248051017a2c64767842b02220eac57441118012039421d86ee817b003c3fe80bd160a292436b8ae2817b003c00480bd085601b4124813e80a3005c57b805100eb08342f48075034902f63fe834706fe2c3a036c0bb0b3202f2028cee707a2072200bc00f002e01240288dcf00da390c0b68e27114a0444100c001159d05b618381619c9200246668835173501b67228e43159e00140368e2680a3005c024800f00a205840b68001048a2af458081dd0401091601283e507d20db422887248403043c0aa8a4482db0144007816d1bbe0e4c4528dfa83d70b9c087416d801e05b40aa8bab16962f141958311112e0efc0128bca82db07ac08e816c83d718ec3a8416d969618542a54161802e01240288009000a2af400783070092018e53d8a45106a2c0202fc33300863b8a028c0510002011c57e8adf15fe291433d8afa80a3011c0288dff1bbe37f41c18dfa80a3014402f8ce916961864673405f83b616bc2d440519cea16bc66d404780120014253811d14f5005e00780170092011c028805f00c600040b683bf0782009456b4063822222940314111877e009416b405f9b962b2c5cb80010a961e140f5405180be04440008051084a14142f98a3e8223018c45283c3168a17cc66840638f66333a02fce2d1b9638a471581571092148c087812509f22b2c5cb81d70b3e000411981eb02fe089409140478092005c007816100c613bc088804700022b1c1ff86450caa166a023c3930c8a0eb466283fb03b6198c023805e82230444000828703761b6428741bb82aa0c5c08786650492070c1c38b1c822309bc26f835506a210ac776892307620ffc67b4063801e018c0888001037504460888b8b0bee2d0a088c7b3197e330433d8cbc80c70804000824500c604445eb85e717d1018e0aa8063062d09161228a4f02230ffc1d88a4b1492291c215815702222052122c155062e043c3d082490386075c1df83870aae10f4589420184020a940aa8317048a018e08786650492070c1c38062854b0a945ef85af16a90a961ff864507620f0c2158b3f05171b341a8424582aa0c5c08787a10f6609240e181d7077e0e1c2ab843d19e905860248017001e09140b08de907fe0a2c0008ab885170e4c1d6416182c200041438a4102aa16cc0874287804a0efc1f283e9075e10ac392416184de05840aa8bb3168e191c5d841618b4a043c0ed816084df00941df842707de0ebc262842b0dc509161228b851bc637946f48de102ba0ffc40a82b907610916122800115c6055c039810f0492070c1c38ae8848b08ec10081608477076c2d7810f02aa2eb20b0c161192107ae66484c1172d06ee56081bb06c628f20ddc7a5157d06d61248316802f06d40048005002e003c0f5823b060e06ea11dcab70516042c0a1814115b2080e092824902fe0ffc31e41eb801200140f5895d0da60c1c22385c312ba10ac1b783af077e0c6c43782e709e507ae0f58ac10403095409fc607027d07ae2df8ac70b7e0ffc1d8842b147a29cc1a8815d0c5906ee56b8a75078a07843238edd174906d60048005002e06d454681bb12ba10ac7738a9c83770d9408781db14dd06d6004800f02c30394396413f8f4e247c17d4135905e0532044c2db1c61013e6f580731d0500560028abc801f0054027800f0092022414d80d4811300040448abd1526096c06fc317148902260008b02802b0054027800f0002022414d804901be04d454586391471037e0008b21043e0ffc2f68655163d02260078001009e0354024808901be04d609a8669158d04d612d8669062e293a06fca8b151a28e404ac257062d02265648a9f15b629442118316802b022414d804f001e00240008aeb002a2a3c55c843704b60c5c5d785d5176500560078009002a35aa044c00f009e015c02880d50012000455c8aeb0b9e2a3c21b8089015602a41ef88e51db211dc2048499079e193c40580e305820aca044c43715aa17547184015809e003c00480151b21013e00781bb02c2003c000800f00120224027813f01be04d2027c04f001e0004567804f0092003c000800900a203940448473089217a41068219024200e43a585c3073a0d2404a83e705a60cd430d82e50552196c278404f801e0004155804e82db2294568404f809e2b5400780090112037c2f4804f041a2b641ff82e915b505860b0800e826b117c2678134809f003c027816180020aaa09fc57904dd037e250816c8197091411d812280c73b047448be91c3e1864762404f809e03940078063054a07ac17c4063809e003c004808903d60694090874b0c0215e422f404f801e000400480890856039423985e9041a08840278285016a018c1018334809f039406584b4801f))) (q (ReplayFast.packedGroup 6 0x14c03887e315a9024e0c887cf00ad00d60fd8034811b06447818057029a054c002800903d601de0c8853d04ee064c06588a10b62216c2a98139024501c60c88f0308622b2a010c00f002a005c32283bf0862003c00a853d0f8a1ae40c8827703262094450800d01260a4c10c808301de048c202823d099a1bda00bc00f002a0644781814d02a614f413b824911421dbc448803d01de005c1c28399004600840468056804300540c888a1029a1dbc44880ef007a005c1c28399072e064400788a10a7a09dc781814d0ede224401181530492015c01080710f4e2b2c51f857115a501c62e2831a8043003c0c88825043a3c0c0388020804704dc0118077024501c60c8814d114214f4124817d039206bc10685928043197c71b4017802a005c0c8800f029a3c0c0a9853d0492015c01080710f4e2e947308e5b0cf638c2046c7a715b101c63d38e528043015c0c8814d11423c0c002800902fa06bc2c9820d15b2198c5424017802a0644007814d11421dbc01e838111220c241ff80170dd2008200bc057002e06440a68f0302a6018e002800903d5005e0c8814d11421dbc01e838111220c2400b8021006f10ac7734031826e0004091808d044900861a8848b0b29005e1ff8191029a2284781876f007a0e0444880ef00120b3c0be82fd035e164c4ac820d0aaa15ac2b3401580c6005c0078015157a3c643a2846704ce00c200bc015001e018c00b8f190e8a119c1338031158d005e031800f002a005c0388057004202da018c21f02ce04dc0c28123047e19ac04180ef00620b32010c46703ae1d14182810f031a12fc0a9866b111200dc2c88352802f0054031800f002e008470d8df70f36195c0d14021801e005402b8063002e008405bc3ff0cae079431a86451bea0f141e08085997200246ee4017802a018c02b800f002e38542338b9303ae216200bc3ff002e1494314821503ae05ec086812502460ec4215835106a6174408140719e32149401285b10df20bdc11385530a36059c09c859280c7005402b80478e8a119c12481d7021a049435740218a4a005e0c68304802b00840248017008e00546e78e351c8e018c71380791735018e0078b9b010a058200ac021002e018c6ff8ded0222008400a80638042011c0248017001e01c403180df01d602dc10e84b3179502de5e48bcb1d9e1b940ee842b06aa043c52280e50a3a054c05b848f0a1903ae0aa810f03ba13dc03c8e7681bf018c0108049008e003c01283bf010a2eac4528bc4810b16c418b88230a520924092817f0f7a048a031c017004201240238085000a00240314085801e058c10e800504aa037a038c00f00e2399c0428e9303ba152c5db4085804a0efc4528e8c80e32edc03885d31d2501c65db8155001e058c03840478042012400b8181010a011c09480eb1d1e3a4c0ab8ef28303391c71a8e4506fe190c5cd40858042012400b8047010a04a66ff8ded0223377c03c8b88810b0214075c00f01d63ab475886751cf103ae3fe8eab1cea01e45e340858a6e003c2bf8e911d2a3a3c73381570b5e043c0ec8e8d0a460cac45284f909d215bc13240718b4a0872033c37f0c85014e7128e3f0bca38f2010c021010a0124029801700e2019c6ea83ab1b95019e07584ef001e019c0888e611c5a179472f411186fe3b3c1a1842b085e0eac4da89b11c620444430851d036a0cf2038c01700420214007807100cd03ae075800f004a0efc0888645114a394a088c6451c6103ae0078163000a068410e40858042012400b800f1b9a2e6471f815510460504101831680a70084007801700a6019c010800f002e014c0428dd51ba60dfc3218b82810b014c04280eb1cae193473040eb81d638ac3f28e5a81d71ff433a8e30810b014c038c00515aa3b3c215803a80a735f46e68e3b1c72055c0298e3d1c6e148c27c8b990a9614fc29d83ad064213a2029cd7d1b9a38e471d857f0a6e014c10e8157137626dc0398251049e05040c08e370a46205427c84790b561a2c180812910462e62029ce3f07fe0ec4215803b0e06014a028c025077e16c41d7831308560d5437187bf0de2141a010c0170042014400780678cbe0872028c02100a2012400b800f00ce01c404283bf0726009400080ea810b19143ee8de880e3003c00481630bde071410681110075019e01080510092003c033808503720004038842b00da092418b85fb038d06e603380eb83723b6412480ea83732b9c1d58b1681d714742158ee71d9e1c4c5744085800a00240f58155146e29343238a4e80e33b9c76787131d09019e00780250b620efc0b183ad075e0fe421586e30986131424880eb07de01c403382250109058e2d880250632058c3df8799092206e40b986e305d609b427f402180a2005c00780211bee04fc6ee86c70bca37d209fc0051575008600b80510092003c010821d027e095418b816d0dce2ea209fc00f043a001409f416d9db20c5c5df413f84aa0c5c521402180a2012400b800f0afe027409f816d000200841df80250de61c1c66c416d813a15fc01083bf004a2b741e081bb177d008632289f513ee0084738413f800a002409f802503d605545e08b490c8e2efa09fc3bf06320ebc0b1842b1e6d044622a85e880eb38441a2835d171d014602880170092003c03a821d02da04fc6f88b8702ba043c0ed811082db) (q (ReplayFast.packedGroup 6 0x3c14b800d002e00240008021009e008c560837f0c8628f200bc00f00220a5c00b85ef021e0434092803900a638547088e13197e1c1436840538bde043c0ae82fb17222e2c2da8b928073385c0ae8b94802f0044006800f002e00547088de300f22e3200ac035002a0efc3298de11bca051c6f44017802e003201ace171c1e18fc00b8dea8023003414b8035000200441b3809514910046008817f01ca08441ea83db0e9600e4227852a809f0f8400a4035852e00d402783a7021e055c0aa8be0806b0a5c01a804f84ae01cc48f8095169d00d6006800f052e005400b83bf006a3a0c4528eba806b16bc3f98cde804738645c78e11069a136a010ce1d172a01e46f540118a5215245f0400f801e008c01a80111c7e014c0068d7d1c6e013c0c88151113e008413b8e3d032615b406587031c7a2e641308d7d0a06181466581e100c5013e0278dcd08161c0c665404f9c6e1a5c01282631c4900460078023006a0194008819102a200841248ed9009e0ed40008af4802300340078023006a0194029801104c1018e060878880a700343808034802315fc27780531bee26640088def00c637d40ee865b0b5a3b642a182b5041e11d4126812680c71a5c01282631bb9014e12a85a5038e054c0eb81db02da1c2434b85b10c66336201ac00d001e008c0298d7d1c76018c01a8dcc80c7390471f85c7173205544118141024a38dc0bf8123041a2b341748565000a0fe427385171c49014e0078023001a00d4029800f0046019403180711bba37bc0d48cb900022aea038c1dd021e05545dc8ba903522d240008a4280c7003c0118053001a018c6fa8df91bee37cc6ee8def114a0efc1dd83b908560dac36d4063801e008c03280631d4a02545df4063801e008c006806500a6018c13082550b4a071c18b8107175213b45dc4063842210ac038806300022be2038c257012a163c5de85c71781018e5e1835719c9014e007802300ca014c0ee804f027e07742a580051485014e006800f004600747528bbf00ca02546fa81df01a9007615b874d093e0f7420085df0afa03940c5801d0d39012607280b480470034168802301b60034024853500a6018c6ec8e651a52096c18b8ba480c70dc416e842b0882112c1b683d508020ee41df806300e2372c4528dd080e301c4087867702aa2e72038c53703c202042ea8cd280c738cc4528e5480a7036c0118049001a0b74220844b06da02bc1ea84010106083429b85408047036c00680490a6a008c2448d271cc6375c12d83171745008e02480db00460032024c0d90019008e29a80230912387c20f831717d1008e29a84890046388468c87530091008e16e842b0882112c1b6802304ae0c5c2ea8be28047359412a81c707aa0e9a007c00f004601940298e391c7e38ec0318dcd009e38dc0f0856d0a46332c2748001001210fa031ce3902ae3ccc66580090d423892029c1dd009e014c6f8854b1775014e0ee804f0d06014a027c1910269008e00682d1001a033401180db009e374c1b084d1062e2e7a027c00d0046036c066804f1bb637646ea85a10b8e162c1b08ab7000a00042e7838b1969013e006802301b603340ab8f33009e01c40318d2880e3055c2068cd700022b6a031cd2b1a4a323c2d085c70012162c2e7857b16b9013e29a800c8047003406680db004614d42688ed880470774087815702ba14d45ad83151729003e00780231d3a013c6d08e3d00c61f446fa4063801a36842df87010439013e6d08e3d1d4a0d9c6fa800d006b09d406a4023801a0b4406680db0046398c72c8dd702ae103429a8d268047008c7098b1100022f741ab8cf2804700341688023006a16fc024ccc300022b1201ac00d006a14d468c403585a20d9c29a8d648047076c2d781c70a6a388412c8d18801f015c011800f009200d471286a11c7500d60028acc8047003c02480230fa200d46f88b870be637ba01ac00d006a02f41304035806a204a011c00d0886013c0c8853d029a228413b876f112200f4077838507320e5c01186a515b9013e0278df1010a076c029c859170d013e00680531cd6013c2df84e10439014e00683dd000a204c13085bf15e1013e73585af19b10126168800c8063002465c400f801a003c0188015006b0efc188832b1d3218445dc401587760ee400a84810db500c600682dd088200541df83d30b863bc41a74015802a0ee2007c297001a003c00b8e6b1cda39cc7128e711cd2171c17f852302fe14641bd83671bba0534450876f0079005e1ee83b907ba15f400ac41d0481003e00680cd0a6a116c2e7800f1bd637942088de8801f14d42e7800f009e0f1c2c785d5011239fc2df8d34801f3a2c71883671d01003600a800d0092003c0c88f03029a054c29e8277104a228400b81930042032c03180311c96390c724856d0402389c68f80d105ae0fcc0cc87ac806314f41248ed908622c0200bc0150322003c781800d0092005c3e88096802f00540c8800f029a2284781800d0a7a0924002817d035e164c10681c9159d00360068015002e003c0c88f03004205340a9853d0492015c018843115b100c676c811d163a000467b40218042064429e82770326032c01a8076801b005400b800f08620032010c1910a7a09dc45085b1006100360078015002e0ffc010808d03223c0c049853d04ee064c065800d006a) (ReplayFast.packedGroup 6 0xc5c0278b3c80d331043af8c3e804330ec6428095166d00760008927180a00845f6401580ca0054025801d00cf31cc63280791661007600e8067004a0efc4528c67075631f2033c65f18ce31a42b88b2e803b197c6338c6b07820774234401580ca007400a8069181e30d412a8ed900cd01a6028806900e201d66088101166501c62f38c1702022ce2034cc3d0bca30fa00ac0150039019e63a802504c631c200ac05300221d5c4938001002a300200ec01100ca019c0298407003a31ec60885bf186d00763d280f9003a169461c85711651019e493800116462ffc5fe867b17f5019600880531886019462b8c5d00e2315403386e118c5019e62a806518ae01d461885dd00ce317c0ee806880eb3174412817f00ea316c118875718bd01d61bf8f2b18b101c60298c43002200045fa81db00e2318c03a8851186101d60298c4300c30184008407183b60e3c61880698a962cb2032cc57181a01946318c5d0ebe3182032c06518ad019e01283bf0c8a3182032c06518b62cb4630800117ea076c76e86470d8901962df8c3100c3249c0008bf480a70014008ca5b00ca004452e805314cd0046032806100220adc2158ecf14cd004603280610022019c5308a6d08663b9c535406794ce0dfc1818a3514b23b3c321831708561d6c532406580ca004429a8a5e80cb0194008806714be01a4344835514ba1e94531406780ca297c030801100d2018c22e85d70d1210644a7838906aa043c25681db0b2a00242cf80ff17f9019653380650022297c5308a6d14d614bc773820d08560d4c4a7838901ce1322032c01114b20e3c52f406388ba1db42eb406180c229a40ee854b14690186534875714b100ee52e866514c1004652d8a550022018c52c80610076297c2df8a6514ce0dfc24a83470e1e29b2031c01100c6019452c806700d329b404a8a3480cf115c00f8a5303b613741df8edd14690196031801114b201945368a6107be0ffc535406594c216fc53586c714c9018e030801114b1018612a8ed914d1016623789248023004452a404b85223052008c01104b2012c02c8a671db229a400f842b0baa29aa02cca6714c21d7c53540118022012c0048a6714be2974029c079146900ee5338a5f1d9e10d45304011809629b45338009007629743ab8a69146a298c33d801114c9013e598875f1675012e4938a5280770b44530403994be1e6c533403583b6018448f80bf049203c41d74023829e222415384d88043096421b83df05e6072200ecc11164a19ec609401788ba1a2441f80ba802b12f40128751113e109c1f7855b00d2012a008c7c5004a0efc1f283e905be079c4a08798801f005400b800f067e004400e8035002a0194007833f002200740c8814d02a6003400480210d2e07aa010c011002a0034004800f067e00740c8814d02a622843b7817d112206bc2c9807d0e9a07aa00ec19102a209dc0a688a104bd005e00a87d100c900560078015002e00745c18dd500f200146e5401d801e003400b80150022001400e8e611c6201e45d2401d800a042400e80211d9e10ac0114017802a2adc00b8015001e00d656a8a3f00f22b2a00ecb9f1cae01e47154017801a005400780111546005c0848e6100ce2e9200bc017147e0024173854a802f1a5c56940158022003c00680170e02005419f8261002600747048b8f0dae00146f2401d896616fc12a8317038e2f8c5ed81db0e122d4200ac33f001a1c0413080131d9e10ac1dd83bf003a001402e800100290076767842b0b7e095418b8005003a008e0008182803b2f440f78bac802f00440078017067e003400e826100262b0c12a83171495005e007833f001a004400e826100260dfc1a3842b07760efc01a8023002e00e455f81ef157100e625982550286055452640238026060c0118ac1157e18fc55c403588563bec15b82f1038e0954051806114e50076380800c8023003c19f8011001a00741308035000a008424a8e551c661b5c5d3403595b6125456a401d8022003c006801d000a0afc010ce5117421b5c716401d801e004400682bf15a9004600880d5001a0044007833f04e9004600884ef001e0a5c19f800d003a00d413080211c3a10e42b082e304b202a42c7858d01560df40ee8059058a10540714021867e098424a8ac9000a008201ac0351c1200e46f286d7171d00e60028ac2803b0044277800f052e0cfc006801d04c2082412a84b30b4a07240e38145062e054c10681db02fe048c01c8439019100e65f3837f1d9e1b94215835507761434285840f0a42028428c88750aba2faa00ec00f0022003400e825710a6050c0bf8153042210ac1a383450b1a0dec1aa859f007a22240df8506803b02740078011003a00341d480391d7e3a1c5138a2b065e2f9a01cc00f006b0afc006401d852e003c19f800d003a09842ef8255038e0c5c0ed800908d900760028009003a095c04a891f146d00760048005067e007401d81eb085605547678be6802f168c00f4015996e01e45a14011809e0034007833f052e00441308015006a002400b8020806b0cfc2ef801f004210ac24a8074802b003c006833f052e013c0088261002a17bc1718039021d005619f82610bbe005401a84951c21013e006800f067e0a5c008826104aa16fc18b8bdb092a2f82011c255038e16940ed829c802f125401140118022)))) (q (q (ReplayFast.packedGroup 6 0xc441df83bb077210ac36d836b1829029e05f80a7000629b2053c00b04b2000c52e8a630a9a029c06440d580160042068c00b07520032066c011000629a2065c24903a607540eb820d0a86160c31740c98656126c18840bf80220b4405ec0030016298c52e8a5f03de299a00ccf190c621a1409e84670bc6087c43d8019000601fa040c19d0802020203fc07f010e231c3ff40bb823602b205bcf19027a09ea042c219010902ce05181b70ce502c60078531002102ae11a889481471d2c464867280f30de403c40a182ca118409e869e812f041404ac2d10019024e0b2816b029a053c0488243026604640fc8032812305ac44388ba811b06443ef408b82ca0a34135861e81133c643a2846705421a12042c22104f5020613983b880fb003c14d801080f30d44469834e80ef05743104069885601a203ac17b03aa021c0d280ed051101c61b684410c4501ae6688b45199e19f4669406984b23baa033c281002d019653b8ae70c8e2ba2030c5d51501017e0f6896480ab096c3f6405187861842027c2af0091010e2d88025009e1efc3cc81170aa610841f784cf0085013e02a848480970cac55f4033911a14cc44284cf006622ea023c2911ab100d613083f4804f0bb40954021899e009a00fc0030021003e0078010801b00340084015893e117a008c0570022011c0088015003e008429a80350dd630ec0278c32806b1bac61840218022005401088e9043e19ac0ea817b00b20c12010c011008e004400a801f11d20144030805f006a012c52c821f08ce19043358021012205ec1d98025041500d62bb803480c315dc619405f8aee30c2028c4570041012e07e827d042a04840a5401f80be004400a804b00a204ec0308009043e119c00f81d502f603cc05983bb056e06b42f0820b0a1a0bf40fa40618022017c23381d70832043a028c0510029012e00880150162012a02fc05f0022022c00a405f800a296202ec4c706f10166164818905110086010864080a73c14182403980720752010c3bb00421a6a028c011009723a400f4021890e087c233806b0a9e0fda00fc005043e1904335807f0012100404d40158022008400a8c6518e631dc1bf801f0a8e31e200fc21f0e8a03f4124804d18690056008801f002a012c0288c890866087c3da8eed180617b464340518dba1f94642401f8096008400f801080970084008805118de31b40258c330c722cba025c0110dd6012a028c0210022087c3a280fd04920134619402180220144010804718690086375802080a30054029801100a218e459d405187fe0ec4215863900a22cca029c0150022014c61f864507861bd45f8405380a61bac60c864514aa0f0c0008bec80a70274010c21f0041014619587a50fd22182026c3e302890086466832d03a200840a681cf0245012e334804a802b005462b801518c200440288c63009a19a43758c0c80a315dc026cc310c722cb200ac005002900e612480728043087c0104015802a2982010c189047e12aa00fc65f0cae012a00ac005002a013400886570072012a00ac021002201641b78015043e014c008821f06de1d140e8801f0b22014443d40598022101c193405388ce178418d81b110de0cea028c34b01423c4c285404d94ce29b4011c6e114bd0086008857714d629b433486eb14a9007e1b784d311160d3a00acee30736017a008c057002200540298c43003e311459580791899007e624832b114a1e941df8355003b0d3c1bd804c8023014c00a801d003e0044011805d004207bc637807d1865008e0308c628023007c00e801500a60044011805d00020cac45283bf077224941fc81db08360c941bf8bf68047318c6308c5518ba0dfc28f817f02a20004124891f17e9007e028801d002a008c29a8069004201642d2801f04aa05541df8b3d167616741dd4059988230fc61b825901e9008e028801d002a0044000847100b21f140118153021e076c20d8bed180a300c12c841080b311c416e847d0882033c02c82a9077e229463d8611114a2cca028c01d00a6318c028806198620254596405180a6018200ec01d002a014c1688c45189231340f78c42803b014c00a801d00a2204c1df82d1114a0172028cc610a2230c41688c5510260efc0848c5b0b7631642d68c5e809f07bc61b4035986e18fc61c401d806a00440298015003a014402e88a5077e0094027866703de2cda027cc6b03ba013a028c05100bb31f46338079166501463d282c30fe60d8c597404f809e1dd4636403585a2005200fc8a500e9007662e82d118aa30341bf8c6118b20d1c21583bb077e16b402e8c5f003e2fd200ac01100ca005462380010039005600a80650022014401a806700e201dc01083ab18de01f604a8b2e80e3249c0008c0517ee1b845ff4035800200d463c8bf9123e249c12b8c34806b00040388035180a2fc404a8b22806b0f0c01a40718002249c5fd8001124e1e941aa8351006e300a028c01500ca004402880670022019400a80510f660004038407798760eac619407197ee0eac5ff40518bae1a2422e894f071212bc0008572802b019400a8c0b188e0144629866918a101466238c4d0cca313c5958c4900a219ec625401d97e61f5c62840158022005400e404f80022fda00ec01d181e31e43a9800117f1007600e8021009e01a66048b25012a306a027c06904aa) (q (ReplayFast.packedGroup 6 0x2a3412d8496810702f400780031595018e00f80631ad2000c55b40818006003a03dc083001e3c64046808b0c4a028403d80831e32023404582fd003e02041b981730a15020603d83d70101028678c808d011608d44958249046e1b04050807b1e32023404581d705fa007c002888507460c6c1df8abf0cee2b1a050c07b1e32023404582351256092411b830b003e048c002817f028a01ba046c2670b6e07fc2e08596811701ec01e80090106082c2334083801601ee03d800305a2023403d8083011612941888af50796001c53c408b811a01ec003818308563b3c2728a4a810700942d8870900f6022c0c183b3016202140418247082d023603d8023003e02340508709004a16c435d81830766115c05881490612165c16588288143023403d802305a2001c0c180a10e8a02dc21480b08143007c55c8ae715962a3c3dc8a768127007c55c408d800601ea045c70908ae060a03dc00f1e3201ec17b8093025e047c0e78137027206f40eb81f703aa142c284835508520eec1df808b06260232049c00f002201ec048c18d10f5023600f80130a962ae2045ca410f4a291a03dc00f1e321494314821503ae05ec0ea818503d2015c0c18429105e2222030c06100ba1004168801f0116003a030c42b00ba018420083610016000c00382d1003e01ec045c21f00e901ee00f807b1c5a173c71885d51c6501ee56b8ad10c1e29d2030c2d1003e0d840e0807b0026001c005800300c2173c5728ae90baa2baa030c08b011a108c76b8a8700c22a12046ca950c1e29ba045cb17163a2b1454d8b1f04aa175203ec07d06c208443958adc80fb007c55c8a4114ee070454780d304aa030403e842b015101f65748ae5003e060c1de82090f1e2bac2e3879c80f70704031407994860b445284071831a06540c2405d889601c2024c3d900b61d2c33980490a55014600f8a588093100c22783bc806f2c4c2e38b0e806705741b18611021e14fc27e401f80fa007c01980370092046415080c28093007c06180510236064403e80370066007c001804904d201fc255841305a9014645080378066007c03e8165030a063c0a64033803e01f40b28036803f01f409987df006601f40058003003e0644064403380a201f4005804902ca05ac048814d029e090c099811903f210a40c1803280a301f402e8050806701f40b5816500650146028807d0006002c00f8add14822b7c5728ae315c20d743108331085a054c254405180f201f4001800b003e01ec5218af100a22bb203dc07b148a1b5c57d407b878619b4355831280f301f4001800b009229dc024801f00fa000c53c84e5146d0126003807c803f007c02440678b8e162a024c07d00ba01f40018067009211c40718a6480cf01f40018a61009301f40b280d4803f0ea4006816500ce024c068801f00f601241f58037822605a414a8184803f03441d4800d00ce024c00f8133011a00da035c00b0019019e1d4800d011604cc00f805d011a002c01bc207006e318200fc0cd07520034003830b00ce024c0358207089201e426a83ef003e09043a082bb150501ae1d4800d019a01ec09980a107d6064429e812300ba001c0a98249041a07243a0806a819b0ea40068165019a03561f58191022605a414a85010245033606a81510752003402e830b0092081c04584470b2210ac003807909aa3bb41f7892d019903561d4800d000601741858049040e001c22384510b9a01e426a83f080cf008c03340c3851a01f2052c03d01ad0266003803f001901ee25d8269051901be562803d157101b60ca80ed0159018e082800e80bb05ac1f580868093081c14f834f018611fc02e40438bc202941dd402380460b4400680070cae008c168800d00c6036c22e807b00d9008e32b800f0086195c00780db00f603540378657001e008c06a851d01ca117402480070682092c0b880b080f71f1c11c827904da001c10c813300f6048c0cb8003034a12340728099087610142fa849081b705bc09882048087001c32b800f0b760354021407b80f6035632b80bd8016003a058c50d0a120e7c44e403d807a001400580b108b6177a01ec0bf07ba002c15b83b90886113405e822b05b200f205ec00b05a20f7418d84430d2e0ddc15b84a3007b00f4007818d0a49029e1ac866f0d1d01061ae802d0082190a043c0230077004406f803b019a029c29a80bc8047036c043801f0045021e0088007003e00ec06680930d7629b452c8a6714d6296c12b85d508560d4c4a7822e804729b4533802314c100ee0088003007602fc29b8a6314da299c53585c70ada18bc2b1820d07f2021c04180d50426069c19b8a5d0a9a226a01dc01100160044001803a81cf153452e40db81b603ac07780e7065631fa073c0e7062103be32280e7877e0f0407340eb8022000c53040db8022035406d40e7804a0332071ca55013a037c07380e30199039e00880bf000e039c075801f14d903ae06f85a101d6096476b858b0b8e300a075cbf31892183c0058c4281cf037c05f8c4d17fe161c64240e3814e004206fc0110016004406c80cd043e074400181f301be153418883cb14a5037e00880db8006297206cc6bb002103265318a5d14ca18fc52f40a7814e314405f800b1886314c624832b06220efc1dd83b908561b6c1b58c4c814f02fc00580a71832306c6068c110656) (ReplayFast.packedGroup 6 0x9fc00c4021803e2e4c5c7821f03aa0924010863f170d008600f82d105ba16745ca401b8036000400e80031491006e007801d0002006c5e880570656008404b801d003e2d9c5c68be104b60132010c4590d7e0eea00dc01d000200845e881ef0035008600e8bba803700745ed4001803a000400d8021001e004402b802700fe011a013c01d003e0d8431c8d148043008400d8001003a009c7278d230a6a0c2c1c887a4804f006c0008027003a000c54b402780fe037a010c1c10036000400e800f0042009c6ae82d10cce1b0a013c0270e0202fa013c01b003a139464183611d41008600d8001003a007c27280211a2a37c41b08c388043095c4108145041a05fc091800302622a5c0518a648037009c0ad836300360004308830f09fa0f241e585a7005a00bc06286090bd60082013c02706c6000400f87a51a25009e00d8363003e1e942728033002637bc1b0800300a1006e00d83bf0c21006e1b1830f00360cac00083bb08561e8c00f8def08b2344a00dc36302b600bc30880010af60d8c00d830f051e1a1c2f583a50043067c119401b82b60d8c01684fb0fda160c2c2825306c60c3c19483950356176423b80f7046601141e685f10bd61454405860d01ba0c8424e400180360d8c189802b0002006c013802107520d8c0ad814309fa0c3c12783291da20992013c36302b618443d284fd061e14e4016823309f60c8404785130ac5006e013801b001e0074333800305a22bc2013c01b001e008400e80031629006e0158021013a007400f821f08ce05ec0ea80371d7601a4144805906560bbc0138339110605e435b80af02ea006c01487a4806f087c0ea824900320c5c02b4001800200ac00e803702aa36fc0018b12806f16940a186591cb50006015815b06c600dc0008ed10f4a33c201bc02b076e1fb432c8ad8806b007c10f80030072004a00cc74504ce3c6409e80190112061404888e88057008400e801f0056385c1b187a51c1d00ae168801f003a00ac2728df080570b4400f8363014e1e946f740218daa00dc1b1802b006a0704021830f0f4a184419483bf07720fe4010805702ba042c08784fb09fa3b44114822d107204b2010c01f0041010e1b1801f0f4a383201bc02b0afe00d400f801d013a01a410f817b03aa2b0402c8003060a015a015c25b006e0cac3d28311077e0eec21580a90056050a01bc03500aa00742338b0503ae000c2a58056806b00d412d87ed006a003c185801d006e3a643d280030d5500de12d801d000600dc24b4035806a003c00e801f00062b0201ac01f06c61e94007802180062afa00ec01d006a012435d807d00b6007402980490042036201ac01d007e012200ec0430006007c0098011006a018400e804900f6012c5d48bb5175e125403f82908097012c31c8048808701f4021406985da0bd4144892a8087012403d801f043e119c021817b03aa02bc11f8289004e026a021c04900f6007c10f817b0dda075201ac0490012087c005804900f6007c03e82ac803b00d419587a506aa010c18883bf0039010e01a804900d2037c021866703de292a034c03500d22efc521860f00022d22034c049006a0cac185804b00f60c441df83b907f218e402b800700060ff457b8af909ea2bd2030c04900c2037a01ac03500a701a404340358092012c01a8aef177218e40018d9a806b199c025804900f60ea4029801117ae2f4c5ec86ff00fe00d2029c003148d010e03f8021809201ec00f8003043e119c0bd816700ea05cc20188890086153c01084648097012406f804b003e01ec001821f00fe015c0bd805303a9020e00f8de10b8e379c317856d041a20e40e883f903ae1b7c1dc404b8096020c049404b803e023403d8ac915862b1c2e3804b157e0c4433c882c811b012404680a10132016e00880490a62016a050c01f15890236024801f0d762b12041c083003e022e00580128107012406f8105001200f403d801f0e460014298406180c20b7202dc04900f6007c10f82ad009201ec00f8467043e016c10b81f103aa218c0798288808701ec0218889111a143417e852d0f3e0dd4004820a80fb012403e801100ff01b4233821f0a620394055817b03c501f6024806d00f604f402f86bb04f61a140c2811910f6010c460406d84e23c5a034c08305b9018e0038113017601fa024c0bd00f6018c007804900d2000c043800715d601b4244800300f901b6001806d00fb2b9c2af8a7680db000c56e8ae506fe01f2034c0bd003e0124007805d80062ae2024c063001e007c0248087000e000c025805d06c201ec00f830f06aa28f45648a73151601a41a8405d803e012c18883bf077610ac5618ecf15750126007800700c6003c0458257000601ec043804906561e9418881c910a6050c1aa83bf041a05fc0a9850d07720eec091846b0802100c02e86bc8093018c007808b0006021c53e808d00c6003c5858b070b8e29f412b807b003e01b408a81f903fa01c409180490442072c07d80d30b7a1e72046c55f161101b6031800f04ae01b4402811880db04cc03680cf0d0a16e42a9408b8006022c03d808d06560c441df8a51150e225c45e8b1f15f2016c02e83ba811b01ec586408b800601ec536408380ba016c0304063801e018c0018ad480c7003c001808300c62b34372835b147d018e031807b15b62b642e3808706c2))) (q (q (ReplayFast.packedGroup 5 0x1600086bb0019000601d8001017a000400580050012087c01e81d503a205ec124820b046e1b02000c011000a000400e80130032003c7158e29172e38cc0ad82d11c4a1a3440a400f8002001400980190022003c00f801b04aa008416883610b9d008601080270e022ed40208e72804f34c45af84b90d85008600e8e830e0234ca00dc01d00421fb400d40218006290200cc013001e000400e80190037000c5714019802600440028001003e00647148b970fda12e434883611c490066009800f0022000400c836100062b741bf86431481006600280190026003c00880010006006c0108257082100860008adc80370dfc2b08a8e8033004c007800300022ba2009c0010032000c57480010022004c00c801b00062b842e385230a32008418e82e9105a2b9c106818680430bfc0bf829909d5006e001801d15c5006600980050002015c00e807f0032055c31c840d16bd006631c8bac80270014000801300ae087c0ea824900fe00740398e83006e2eb2009c0050002000c00e8ae3043e01fc0ea801904921fb45da40118022002c008803d000a007402b800f0c722f8c5ed81571e6600245a84011800a00040088e2d175e007473f86590fd9004600e8e7f18ba2ebc1db825d1a6a1c047434005803e0044002808a8023007c00280130002007c02e40058036007c000801d020a00440078021000a378c6f28de9010637ac5c282d100ee3772002c001003e006c013801d000a38445c7861700123302002c105001e007405280291e32031c00285c905a2007c5c386170061001600e801f000a2b02014c01d003e00a470a8e170ada032c41c86cf0ba900a600f8005001228f430b8a72804f0414008800f0042007c6f3800500dd0086082801d003e00f401f8de31bca37a465b8b8500ee05740bb8ddd05a20d840708deb1a1e034c2e380c10ef9006e00f80011bc2002c02b801f007a382c00e8e071716185c0048cbc800300840008a47010200840008bd700522f4c00d8a47003e2e2c0e08003004e015c5ec81570b8e18ec3644029800200845e9801b003e2e2c5ea8029173a009c5ec85c70b4216242c5842b0492096c05c8b64804f00040108b9d17a6006c33a8bb9004e0252014c00100422f545e9801b003e2e2c0148bd9005609545b282d10e02027c3478bb8805700040108a471dae0c8a014c5a104ae019a010c0210002007c0078029000628f2014c02100360004007863f0052003c19582d106221e941df83bb085611641b4884b00062942014c0031485008600d80010042037c014802b06c20cfc01a8a4f00f228e416e825b0b3900ae01a81ef148500a601a8a4a804f) (ReplayFast.packedGroup 4 0x290400687ed15c500260018a41001a2b8c0ad87ed0b4a09240048a8e802f000c575401380062b72002c0570006003c0068057000a2b745208015010e001c5728a77002e2bac12b8ae90c5617540098a8e802f00340008023151e09540328ee90ea100560008014800b001402b401580062b7a002c003000a005432f8a8e802b000456f40058006005400282c705960b2409180ad010d001600f8023000a005435380190509005600380050046000c19f8017010e039400a401982e2046400c8086802b007c000830d016a0d7c241801502bd006600180e500c5005e175834101d22972002c0050032001409e827b0232017c3424005800a04f40118117022a07b40368185043e048c0d9888c8023003412b88511042214c0a1822303360af40ac8978801b007c0008011000e0032008c001001a000c00b830b0021005e0058ab90016006c0018d6a8017002c00b401b800204140064019843609c40e6401780020032009c42b0515003e0078001001a001c005800300262b3c53d8adf0c1e1aec5804013800200340018007000200340098ad915d2199435d8b1c8027000400680130fae179453a86bb1505004e000800d15961aec032401180022b1c5398ab90fae2af2007c00100d600040068007000629f45858afb0fae2b82004c023002d)) (q (ReplayFast.packedGroup 3 0x2a1c0128a7e803b007c1e18a7c8033006400e85fd003f1914585401d865616044208a828033000457d832b0622176c58040178e421232009c20d0026075c0e2800e8027004c08f8118802702140a9801705620064112801d001a000c004800f04aa004a00ec1430019006600b82a3009d005e00a800300e202cc0a98007000600340a1800f04aa00243d98a6e802b086409982f5000e000c091817f002a07e408c81530282003200ac00d000205141248903001e11ec54980138cca2a6a004c00115fa138c57d400580ae005402b80050012000c0098ae90dba2baa009c38d001900260078013001a002400b82570006) (ReplayFast.packedGroup 2 0x1b0016015c00280090006001c0738001062229841e18a528013000402b80050026005400380030032004457d800d00020cac18883bf0f4a0d540078a4514f60024272802515da2c0c00b835104ae1dec5494011800a015c0038003003214dc00e832b062216041df800f11b228dc46b80110be6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24889 : (runProg 6 (evenMask 217) (s24889,get4 s24889 0) p24889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h53 h57 h66 h70 h75 h83 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u116 := (R u115 (R u113 (R u83 Z2605 83) 113) 115)
  have u119 := (R u115 (R u113 (R u83 Z2614 83) 113) 115)
  have u123 := (R u115 (R u113 (R u83 Z2616 83) 113) 115)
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
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s24889 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5406,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1354,Z6636,Z1354,Z1354⟩,⟨(R u75 Z2219 75),(R Z7050 u7 7),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3436,Z7670,Z3436,Z3436⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5746,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1512,(R (R Z6760 u4 4) u119 119),Z1512,Z1512⟩,⟨(R u112 Z2377 112),(R (R Z7163 u7 7) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3874,(R Z7761 u123 123),Z3874,Z3874⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6081 u70 70),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),(R Z6866 u4 4),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2775,Z7401,Z2775,Z2775⟩,Z4917⟩,⟨⟨Z1152,Z6381,Z1152,Z1152⟩,⟨Z2007,(R Z6958 u70 70),Z2007,Z2007⟩,⟨Z3108,(R Z7516 u116 116),Z3108,Z3108⟩,Z5111⟩⟩,⟨⟨⟨Z187,Z5508,Z187,Z187⟩,⟨(R u83 (R u75 Z1403 75) 83),Z6686,(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨(R u112 Z2280 112),(R Z7085 u7 7),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3536,Z7686,Z3536,Z3536⟩⟩,⟨⟨Z622,Z5794,Z622,Z622⟩,⟨(R u96 Z1546 96),(R Z6794 u4 4),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2429 112),Z7204,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z4742,Z7811,Z4742,Z4742⟩⟩,⟨⟨(R u115 (R u83 Z980 83) 115),(R Z6144 u7 7),(R u115 (R u83 Z980 83) 115),(R u115 (R u83 Z980 83) 115)⟩,⟨(R u35 (R u3 Z1774 3) 35),(R (R Z6883 u4 4) u123 123),(R u35 (R u3 Z1774 3) 35),(R u35 (R u3 Z1774 3) 35)⟩,⟨Z2840,(R Z7438 u116 116),Z2840,Z2840⟩,Z4935⟩,⟨⟨(R u32 Z1210 32),(R Z6469 u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),(R (R Z6988 u70 70) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3163,Z7543,Z3163,Z3163⟩,Z5160⟩⟩,⟨⟨⟨Z353,Z5597,Z353,Z353⟩,⟨(R u96 Z1452 96),(R (R Z6721 u4 4) u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2326,(R Z7117 u7 7),Z2326,Z2326⟩,⟨Z3652,Z7711,Z3652,Z3652⟩⟩,⟨⟨Z676,Z5859,Z676,Z676⟩,⟨(R u32 Z1580 32),(R Z6824 u4 4),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2471 48),(R Z7234 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4771,(R (R Z7840 u116 116) u123 123),Z4771,Z4771⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6212 u116 116),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1873,(R Z6903 u70 70),Z1873,Z1873⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7463,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5007⟩,⟨⟨Z1254,(R Z6510 u116 116),Z1254,Z1254⟩,⟨Z2144,(R (R Z7014 u70 70) u123 123),Z2144,Z2144⟩,⟨Z3208,(R Z7561 u119 119),Z3208,Z3208⟩,Z5211⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5704,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1490,(R (R Z6741 u4 4) u7 7),Z1490,Z1490⟩,⟨Z2343,(R (R Z7135 u7 7) u123 123),Z2343,Z2343⟩,⟨Z3763,(R (R Z7728 u119 119) u123 123),Z3763,Z3763⟩⟩,⟨⟨(R Z748 u7 7),(R Z5986 u4 4),(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u32 Z1634 32),(R (R Z6842 u4 4) u116 116),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2645,Z7265,Z2645,Z2645⟩,Z4871⟩,⟨⟨Z1117,Z6330,Z1117,Z1117⟩,⟨Z1942,(R Z6938 u70 70),Z1942,Z1942⟩,⟨Z3018,(R Z7485 u119 119),Z3018,Z3018⟩,Z5071⟩,⟨⟨Z1327,Z6557,Z1327,Z1327⟩,⟨Z2172,(R Z7030 u70 70),Z2172,Z2172⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7646 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5436,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1358,(R Z6648 u123 123),Z1358,Z1358⟩,⟨(R u48 Z2243 48),(R Z7070 u7 7),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3455,(R (R Z7674 u116 116) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z565,Z5751,Z565,Z565⟩,⟨Z1516,(R Z6779 u4 4),Z1516,Z1516⟩,⟨(R u112 Z2387 112),(R (R Z7172 u7 7) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3878,(R Z7766 u123 123),Z3878,Z3878⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z6098 u70 70),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1658 96),(R (R Z6871 u4 4) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7407 u119 119),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4922⟩,⟨⟨(R u83 Z1175 83),Z6392,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z6975 u70 70),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7523,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,Z5124⟩⟩,⟨⟨⟨Z263,Z5537,Z263,Z263⟩,⟨(R u32 Z1424 32),(R Z6698 u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2287 112),(R Z7090 u7 7),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3566,(R Z7691 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5815,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1556 96),(R Z6799 u4 4),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),(R Z7209 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4747,(R Z7822 u116 116),Z4747,Z4747⟩⟩,⟨⟨Z1004,(R Z6160 u7 7),Z1004,Z1004⟩,⟨(R u35 Z1820 35),(R (R Z6889 u7 7) u70 70),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2865,(R Z7442 u123 123),Z2865,Z2865⟩,Z4958⟩,⟨⟨(R u32 Z1219 32),Z6484,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,(R Z6993 u70 70),Z2083,Z2083⟩,⟨Z3179,Z7547,Z3179,Z3179⟩,Z5172⟩⟩,⟨⟨⟨Z385,Z5649,Z385,Z385⟩,⟨Z1466,(R (R Z6726 u4 4) u70 70),Z1466,Z1466⟩,⟨Z2330,(R (R Z7122 u7 7) u116 116),Z2330,Z2330⟩,⟨Z3660,Z7715,Z3660,Z3660⟩⟩,⟨⟨Z697,Z5871,Z697,Z697⟩,⟨(R u96 Z1600 96),(R Z6828 u4 4),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2475 112),Z7238,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4777,(R (R Z7849 u119 119) u123 123),Z4777,Z4777⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6294,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1899,(R Z6909 u70 70),Z1899,Z1899⟩,⟨Z2984,(R Z7470 u119 119),Z2984,Z2984⟩,Z5045⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6520 u119 119),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2153,(R (R Z7018 u70 70) u119 119),Z2153,Z2153⟩,⟨Z3224,(R Z7566 u123 123),Z3224,Z3224⟩,Z5258⟩⟩,⟨⟨⟨(R u66 Z499 66),Z5714,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1500,(R (R Z6745 u4 4) u7 7),Z1500,Z1500⟩,⟨Z2347,(R Z7147 u7 7),Z2347,Z2347⟩,⟨Z3828,(R Z7742 u116 116),Z3828,Z3828⟩⟩,⟨⟨Z764,(R Z6020 u4 4),Z764,Z764⟩,⟨(R u32 Z1642 32),(R (R Z6846 u4 4) u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7273,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4900⟩,⟨⟨Z1126,Z6346,Z1126,Z1126⟩,⟨Z1950,(R (R Z6942 u70 70) u119 119),Z1950,Z1950⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7501,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5089⟩,⟨⟨Z1336,Z6604,Z1336,Z1336⟩,⟨Z2181,(R (R Z7034 u70 70) u123 123),Z2181,Z2181⟩,⟨Z3333,(R Z7650 u123 123),Z3333,Z3333⟩,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z5463,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1373,(R (R Z6668 u116 116) u123 123),Z1373,Z1373⟩,⟨(R u48 Z2254 48),(R (R Z7076 u7 7) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3465,(R Z7678 u119 119),Z3465,Z3465⟩⟩,⟨⟨(R u75 Z593 75),Z5775,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u32 Z1521 32),(R Z6785 u4 4),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2402 48),Z7192,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z4733,(R Z7799 u119 119),Z4733,Z4733⟩⟩,⟨⟨Z920,(R Z6111 u7 7),Z920,Z920⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6875 u4 4),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2795,Z7427,Z2795,Z2795⟩,Z4927⟩,⟨⟨(R u83 Z1186 83),Z6450,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u48 Z2047 48),(R Z6979 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3141,(R Z7527 u119 119),Z3141,Z3141⟩,Z5140⟩⟩,⟨⟨⟨Z334,Z5565,Z334,Z334⟩,⟨(R u32 Z1431 32),Z6705,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2311,(R Z7108 u7 7),Z2311,Z2311⟩,⟨Z3595,(R Z7695 u123 123),Z3595,Z3595⟩⟩,⟨⟨Z654,Z5831,Z654,Z654⟩,⟨(R u96 Z1560 96),(R Z6803 u4 4),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2437 112),(R Z7213 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4757,(R (R Z7828 u119 119) u123 123),Z4757,Z4757⟩⟩,⟨⟨(R u83 Z1016 83),Z6178,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1832,(R (R Z6894 u7 7) u70 70),Z1832,Z1832⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7447 u116 116),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,Z4969⟩,⟨⟨(R u96 Z1235 96),Z6493,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6998 u70 70),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3189,Z7551,Z3189,Z3189⟩,Z5182⟩⟩,⟨⟨⟨Z459,Z5660,Z459,Z459⟩,⟨Z1480,(R (R Z6730 u4 4) u70 70),Z1480,Z1480⟩,⟨Z2335,(R (R Z7126 u7 7) u123 123),Z2335,Z2335⟩,⟨Z3708,(R (R Z7719 u116 116) u119 119),Z3708,Z3708⟩⟩,⟨⟨(R Z718 u70 70),(R Z5938 u119 119),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u96 Z1604 96),(R (R Z6833 u4 4) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2479 112),Z7243,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4782⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z6306,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6913 u70 70) u119 119),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7475 u116 116) u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z5062⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z6532,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2164,(R (R Z7022 u70 70) u116 116),Z2164,Z2164⟩,⟨(R Z3260 u123 123),(R Z7637 u116 116),(R Z3260 u123 123),(R Z3260 u123 123)⟩,Z5263⟩⟩,⟨⟨⟨Z504,Z5727,Z504,Z504⟩,⟨Z1504,(R Z6750 u4 4),Z1504,Z1504⟩,⟨(R u48 Z2352 48),(R (R Z7152 u7 7) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3832,(R Z7746 u123 123),Z3832,Z3832⟩⟩,⟨⟨Z774,(R Z6042 u70 70),Z774,Z774⟩,⟨(R u96 Z1646 96),(R Z6858 u4 4),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2748,(R (R Z7281 u116 116) u123 123),Z2748,Z2748⟩,Z4906⟩,⟨⟨Z1139,Z6357,Z1139,Z1139⟩,⟨Z1958,(R Z6949 u70 70),Z1958,Z1958⟩,⟨Z3073,(R Z7506 u116 116),Z3073,Z3073⟩,Z5095⟩,⟨⟨Z1340,(R Z6616 u119 119),Z1340,Z1340⟩,⟨Z2185,(R Z7041 u7 7),Z2185,Z2185⟩,⟨Z3392,Z7662,Z3392,Z3392⟩,Z5360⟩⟩⟩,⟨⟨⟨⟨(R u66 Z183 66),Z5484,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u83 (R u75 Z1394 75) 83),(R Z6676 u119 119),(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨(R u112 Z2269 112),(R (R Z7080 u7 7) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3515,(R Z7682 u119 119),Z3515,Z3515⟩⟩,⟨⟨(R u75 Z601 75),Z5785,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1532 32),(R (R Z6789 u4 4) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2408 48),(R Z7198 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z4737,(R Z7803 u116 116),Z4737,Z4737⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6121 u7 7),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u66 Z1756 66),(R (R (R Z6879 u4 4) u119 119) u123 123),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7431,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4931⟩,⟨⟨Z1201,Z6463,Z1201,Z1201⟩,⟨(R u112 Z2061 112),(R Z6984 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3155 u117 117),Z7539,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5145⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5576,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1445 96),(R (R Z6716 u4 4) u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,(R Z7113 u7 7),Z2315,Z2315⟩,⟨Z3617,Z7707,Z3617,Z3617⟩⟩,⟨⟨(R Z668 u69 69),Z5849,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1575 32),(R Z6819 u4 4),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2462 48),Z7230,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z4767,(R (R Z7833 u116 116) u119 119),Z4767,Z4767⟩⟩,⟨⟨(R Z1041 u116 116),Z6193,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z6898 u7 7) u70 70),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2958,(R Z7451 u123 123),Z2958,Z2958⟩,Z5002⟩,⟨⟨(R u96 Z1242 96),Z6502,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7010 u70 70) u116 116),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3202,(R (R Z7555 u116 116) u123 123),Z3202,Z3202⟩,Z5186⟩⟩,⟨⟨⟨Z478,Z5679,Z478,Z478⟩,⟨Z1485,(R (R Z6736 u4 4) u7 7),Z1485,Z1485⟩,⟨Z2339,(R (R Z7131 u7 7) u116 116),Z2339,Z2339⟩,⟨Z3758,Z7724,Z3758,Z3758⟩⟩,⟨⟨(R Z723 u70 70),(R Z5963 u4 4),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1608 96),(R (R Z6837 u4 4) u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2483 112),Z7249,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4850⟩,⟨⟨Z1103,Z6312,Z1103,Z1103⟩,⟨Z1930,(R Z6932 u70 70),Z1930,Z1930⟩,⟨(R Z2998 u114 114),(R Z7479 u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5067⟩,⟨⟨Z1312,Z6549,Z1312,Z1312⟩,⟨Z2168,(R (R Z7026 u70 70) u116 116),Z2168,Z2168⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7641 u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5267⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5731,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1508,(R Z6756 u4 4),Z1508,Z1508⟩,⟨(R u48 Z2362 48),(R Z7157 u7 7),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3862,(R Z7752 u123 123),Z3862,Z3862⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6061 u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),(R Z6862 u4 4),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7291,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4911⟩,⟨⟨(R Z1145 u70 70),Z6364,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1976 u70 70),(R Z6954 u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R (R Z3099 u116 116) u123 123),Z7511,(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩,Z5099⟩,⟨⟨Z1348,(R Z6624 u123 123),Z1348,Z1348⟩,⟨Z2189,(R Z7046 u7 7),Z2189,Z2189⟩,⟨Z3399,Z7666,Z3399,Z3399⟩,Z5389⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5414,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1355,(R Z6640 u119 119),Z1355,Z1355⟩,⟨(R u75 Z2228 75),(R (R Z7051 u7 7) u123 123),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3437,(R Z7671 u123 123),Z3437,Z3437⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5747,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1513,(R Z6761 u4 4),Z1513,Z1513⟩,⟨(R u112 Z2378 112),(R Z7166 u7 7),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3875,Z7762,Z3875,Z3875⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6084 u70 70),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),(R Z6868 u4 4),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2776,Z7404,Z2776,Z2776⟩,Z4918⟩,⟨⟨Z1163,(R Z6385 u119 119),Z1163,Z1163⟩,⟨Z2018,(R Z6971 u70 70),Z2018,Z2018⟩,⟨Z3109,(R Z7518 u119 119),Z3109,Z3109⟩,Z5114⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5526,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1414 32),Z6688,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2281 112),(R Z7087 u7 7),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3540,(R Z7687 u123 123),Z3540,Z3540⟩⟩,⟨⟨Z628,Z5801,Z628,Z628⟩,⟨(R u96 Z1547 96),(R Z6795 u4 4),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2430 112),Z7205,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z4744,(R (R Z7813 u119 119) u123 123),Z4744,Z4744⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),(R (R Z6148 u7 7) u116 116),(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R u35 (R u3 Z1783 3) 35),(R (R Z6884 u7 7) u70 70),(R u35 (R u3 Z1783 3) 35),(R u35 (R u3 Z1783 3) 35)⟩,⟨Z2841,Z7439,Z2841,Z2841⟩,Z4936⟩,⟨⟨(R u32 Z1215 32),(R Z6472 u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R Z6989 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3167,(R Z7544 u123 123),Z3167,Z3167⟩,Z5163⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5607,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u96 Z1456 96),(R (R Z6723 u4 4) u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2327,(R Z7118 u7 7),Z2327,Z2327⟩,⟨Z3654,(R Z7712 u116 116),Z3654,Z3654⟩⟩,⟨⟨Z680,Z5862,Z680,Z680⟩,⟨(R u32 Z1581 32),(R (R Z6825 u4 4) u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2472 112),Z7235,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4773,(R (R Z7844 u119 119) u123 123),Z4773,Z4773⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6221,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6905 u70 70),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7465,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5015⟩,⟨⟨Z1255,(R Z6512 u116 116),Z1255,Z1255⟩,⟨Z2145,(R Z7015 u70 70),Z2145,Z2145⟩,⟨Z3210,(R (R Z7562 u119 119) u123 123),Z3210,Z3210⟩,Z5217⟩⟩,⟨⟨⟨(R u66 Z496 66),Z5706,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1497,(R (R (R Z6742 u4 4) u7 7) u116 116),Z1497,Z1497⟩,⟨Z2344,(R Z7136 u7 7),Z2344,Z2344⟩,⟨Z3764,Z7731,Z3764,Z3764⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),(R Z5992 u4 4),(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨(R u32 Z1636 32),(R Z6843 u4 4),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2646,Z7269,Z2646,Z2646⟩,Z4874⟩,⟨⟨Z1119,Z6332,Z1119,Z1119⟩,⟨Z1943,(R Z6939 u70 70),Z1943,Z1943⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7486 u123 123),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5072⟩,⟨⟨Z1330,(R Z6564 u123 123),Z1330,Z1330⟩,⟨Z2176,(R (R Z7031 u70 70) u119 119),Z2176,Z2176⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7647,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5453,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1359,(R Z6656 u116 116),Z1359,Z1359⟩,⟨(R u48 Z2247 48),(R Z7071 u7 7),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3456,(R Z7675 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z588 u11 11),Z5757,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1517,(R Z6781 u4 4),Z1517,Z1517⟩,⟨(R u112 Z2388 112),Z7188,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3879,(R Z7768 u123 123),Z3879,Z3879⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6100 u70 70),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1712,(R (R (R Z6872 u4 4) u116 116) u123 123),Z1712,Z1712⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7409 u123 123),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4923⟩,⟨⟨Z1177,(R Z6396 u123 123),Z1177,Z1177⟩,⟨(R u48 Z2039 48),(R (R Z6976 u70 70) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7524,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5137⟩⟩,⟨⟨⟨Z267,Z5538,Z267,Z267⟩,⟨(R u32 Z1425 32),(R Z6699 u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R (R Z7091 u7 7) u119 119),Z2295,Z2295⟩,⟨Z3572,Z7692,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5816,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1557 96),(R (R Z6800 u4 4) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),Z7210,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4748,(R Z7823 u119 119),Z4748,Z4748⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),(R (R Z6164 u7 7) u123 123),(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨(R u35 Z1821 35),(R (R Z6890 u7 7) u70 70),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2866,Z7443,Z2866,Z2866⟩,Z4959⟩,⟨⟨(R u32 Z1221 32),(R Z6485 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,(R Z6994 u70 70),Z2084,Z2084⟩,⟨Z3181,(R Z7548 u119 119),Z3181,Z3181⟩,Z5173⟩⟩,⟨⟨⟨Z386,Z5652,Z386,Z386⟩,⟨Z1471,(R (R (R Z6727 u4 4) u70 70) u119 119),Z1471,Z1471⟩,⟨Z2332,(R Z7123 u7 7),Z2332,Z2332⟩,⟨Z3672,(R Z7716 u123 123),Z3672,Z3672⟩⟩,⟨⟨Z703,Z5872,Z703,Z703⟩,⟨(R u96 Z1601 96),(R Z6829 u4 4),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2476 112),Z7240,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4778,(R (R Z7851 u119 119) u123 123),Z4778,Z4778⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z6301,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6910 u70 70),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2985,Z7471,Z2985,Z2985⟩,Z5053⟩,⟨⟨Z1281,Z6524,Z1281,Z1281⟩,⟨Z2156,(R Z7019 u70 70),Z2156,Z2156⟩,⟨Z3235,Z7633,Z3235,Z3235⟩,Z5259⟩⟩,⟨⟨⟨Z501,Z5716,Z501,Z501⟩,⟨Z1501,(R (R (R Z6746 u4 4) u7 7) u123 123),Z1501,Z1501⟩,⟨(R u48 Z2349 48),(R Z7149 u7 7),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3829,Z7743,Z3829,Z3829⟩⟩,⟨⟨Z765,(R (R Z6024 u4 4) u123 123),Z765,Z765⟩,⟨(R u96 Z1643 96),(R Z6847 u4 4),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7275,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4903⟩,⟨⟨Z1128,Z6348,Z1128,Z1128⟩,⟨Z1951,(R Z6945 u70 70),Z1951,Z1951⟩,⟨Z3052,Z7502,Z3052,Z3052⟩,Z5090⟩,⟨⟨Z1337,(R Z6608 u116 116),Z1337,Z1337⟩,⟨Z2182,(R (R Z7036 u70 70) u123 123),Z2182,Z2182⟩,⟨Z3335,Z7651,Z3335,Z3335⟩,Z5334⟩⟩⟩,⟨⟨⟨⟨(R u66 Z180 66),Z5469,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R (R Z1385 u11 11) u19 19),(R Z6670 u116 116),(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨(R u48 Z2255 48),(R Z7077 u7 7),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3509,Z7679,Z3509,Z3509⟩⟩,⟨⟨(R u75 Z594 75),Z5776,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1522 32),(R Z6786 u4 4),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2403 48),Z7194,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z4734,Z7800,Z4734,Z4734⟩⟩,⟨⟨(R u66 Z921 66),(R Z6114 u7 7),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6876 u4 4) u123 123),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2796,(R Z7428 u116 116),Z2796,Z2796⟩,Z4928⟩,⟨⟨Z1188,Z6452,Z1188,Z1188⟩,⟨(R u48 Z2048 48),(R (R Z6980 u70 70) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3147,Z7528,Z3147,Z3147⟩,Z5141⟩⟩,⟨⟨⟨Z335,Z5566,Z335,Z335⟩,⟨(R u32 Z1432 32),(R Z6712 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,(R Z7110 u7 7),Z2312,Z2312⟩,⟨Z3614,Z7696,Z3614,Z3614⟩⟩,⟨⟨Z660,Z5836,Z660,Z660⟩,⟨(R u96 Z1561 96),(R (R Z6804 u4 4) u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2456 48),Z7214,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z4758,(R Z7829 u119 119),Z4758,Z4758⟩⟩,⟨⟨(R u83 Z1017 83),Z6180,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R Z1844 u4 4),(R (R (R Z6895 u7 7) u70 70) u116 116),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2891 u116 116) u119 119),Z7448,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z4970⟩,⟨⟨(R u96 Z1236 96),Z6494,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,(R (R Z6999 u70 70) u123 123),Z2110,Z2110⟩,⟨Z3191,(R Z7552 u116 116),Z3191,Z3191⟩,Z5183⟩⟩,⟨⟨⟨Z471,Z5668,Z471,Z471⟩,⟨Z1481,(R (R Z6731 u4 4) u7 7),Z1481,Z1481⟩,⟨Z2336,(R Z7127 u7 7),Z2336,Z2336⟩,⟨Z3710,(R (R Z7721 u116 116) u123 123),Z3710,Z3710⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5956 u4 4) u70 70),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1605 96),(R Z6834 u4 4),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2480 112),(R Z7244 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4803⟩,⟨⟨Z1095,Z6308,Z1095,Z1095⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6914 u70 70),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7476 u116 116),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z5063⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z6541,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2165,(R (R (R Z7023 u70 70) u116 116) u119 119),Z2165,Z2165⟩,⟨(R (R Z3262 u119 119) u123 123),Z7638,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩,Z5264⟩⟩,⟨⟨⟨(R u66 Z505 66),Z5728,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1505,(R Z6752 u4 4),Z1505,Z1505⟩,⟨(R u48 Z2359 48),(R (R Z7154 u7 7) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3859,Z7747,Z3859,Z3859⟩⟩,⟨⟨Z777,(R Z6045 u70 70),Z777,Z777⟩,⟨(R u96 Z1647 96),(R (R Z6859 u4 4) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2749,Z7284,Z2749,Z2749⟩,Z4907⟩,⟨⟨(R Z1142 u70 70),Z6358,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1962,(R Z6951 u70 70),Z1962,Z1962⟩,⟨Z3074,(R Z7508 u119 119),Z3074,Z3074⟩,Z5096⟩,⟨⟨Z1341,Z6617,Z1341,Z1341⟩,⟨Z2186,(R Z7042 u7 7),Z2186,Z2186⟩,⟨Z3394,(R Z7663 u119 119),Z3394,Z3394⟩,Z5362⟩⟩⟩,⟨⟨⟨⟨Z184,Z5488,Z184,Z184⟩,⟨(R u83 Z1397 83),Z6680,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨(R u112 Z2273 112),(R Z7081 u7 7),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3528,(R (R Z7683 u119 119) u123 123),Z3528,Z3528⟩⟩,⟨⟨Z617,Z5787,Z617,Z617⟩,⟨(R u32 Z1533 32),(R Z6790 u4 4),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),Z7199,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z4738,(R (R Z7806 u116 116) u123 123),Z4738,Z4738⟩⟩,⟨⟨(R u83 Z967 83),(R Z6126 u7 7),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6880 u4 4) u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7432 u123 123),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4932⟩,⟨⟨(R u32 Z1203 32),Z6464,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R Z6985 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7540 u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5146⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5580,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),(R (R Z6717 u4 4) u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2316,(R (R Z7114 u7 7) u119 119),Z2316,Z2316⟩,⟨Z3618,(R Z7708 u119 119),Z3618,Z3618⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5852,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),(R Z6821 u4 4),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2464 48),Z7231,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z4768,(R Z7836 u116 116),Z4768,Z4768⟩⟩,⟨⟨Z1042,Z6201,Z1042,Z1042⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R (R Z6899 u7 7) u70 70) u123 123),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2959,Z7452,Z2959,Z2959⟩,Z5004⟩,⟨⟨(R u96 Z1244 96),Z6503,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7011 u70 70),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3205,(R Z7556 u116 116),Z3205,Z3205⟩,Z5189⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5692,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1486,(R (R Z6737 u4 4) u7 7),Z1486,Z1486⟩,⟨Z2340,(R Z7132 u7 7),Z2340,Z2340⟩,⟨Z3759,(R Z7725 u123 123),Z3759,Z3759⟩⟩,⟨⟨Z724,(R Z5964 u4 4),Z724,Z724⟩,⟨(R u32 Z1628 32),(R Z6838 u4 4),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2484 112),Z7250,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4854⟩,⟨⟨Z1105,Z6318,Z1105,Z1105⟩,⟨Z1931,(R Z6934 u70 70),Z1931,Z1931⟩,⟨Z3005,(R Z7481 u123 123),Z3005,Z3005⟩,Z5068⟩,⟨⟨Z1315,Z6552,Z1315,Z1315⟩,⟨Z2169,(R (R Z7027 u70 70) u119 119),Z2169,Z2169⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7642,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5280⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5743,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1509,(R Z6757 u4 4),Z1509,Z1509⟩,⟨(R u48 Z2364 48),(R (R Z7158 u7 7) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3863,Z7753,Z3863,Z3863⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6062 u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),(R (R Z6863 u4 4) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7292 u123 123),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4913⟩,⟨⟨(R Z1146 u70 70),Z6373,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1977,(R (R Z6955 u70 70) u119 119),Z1977,Z1977⟩,⟨(R Z3101 u123 123),Z7512,(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z5100⟩,⟨⟨Z1349,Z6628,Z1349,Z1349⟩,⟨(R u35 Z2191 35),(R (R Z7047 u7 7) u116 116),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3432,(R Z7667 u116 116),Z3432,Z3432⟩,Z5397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5416,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1356,Z6641,Z1356,Z1356⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z7052 u7 7),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3439,Z7672,Z3439,Z3439⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5748,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1514,(R (R Z6762 u4 4) u123 123),Z1514,Z1514⟩,⟨(R u112 Z2385 112),(R (R Z7169 u7 7) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3876,(R (R Z7764 u119 119) u123 123),Z3876,Z3876⟩⟩,⟨⟨Z883,(R (R Z6085 u70 70) u119 119),Z883,Z883⟩,⟨(R u96 Z1656 96),(R (R Z6869 u4 4) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2780,(R Z7405 u116 116),Z2780,Z2780⟩,Z4920⟩,⟨⟨(R Z1172 u7 7),(R Z6387 u119 119),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6972 u70 70),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z3115,(R Z7520 u123 123),Z3115,Z3115⟩,Z5116⟩⟩,⟨⟨⟨Z261,Z5529,Z261,Z261⟩,⟨(R u32 Z1419 32),(R (R Z6696 u119 119) u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R Z7088 u7 7),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3543,Z7689,Z3543,Z3543⟩⟩,⟨⟨Z634,Z5810,Z634,Z634⟩,⟨(R u96 Z1548 96),(R Z6796 u4 4),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),Z7207,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4745,Z7816,Z4745,Z4745⟩⟩,⟨⟨Z989,(R Z6152 u7 7),Z989,Z989⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R Z6886 u7 7) u70 70),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨Z2853,(R Z7440 u119 119),Z2853,Z2853⟩,Z4953⟩,⟨⟨(R u32 Z1216 32),Z6476,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2074 112),(R (R Z6990 u70 70) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3175,Z7545,Z3175,Z3175⟩,Z5164⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z5610,(R (R Z378 u4 4) u7 7),(R (R Z378 u4 4) u7 7)⟩,⟨(R u96 Z1457 96),(R (R Z6724 u4 4) u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2328,(R Z7120 u7 7),Z2328,Z2328⟩,⟨Z3656,Z7713,Z3656,Z3656⟩⟩,⟨⟨Z694,Z5865,Z694,Z694⟩,⟨(R u32 Z1582 32),(R Z6826 u4 4),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2473 112),(R Z7236 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4774,(R Z7846 u123 123),Z4774,Z4774⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6224,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6906 u70 70),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7468 u116 116),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5028⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6514,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2146,(R (R Z7016 u70 70) u116 116),Z2146,Z2146⟩,⟨Z3211,(R Z7563 u119 119),Z3211,Z3211⟩,Z5224⟩⟩,⟨⟨⟨Z497,Z5707,Z497,Z497⟩,⟨Z1498,(R (R Z6743 u4 4) u7 7),Z1498,Z1498⟩,⟨Z2345,(R Z7145 u7 7),Z2345,Z2345⟩,⟨Z3826,(R Z7732 u123 123),Z3826,Z3826⟩⟩,⟨⟨(R u75 Z761 75),(R (R Z6008 u4 4) u116 116),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1637 32),(R (R Z6844 u4 4) u119 119),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2647,Z7271,Z2647,Z2647⟩,Z4875⟩,⟨⟨Z1122,(R Z6336 u119 119),Z1122,Z1122⟩,⟨Z1945,(R (R Z6940 u70 70) u116 116),Z1945,Z1945⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7487,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5082⟩,⟨⟨Z1333,Z6566,Z1333,Z1333⟩,⟨Z2178,(R (R (R Z7032 u70 70) u119 119) u123 123),Z2178,Z2178⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7648 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5306⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u70 70),Z5458,(R (R u66 Z87 66) u70 70),(R (R u66 Z87 66) u70 70)⟩,⟨Z1360,(R (R Z6660 u116 116) u119 119),Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z7072 u7 7),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3460,(R (R Z7676 u116 116) u123 123),Z3460,Z3460⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5760,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1518,(R Z6782 u4 4),Z1518,Z1518⟩,⟨(R u112 Z2389 112),Z7190,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3880,(R Z7797 u116 116),Z3880,Z3880⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6102 u7 7),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1723,(R (R Z6873 u4 4) u116 116),Z1723,Z1723⟩,⟨(R (R Z2785 u114 114) u117 117),Z7410,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4924⟩,⟨⟨(R u83 Z1180 83),Z6397,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u48 Z2041 48),(R Z6977 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7525 u116 116),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5138⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5540,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1426 32),(R Z6700 u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2300,(R (R Z7093 u7 7) u123 123),Z2300,Z2300⟩,⟨Z3589,(R Z7693 u119 119),Z3589,Z3589⟩⟩,⟨⟨Z647,Z5827,Z647,Z647⟩,⟨(R u96 Z1558 96),(R Z6801 u4 4),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),(R Z7211 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4749,(R Z7825 u123 123),Z4749,Z4749⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),(R Z6168 u7 7),(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨(R u35 Z1824 35),(R (R Z6891 u7 7) u70 70),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2882,Z7445,Z2882,Z2882⟩,Z4960⟩,⟨⟨(R u96 Z1229 96),(R Z6488 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6996 u70 70),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3182,Z7549,Z3182,Z3182⟩,Z5175⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5653,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1472,(R (R Z6728 u4 4) u70 70),Z1472,Z1472⟩,⟨Z2333,(R (R Z7124 u7 7) u119 119),Z2333,Z2333⟩,⟨Z3675,Z7717,Z3675,Z3675⟩⟩,⟨⟨Z707,(R Z5879 u70 70),Z707,Z707⟩,⟨(R u96 Z1602 96),(R Z6831 u4 4),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2477 112),Z7241,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4779⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z6302,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6911 u70 70) u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2988,(R Z7472 u123 123),Z2988,Z2988⟩,Z5056⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6528 u123 123),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2159,(R (R Z7020 u70 70) u123 123),Z2159,Z2159⟩,⟨(R (R Z3258 u119 119) u123 123),Z7635,(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩,Z5260⟩⟩,⟨⟨⟨(R u66 Z502 66),Z5720,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1502,(R (R Z6747 u4 4) u7 7),Z1502,Z1502⟩,⟨(R u48 Z2350 48),(R (R Z7150 u7 7) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3830,(R Z7744 u119 119),Z3830,Z3830⟩⟩,⟨⟨(R u75 Z767 75),(R (R Z6029 u7 7) u70 70),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1644 96),(R Z6856 u4 4),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7277,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4904⟩,⟨⟨Z1130,Z6353,Z1130,Z1130⟩,⟨Z1953,(R Z6947 u70 70),Z1953,Z1953⟩,⟨Z3054,Z7504,Z3054,Z3054⟩,Z5091⟩,⟨⟨Z1338,Z6609,Z1338,Z1338⟩,⟨Z2183,(R Z7038 u7 7),Z2183,Z2183⟩,⟨Z3337,Z7660,Z3337,Z3337⟩,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u66 Z181 66),Z5473,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u83 Z1388 83),(R Z6672 u116 116),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u48 Z2259 48),(R (R Z7078 u7 7) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3510,(R Z7680 u123 123),Z3510,Z3510⟩⟩,⟨⟨(R u75 Z595 75),Z5783,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u32 Z1523 32),(R (R Z6787 u4 4) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2404 48),Z7195,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z4735,(R Z7801 u123 123),Z4735,Z4735⟩⟩,⟨⟨(R u66 Z923 66),(R Z6115 u7 7),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1749,(R Z6877 u4 4),Z1749,Z1749⟩,⟨Z2797,Z7429,Z2797,Z2797⟩,Z4929⟩,⟨⟨(R u83 Z1191 83),Z6453,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u48 Z2050 48),(R Z6981 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7529 u123 123),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5143⟩⟩,⟨⟨⟨Z336,Z5573,Z336,Z336⟩,⟨(R u96 Z1440 96),(R (R (R Z6713 u4 4) u7 7) u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,(R Z7111 u7 7),Z2313,Z2313⟩,⟨Z3615,Z7705,Z3615,Z3615⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5841,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),(R Z6805 u4 4),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2457 48),Z7227,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4761,Z7831,Z4761,Z4761⟩⟩,⟨⟨(R u83 Z1021 83),Z6185,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z6896 u7 7) u70 70),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R Z2892 u116 116),(R Z7449 u119 119),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4972⟩,⟨⟨(R u96 Z1238 96),Z6495,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7000 u70 70),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3192,(R (R Z7553 u116 116) u119 119),Z3192,Z3192⟩,Z5184⟩⟩,⟨⟨⟨Z472,Z5669,Z472,Z472⟩,⟨Z1483,(R (R Z6733 u4 4) u7 7),Z1483,Z1483⟩,⟨Z2337,(R Z7129 u7 7),Z2337,Z2337⟩,⟨Z3733,(R Z7722 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z720,(R (R Z5958 u4 4) u7 7),Z720,Z720⟩,⟨(R u96 Z1606 96),(R (R Z6835 u4 4) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2481 112),Z7245,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4812⟩,⟨⟨Z1101,Z6309,Z1101,Z1101⟩,⟨Z1924,(R (R Z6915 u70 70) u123 123),Z1924,Z1924⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7477 u116 116) u123 123),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z5064⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z6544,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2166,(R (R Z7024 u70 70) u116 116),Z2166,Z2166⟩,⟨Z3264,(R Z7639 u119 119),Z3264,Z3264⟩,Z5265⟩⟩,⟨⟨⟨(R Z508 u73 73),Z5729,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1506,(R Z6753 u4 4),Z1506,Z1506⟩,⟨(R u48 Z2360 48),(R Z7155 u7 7),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3860,Z7749,Z3860,Z3860⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6048 u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),(R Z6860 u4 4),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2750,(R Z7285 u123 123),Z2750,Z2750⟩,Z4908⟩,⟨⟨Z1143,Z6361,Z1143,Z1143⟩,⟨(R Z1972 u70 70),(R Z6952 u70 70),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z3075,Z7509,Z3075,Z3075⟩,Z5097⟩,⟨⟨Z1342,(R Z6621 u123 123),Z1342,Z1342⟩,⟨Z2187,(R Z7043 u7 7),Z2187,Z2187⟩,⟨Z3395,Z7664,Z3395,Z3395⟩,Z5372⟩⟩⟩,⟨⟨⟨⟨Z185,Z5497,Z185,Z185⟩,⟨(R u75 Z1398 75),(R Z6684 u123 123),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u112 Z2274 112),(R Z7083 u7 7),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3530,(R Z7684 u119 119),Z3530,Z3530⟩⟩,⟨⟨Z618,Z5788,Z618,Z618⟩,⟨(R u32 Z1534 32),(R (R Z6791 u4 4) u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2427 u175 175),(R Z7200 u123 123),(R Z2427 u175 175),(R Z2427 u175 175)⟩,⟨Z4740,Z7809,Z4740,Z4740⟩⟩,⟨⟨(R u115 (R u83 Z969 83) 115),(R Z6128 u7 7),(R u115 (R u83 Z969 83) 115),(R u115 (R u83 Z969 83) 115)⟩,⟨(R u35 Z1770 35),(R (R Z6881 u4 4) u123 123),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7434,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4933⟩,⟨⟨(R u32 Z1206 32),Z6465,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),(R (R Z6986 u70 70) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7541,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5147⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5585,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),(R (R Z6719 u4 4) u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2318,(R Z7115 u7 7),Z2318,Z2318⟩,⟨Z3619,Z7709,Z3619,Z3619⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5856,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),(R Z6822 u4 4),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2467 48),(R Z7232 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z4769,(R (R (R Z7838 u116 116) u119 119) u123 123),Z4769,Z4769⟩⟩,⟨⟨Z1044,Z6205,Z1044,Z1044⟩,⟨(R Z1870 u116 116),(R (R Z6900 u7 7) u70 70),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2962,Z7461,Z2962,Z2962⟩,Z5005⟩,⟨⟨(R u96 Z1245 96),Z6504,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7012 u70 70) u119 119),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3206,(R Z7557 u119 119),Z3206,Z3206⟩,Z5192⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5701,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1488,(R (R Z6738 u4 4) u7 7),Z1488,Z1488⟩,⟨Z2341,(R (R Z7133 u7 7) u119 119),Z2341,Z2341⟩,⟨Z3761,Z7726,Z3761,Z3761⟩⟩,⟨⟨(R (R Z745 u7 7) u11 11),(R Z5970 u4 4),(R (R Z745 u7 7) u11 11),(R (R Z745 u7 7) u11 11)⟩,⟨(R u32 Z1630 32),(R Z6840 u4 4),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2485 112),Z7252,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4860⟩,⟨⟨Z1114,Z6320,Z1114,Z1114⟩,⟨Z1934,(R Z6935 u70 70),Z1934,Z1934⟩,⟨Z3006,Z7482,Z3006,Z3006⟩,Z5069⟩,⟨⟨Z1316,(R Z6553 u119 119),Z1316,Z1316⟩,⟨Z2170,(R Z7028 u70 70),Z2170,Z2170⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7644,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5293⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5744,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1510,(R (R Z6758 u4 4) u116 116),Z1510,Z1510⟩,⟨(R u112 Z2375 112),(R (R (R Z7159 u7 7) u116 116) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3864,(R (R Z7755 u116 116) u119 119),Z3864,Z3864⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6064 u70 70),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),(R Z6864 u4 4),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7399,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4915⟩,⟨⟨(R Z1147 u70 70),Z6375,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u35 Z1988 35),(R Z6956 u70 70),(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R (R Z3103 u116 116) u123 123),Z7514,(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩,Z5101⟩,⟨⟨Z1351,(R Z6632 u116 116),Z1351,Z1351⟩,⟨Z2201,(R Z7048 u7 7),Z2201,Z2201⟩,⟨Z3433,Z7668,Z3433,Z3433⟩,Z5404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5417,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1357,Z6644,Z1357,Z1357⟩,⟨Z2242,(R Z7068 u7 7),Z2242,Z2242⟩,⟨Z3452,(R Z7673 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5750,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1515,(R Z6763 u4 4),Z1515,Z1515⟩,⟨(R u112 Z2386 112),(R (R Z7170 u7 7) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3877,(R Z7765 u119 119),Z3877,Z3877⟩⟩,⟨⟨Z894,(R Z6092 u70 70),Z894,Z894⟩,⟨(R u96 Z1657 96),(R (R (R Z6870 u4 4) u116 116) u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2781 u114 114) u117 117),Z7406,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4921⟩,⟨⟨(R (R Z1173 u7 7) u19 19),Z6389,(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,⟨(R Z2027 u119 119),(R Z6974 u70 70),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3121,Z7521,Z3121,Z3121⟩,Z5122⟩⟩,⟨⟨⟨Z262,Z5531,Z262,Z262⟩,⟨(R u32 Z1420 32),(R Z6697 u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),(R (R Z7089 u7 7) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3564,Z7690,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5813,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1549 96),(R Z6798 u4 4),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),Z7208,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4746,(R Z7817 u123 123),Z4746,Z4746⟩⟩,⟨⟨Z1002,(R (R Z6156 u7 7) u119 119),Z1002,Z1002⟩,⟨Z1818,(R (R Z6887 u7 7) u70 70),Z1818,Z1818⟩,⟨Z2864,Z7441,Z2864,Z2864⟩,Z4956⟩,⟨⟨(R u32 Z1218 32),(R Z6480 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2076 112),(R Z6991 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3176,(R Z7546 u116 116),Z3176,Z3176⟩,Z5167⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5624,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1458 96),(R (R (R Z6725 u4 4) u70 70) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2329,(R Z7121 u7 7),Z2329,Z2329⟩,⟨Z3658,(R Z7714 u119 119),Z3658,Z3658⟩⟩,⟨⟨Z695,Z5870,Z695,Z695⟩,⟨(R u96 Z1599 96),(R (R Z6827 u4 4) u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2474 112),Z7237,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4775,(R Z7848 u123 123),Z4775,Z4775⟩⟩,⟨⟨Z1070,(R Z6228 u123 123),Z1070,Z1070⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6907 u70 70),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7469,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5036⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6517 u119 119),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2151,(R Z7017 u70 70),Z2151,Z2151⟩,⟨Z3222,(R Z7564 u123 123),Z3222,Z3222⟩,Z5242⟩⟩,⟨⟨⟨Z498,Z5713,Z498,Z498⟩,⟨Z1499,(R (R (R Z6744 u4 4) u7 7) u119 119),Z1499,Z1499⟩,⟨Z2346,(R (R Z7146 u7 7) u116 116),Z2346,Z2346⟩,⟨Z3827,Z7741,Z3827,Z3827⟩⟩,⟨⟨(R u75 Z763 75),(R Z6012 u4 4),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1639 32),(R Z6845 u4 4),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2648,(R Z7272 u116 116),Z2648,Z2648⟩,Z4892⟩,⟨⟨Z1125,Z6340,Z1125,Z1125⟩,⟨Z1948,(R Z6941 u70 70),Z1948,Z1948⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7488 u123 123),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5083⟩,⟨⟨Z1335,Z6568,Z1335,Z1335⟩,⟨Z2179,(R (R Z7033 u70 70) u119 119),Z2179,Z2179⟩,⟨Z3331,Z7649,Z3331,Z3331⟩,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z5459,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1364,(R Z6664 u116 116),Z1364,Z1364⟩,⟨(R u48 Z2253 48),(R Z7075 u7 7),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3462,(R Z7677 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R Z591 u4 4),Z5767,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1520 32),(R Z6783 u4 4),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2390 112),Z7191,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3881,Z7798,Z3881,Z3881⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6110 u7 7),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z6874 u4 4) u119 119),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2786 u114 114),Z7424,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4926⟩,⟨⟨(R u83 Z1185 83),Z6449,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R u48 Z2045 48),(R (R Z6978 u70 70) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7526,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5139⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5541,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1430 32),(R Z6704 u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2306,(R Z7094 u7 7),Z2306,Z2306⟩,⟨Z3594,Z7694,Z3594,Z3594⟩⟩,⟨⟨Z648,Z5830,Z648,Z648⟩,⟨(R u96 Z1559 96),(R (R Z6802 u4 4) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),Z7212,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4751,(R Z7827 u119 119),Z4751,Z4751⟩⟩,⟨⟨(R Z1015 u4 4),Z6177,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1830,(R (R Z6893 u7 7) u70 70),Z1830,Z1830⟩,⟨(R (R Z2887 u116 116) u119 119),Z7446,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,Z4968⟩,⟨⟨(R u96 Z1232 96),Z6492,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z6997 u70 70) u119 119),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3184,(R Z7550 u123 123),Z3184,Z3184⟩,Z5181⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5659,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1474,(R (R (R Z6729 u4 4) u70 70) u123 123),Z1474,Z1474⟩,⟨Z2334,(R Z7125 u7 7),Z2334,Z2334⟩,⟨Z3707,(R Z7718 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z716,Z5887,Z716,Z716⟩,⟨(R u96 Z1603 96),(R Z6832 u4 4),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2478 112),(R Z7242 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4780⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z6304,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6912 u70 70),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2991,Z7473,Z2991,Z2991⟩,Z5058⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z6530,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2162,(R Z7021 u70 70),Z2162,Z2162⟩,⟨(R (R Z3259 u119 119) u123 123),Z7636,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩,Z5261⟩⟩,⟨⟨⟨(R u66 Z503 66),Z5724,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1503,(R Z6749 u4 4),Z1503,Z1503⟩,⟨(R u48 Z2351 48),(R Z7151 u7 7),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3831,Z7745,Z3831,Z3831⟩⟩,⟨⟨(R u75 Z768 75),(R Z6041 u70 70),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1645 96),(R (R Z6857 u4 4) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2734,(R Z7280 u116 116),Z2734,Z2734⟩,Z4905⟩,⟨⟨Z1134,Z6356,Z1134,Z1134⟩,⟨Z1956,(R Z6948 u70 70),Z1956,Z1956⟩,⟨Z3060,Z7505,Z3060,Z3060⟩,Z5092⟩,⟨⟨Z1339,Z6612,Z1339,Z1339⟩,⟨Z2184,(R Z7039 u7 7),Z2184,Z2184⟩,⟨Z3339,(R Z7661 u116 116),Z3339,Z3339⟩,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u66 Z182 66),Z5480,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u75 Z1389 75),(R Z6673 u119 119),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u48 Z2261 48),(R Z7079 u7 7),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3512,Z7681,Z3512,Z3512⟩⟩,⟨⟨(R u75 Z600 75),Z5784,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1530 32),(R Z6788 u4 4),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2405 48),(R Z7196 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z4736,Z7802,Z4736,Z4736⟩⟩,⟨⟨(R u66 Z926 66),(R Z6116 u7 7),(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u66 Z1751 66),(R (R Z6878 u4 4) u119 119),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨Z2807,(R Z7430 u119 119),Z2807,Z2807⟩,Z4930⟩,⟨⟨(R Z1198 u119 119),Z6456,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2058 112),(R Z6982 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7530,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5144⟩⟩,⟨⟨⟨Z346,Z5574,Z346,Z346⟩,⟨(R u96 Z1444 96),(R (R Z6714 u4 4) u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,(R (R Z7112 u7 7) u116 116),Z2314,Z2314⟩,⟨Z3616,(R Z7706 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5842,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),(R Z6818 u4 4),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2460 48),Z7228,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z4763,(R Z7832 u123 123),Z4763,Z4763⟩⟩,⟨⟨(R u83 Z1023 83),Z6190,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R (R Z6897 u7 7) u70 70) u119 119),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2946,Z7450,Z2946,Z2946⟩,Z5001⟩,⟨⟨(R u96 Z1241 96),Z6501,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7009 u70 70),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3193,(R Z7554 u116 116),Z3193,Z3193⟩,Z5185⟩⟩,⟨⟨⟨Z475,Z5671,Z475,Z475⟩,⟨Z1484,(R (R Z6734 u4 4) u7 7),Z1484,Z1484⟩,⟨Z2338,(R Z7130 u7 7),Z2338,Z2338⟩,⟨Z3735,(R Z7723 u119 119),Z3735,Z3735⟩⟩,⟨⟨(R Z721 u70 70),(R Z5961 u4 4),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1607 96),(R Z6836 u4 4),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2482 112),Z7247,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4848⟩,⟨⟨Z1102,Z6311,Z1102,Z1102⟩,⟨Z1927,(R Z6916 u70 70),Z1927,Z1927⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7478 u116 116),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z5066⟩,⟨⟨Z1307,(R Z6548 u116 116),Z1307,Z1307⟩,⟨Z2167,(R (R (R Z7025 u70 70) u116 116) u123 123),Z2167,Z2167⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7640,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5266⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5730,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1507,(R Z6754 u4 4),Z1507,Z1507⟩,⟨(R u48 Z2361 48),(R (R Z7156 u7 7) u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3861,Z7751,Z3861,Z3861⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6058 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),(R (R Z6861 u4 4) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2754,(R Z7290 u123 123),Z2754,Z2754⟩,Z4910⟩,⟨⟨(R Z1144 u70 70),Z6362,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1974 u70 70),(R (R Z6953 u70 70) u116 116),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z3078,(R Z7510 u123 123),Z3078,Z3078⟩,Z5098⟩,⟨⟨Z1343,(R Z6623 u123 123),Z1343,Z1343⟩,⟨Z2188,(R Z7045 u7 7),Z2188,Z2188⟩,⟨Z3397,(R Z7665 u123 123),Z3397,Z3397⟩,Z5381⟩⟩⟩,⟨⟨⟨⟨Z186,Z5505,Z186,Z186⟩,⟨(R u83 (R u75 Z1400 75) 83),Z6685,(R u83 (R u75 Z1400 75) 83),(R u83 (R u75 Z1400 75) 83)⟩,⟨(R u112 Z2275 112),(R Z7084 u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3531,(R Z7685 u123 123),Z3531,Z3531⟩⟩,⟨⟨Z621,Z5792,Z621,Z621⟩,⟨(R u32 Z1535 32),(R Z6792 u4 4),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2428 112),Z7203,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z4741,(R Z7810 u123 123),Z4741,Z4741⟩⟩,⟨⟨(R u115 (R u83 Z971 83) 115),(R Z6140 u7 7),(R u115 (R u83 Z971 83) 115),(R u115 (R u83 Z971 83) 115)⟩,⟨(R u35 (R u3 Z1772 3) 35),(R Z6882 u4 4),(R u35 (R u3 Z1772 3) 35),(R u35 (R u3 Z1772 3) 35)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7437,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4934⟩,⟨⟨(R u32 Z1209 32),Z6468,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),(R Z6987 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3158,(R Z7542 u119 119),Z3158,Z3158⟩,Z5156⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5586,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),(R (R Z6720 u4 4) u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2319,(R (R Z7116 u7 7) u123 123),Z2319,Z2319⟩,⟨Z3620,(R Z7710 u123 123),Z3620,Z3620⟩⟩,⟨⟨Z671,Z5857,Z671,Z671⟩,⟨(R u32 Z1578 32),(R (R Z6823 u4 4) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2469 48),Z7233,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z4770,(R (R Z7839 u116 116) u119 119),Z4770,Z4770⟩⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z6208,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1871,(R Z6902 u70 70),Z1871,Z1871⟩,⟨Z2965,(R Z7462 u116 116),Z2965,Z2965⟩,Z5006⟩,⟨⟨(R u96 Z1247 96),Z6508,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z7013 u70 70),Z2136,Z2136⟩,⟨Z3207,(R Z7559 u123 123),Z3207,Z3207⟩,Z5203⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5702,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1489,(R (R Z6740 u4 4) u7 7),Z1489,Z1489⟩,⟨Z2342,(R Z7134 u7 7),Z2342,Z2342⟩,⟨Z3762,(R Z7727 u119 119),Z3762,Z3762⟩⟩,⟨⟨(R Z747 u11 11),(R Z5981 u4 4),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1633 32),(R Z6841 u4 4),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2487 112),Z7256,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4862⟩,⟨⟨Z1115,(R Z6328 u116 116),Z1115,Z1115⟩,⟨Z1937,(R Z6936 u70 70),Z1937,Z1937⟩,⟨Z3009,(R (R Z7484 u119 119) u123 123),Z3009,Z3009⟩,Z5070⟩,⟨⟨Z1317,(R Z6556 u119 119),Z1317,Z1317⟩,⟨Z2171,(R (R Z7029 u70 70) u123 123),Z2171,Z2171⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7645,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5303⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5745,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1511,(R Z6759 u4 4),Z1511,Z1511⟩,⟨(R u112 Z2376 112),(R (R (R Z7161 u7 7) u116 116) u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3873,(R Z7759 u119 119),Z3873,Z3873⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6080 u70 70) u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),(R (R Z6865 u4 4) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2774,Z7400,Z2774,Z2774⟩,Z4916⟩,⟨⟨Z1148,(R Z6380 u116 116),Z1148,Z1148⟩,⟨(R u35 Z1989 35),(R (R Z6957 u70 70) u123 123),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z3105,Z7515,Z3105,Z3105⟩,Z5109⟩,⟨⟨Z1352,Z6633,Z1352,Z1352⟩,⟨(R u35 Z2203 35),(R (R Z7049 u7 7) u119 119),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3434,(R Z7669 u119 119),Z3434,Z3434⟩,Z5405⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24889 ok24889)
