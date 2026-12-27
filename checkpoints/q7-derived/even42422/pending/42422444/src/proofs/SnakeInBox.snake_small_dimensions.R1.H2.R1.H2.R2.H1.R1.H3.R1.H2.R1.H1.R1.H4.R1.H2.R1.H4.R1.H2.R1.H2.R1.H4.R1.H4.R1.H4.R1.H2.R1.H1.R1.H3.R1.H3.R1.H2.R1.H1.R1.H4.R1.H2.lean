import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s28988 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 5829873768000938803216) (lf 2113540) (lf 2113540)) (node (lf 8560081976655523119240) (lf 1071947981584711718) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7315497029) (lf 8781532969282489057306) (lf 7315497029) (lf 7315497029)) (lf 139104127639757)) (node (node (lf 3020136465) (lf 7896107267041817853976) (lf 3020136465) (lf 3020136465)) (node (lf 64325255864357) (lf 8781397851398063046664) (lf 64325255864357) (lf 64325255864357)) (node (lf 119861130453186) (lf 1062939679798427684) (lf 119861130453186) (lf 119861130453186)) (lf 113643749955257345633878072)) (node (node (lf 1252030385236410391) (lf 8043564129339985739806) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107357) (lf 882783600075374606) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 1044943972986585158) (lf 67626072694811) (lf 67626072694811)) (lf 3522833)) (node (node (lf 8191210140627843104918) (lf 1062938031873163272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 9224416953340374351892) (lf 1630279) (lf 1630279)) (lf 1777873) (lf 3457359))) (node (node (node (lf 2483200005) (lf 7895918111459421437968) (lf 2483200005) (lf 2483200005)) (node (lf 7315234853) (lf 1044946175029739594) (lf 7315234853) (lf 7315234853)) (node (lf 61028197523471) (lf 945840591928442906) (lf 61028197523471) (lf 61028197523471)) (lf 9298226494919463764140)) (node (node (lf 1216014783430656015) (lf 6641584557038233780252) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 101717107859607) (lf 945830696323792904) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 9224263840848648126502) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727732019293)) (node (node (lf 84628054252200188107194376) (lf 7600977379558972555294) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 1044913186661007374) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 1071967769774112842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359007)) (node (node (lf 1315079681447600132) (lf 725162013311025172) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1646665) (lf 8781388851895389683734) (lf 1646665) (lf 1646665)) (lf 15369543845) (lf 3309929))) (node (node (node (lf 13355835527) (lf 7896107262643771342864) (lf 13355835527) (lf 13355835527)) (node (lf 16040468655) (lf 6051171642093026263048) (lf 16040468655) (lf 16040468655)) (node (lf 122609439662223) (lf 8560036937906308562980) (lf 122609439662223) (lf 122609439662223)) (lf 111225898279995991998988336)) (node (node (lf 82209907429036952849072136) (lf 8043564128240474112028) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 675618017215954958) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 9224434977634488516646) (lf 122609976631447) (lf 122609976631447)) (lf 1056893)) (node (node (lf 1270064574955225115) (lf 9298059825442386935848) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564849) (lf 7305649324896429572116) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 9224444023316650246252) (lf 16980353237) (lf 16980353237)) (lf 3522857)) (node (node (lf 161631833489447) (lf 909815645481811990) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147913) (lf 9224263832052555104278) (lf 128106595147913) (lf 128106595147913)) (lf 1621361843598065704) (lf 3252619))) (node (node (node (lf 9740205152083657170948) (lf 6862900447727854010392) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879702673) (lf 7305604282303086018568) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 8781541981979301953572) (lf 14027432137) (lf 14027432137)) (lf 8389566517)) (node (node (lf 10182981059645284720644) (lf 7527172387765978988572) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564859) (lf 8560027918612425900046) (lf 1564859) (lf 1564859)) (node (lf 16711885015) (lf 9224416979728653418564) (lf 16711885015) (lf 16711885015)) (lf 3547567)) (node (node (lf 990895282853224602) (lf 88519813898248) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459208065542299652) (lf 8560172037099036901396) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1827023) (lf 3342661)) (node (node (lf 89464347826477860678565896) (lf 88521021751322) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 181424653697099) (lf 738675009069023258) (lf 181424653697099) (lf 181424653697099)) (lf 15906726091) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 6862891436130552741904) (lf 1138823) (lf 1138823)) (node (lf 12550791341) (lf 909834887673495620) (lf 12550791341) (lf 12550791341)) (node (lf 130305886871749) (lf 7748524308352129875994) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823917)) (node (node (lf 5167751197) (lf 6641539521041959993372) (lf 5167751197) (lf 5167751197)) (node (lf 12416622741) (lf 7748515291257270468616) (lf 12416622741) (lf 12416622741)) (node (lf 64327135158293) (lf 1125990074984333348) (lf 64327135158293) (lf 64327135158293)) (lf 2056315)) (node (node (lf 118209782161559) (lf 8043600158137004769310) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 891790799330131982) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 9224444002425929318470) (lf 121510733439131) (lf 121510733439131)) (lf 3211543)) (node (node (lf 270367) (lf 725160913396727822) (lf 270367) (lf 270367)) (node (lf 179225630408775) (lf 9224443974938138624020) (lf 179225630408775) (lf 179225630408775)) (lf 1892581) (lf 3424599))) (node (node (node (lf 11074084997) (lf 7895963147455695224848) (lf 11074084997) (lf 11074084997)) (node (lf 15906218149) (lf 1126010968322555978) (lf 15906218149) (lf 15906218149)) (node (lf 131405666967755) (lf 1044919783730774042) (lf 131405666967755) (lf 131405666967755)) (lf 1648379043718479918)) (node (node (lf 113810124955787) (lf 8043537106642709839900) (lf 113810124955787) (lf 113810124955787)) (node (lf 1564855) (lf 1062924286635638792) (lf 1564855) (lf 1564855)) (node (lf 990910679573102740) (lf 8781559997477323096102) (lf 990910679573102740) (lf 990910679573102740)) (lf 114852675792889672658288700)) (node (node (lf 101715094446217) (lf 9298113863140357341214) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564847) (lf 1071934784425279502) (lf 1564847) (lf 1564847)) (node (lf 6241869909) (lf 1044950570056351826) (lf 6241869909) (lf 6241869909)) (lf 3227941)) (node (node (lf 125906229469349) (lf 882794047583322132) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 7748380190965030502422) (lf 44535120453641) (lf 44535120453641)) (lf 15638257863) (lf 3309933))) (node (node (node (lf 7305658333200028598407) (lf 7822347307946563190800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419407) (lf 8559928836122088685576) (lf 11745419407) (lf 11745419407)) (node (lf 8781587041621250719886) (lf 7305793448880598712356) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 132507192074417)) (node (node (lf 114910844559497) (lf 6863008536317934354460) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622745) (lf 7231817309306648477710) (lf 12416622745) (lf 12416622745)) (node (lf 14967038151) (lf 7748524331441874059332) (lf 14967038151) (lf 14967038151)) (lf 3187075)) (node (node (lf 120409073901723) (lf 7527172396562072010796) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548449) (lf 738671710534139924) (lf 1548449) (lf 1548449)) (lf 6376087639) (lf 3350935)) (node (node (lf 819750800968704134) (lf 1071945232067444758) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119310502109321) (lf 9224317875248083648534) (lf 119310502109321) (lf 119310502109321)) (lf 128108474212521) (lf 3449251))) (node (node (node (lf 7379454313395251101828) (lf 6641584554839210524696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174686381) (lf 693629117190586376) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 8560199067492894195748) (lf 14027399313) (lf 14027399313)) (lf 68727329169461)) (node (node (lf 117110136348821) (lf 8043735265026314502172) (lf 117110136348821) (lf 117110136348821)) (node (lf 16845856923) (lf 7231871352502177021966) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 9224444001326417690692) (lf 14564368537) (lf 14564368537)) (lf 3326217)) (node (node (lf 34636696870935) (lf 137449759055994) (lf 34636696870935) (lf 34636696870935)) (node (lf 125907840344261) (lf 8560181044298291658772) (lf 125907840344261) (lf 125907840344261)) (lf 778329) (lf 3260743)) (node (node (lf 128104447402149) (lf 891802896977936420) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410282221707) (lf 7453232287984164061210) (lf 120410282221707) (lf 120410282221707)) (lf 1958123) (lf 954870333855924252)))) (node (node (node (node (lf 1089541) (lf 7895909104260166680592) (lf 1089541) (lf 1089541)) (node (lf 15772115119) (lf 1071964474259128388) (lf 15772115119) (lf 15772115119)) (node (lf 8707854109071898132676) (lf 7748542322750639390746) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127590605)) (node (node (lf 1207006484530167812) (lf 7526983236581629083676) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 101716973625493) (lf 891787500795248648) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 8781532975879558823974) (lf 119311307530437) (lf 119311307530437)) (lf 16846250203)) (node (node (lf 963870386419859607) (lf 7822257243650597011486) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341807) (lf 909805197839646734) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 945866980207509578) (lf 122610245066907) (lf 122610245066907)) (lf 3424537)) (node (node (lf 1319069) (lf 747686058359308302) (lf 1319069) (lf 1319069)) (node (lf 127007486189767) (lf 693636813771980822) (lf 127007486189767) (lf 127007486189767)) (lf 1892547) (lf 3408225))) (node (node (node (lf 13221798021) (lf 7600833256674315042832) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877965025444) (lf 1126015364221583442) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 131405666967695) (lf 9224434971037418749978) (lf 131405666967695) (lf 131405666967695)) (lf 16175194319)) (node (node (lf 7600842263877932630150) (lf 7379472334386467536924) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282290327) (lf 6051198666989325418510) (lf 12282290327) (lf 12282290327)) (node (lf 12617996333166656897046) (lf 8707809049979369701414) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 139104999932092)) (node (node (lf 7969822190145161576584) (lf 9298140884738121613342) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516145) (lf 9224047658170929299476) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 9224435001823744327762) (lf 8389369941) (lf 8389369941)) (lf 3162407)) (node (node (lf 1026919682631073957) (lf 1044923634168954900) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485877768) (lf 7305793441184017317910) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040911015) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 6346382606463792283672) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040452239) (lf 6124985639985762959368) (lf 16040452239) (lf 16040452239)) (node (lf 5436465169) (lf 8707745998485074772004) (lf 5436465169) (lf 5436465169)) (lf 1085498367650955440)) (node (node (lf 1220629) (lf 7527109337371195686940) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 8707556835206096961550) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 8560199085085080240196) (lf 5973401625) (lf 5973401625)) (lf 3260675)) (node (node (lf 981886983818403978) (lf 7896107283534492270646) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 855787295642878112) (lf 7453232284685629177876) (lf 855787295642878112) (lf 855787295642878112)) (lf 6375989279) (lf 3473729)) (node (node (lf 1035927981531652230) (lf 747686059164614682) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769540) (lf 6125057707475405668378) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 10403045515) (lf 7895963151853741735960) (lf 10403045515) (lf 10403045515)) (node (lf 12550856885) (lf 7453223270889304653832) (lf 12550856885) (lf 12550856885)) (node (lf 5839167571) (lf 8560235096289913225252) (lf 5839167571) (lf 5839167571)) (lf 1892567)) (node (node (lf 954862087519273109) (lf 9298140883638609985564) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4094124061) (lf 8560036925811680657422) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 8707773038774536716358) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 52231030431771) (lf 725164211529007112) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377247941) (lf 8560199058696801173524) (lf 125908377247941) (lf 125908377247941)) (lf 106390194915959185433296928) (lf 3490121)) (node (node (lf 97318121808009) (lf 90170758955044) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058123378647646346) (lf 8781397861293667696666) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1941613) (lf 5829855753602429288464)))) (node (node (node (node (lf 4630585349) (lf 6862900443329807499280) (lf 4630585349) (lf 4630585349)) (node (lf 128655344107658) (lf 945864784204152902) (lf 128655344107658) (lf 128655344107658)) (node (lf 1695823) (lf 9224281848650087874586) (lf 1695823) (lf 1695823)) (lf 9298240007368016167116)) (node (node (lf 43433863553039) (lf 8043492070646436053020) (lf 43433863553039) (lf 43433863553039)) (node (lf 1396149973103861782) (lf 909801899304763400) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 117112149942421) (lf 7748524314949199642662) (lf 117112149942421) (lf 117112149942421)) (lf 2072701)) (node (node (lf 13745439023113) (lf 9150422816960100646942) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 945833994858676238) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 1044946172009840714) (lf 138003407855771) (lf 138003407855771)) (lf 3162395)) (node (node (lf 29140078370853) (lf 945844441963970574) (lf 29140078370853) (lf 29140078370853)) (node (lf 7896134315035445444742) (lf 7305649325995941199894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15638241477) (lf 3514795))) (node (node (node (lf 11208302727) (lf 7822230214356251344912) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 1126027460996972648) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491851) (lf 7231871364596804927524) (lf 131406606491851) (lf 131406606491851)) (lf 16040714415)) (node (node (lf 1187857) (lf 6715398554930970476572) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 666610817961197582) (lf 3825541145) (lf 3825541145)) (node (lf 14564384967) (lf 1044926380800540710) (lf 14564384967) (lf 14564384967)) (lf 16846282943)) (node (node (lf 50029859676187) (lf 7527172394363048755240) (lf 50029859676187) (lf 50029859676187)) (node (lf 1056817) (lf 693635714260353044) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 1062977063193772136) (lf 14832853197) (lf 14832853197)) (lf 3326247)) (node (node (lf 1368103) (lf 738678859641421846) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 7748524306153106620438) (lf 128106595147973) (lf 128106595147973)) (lf 1908841) (lf 3457393))) (node (node (node (lf 40134926082057) (lf 7895909108658213191704) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670225) (lf 666607519426314248) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 7453376408669798318116) (lf 14027448525) (lf 14027448525)) (lf 1007699)) (node (node (lf 46732801155093) (lf 8043618171436002656284) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414197357364871227) (lf 7231862345302922264590) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 5973286937) (lf 8781596042767016542276) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 4093878299) (lf 8043744288718243676218) (lf 4093878299) (lf 4093878299)) (node (lf 1728707) (lf 9224119715764967358484) (lf 1728707) (lf 1728707)) (lf 14967070879) (lf 3178821)) (node (node (lf 57727112241161) (lf 945844442769276954) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 7748371185964799000602) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150666052579047833768) (lf 3441021))) (node (node (node (lf 13624369291) (lf 7600842268271616311320) (lf 13624369291) (lf 13624369291)) (node (lf 1523892) (lf 738665113464373256) (lf 1523892) (lf 1523892)) (node (lf 120410953392339) (lf 8781695104366632828964) (lf 120410953392339) (lf 120410953392339)) (lf 136354878636214)) (node (node (lf 30238650343447) (lf 6862963501421172195358) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 9224119712466432475150) (lf 8389107757) (lf 8389107757)) (node (lf 52232909840411) (lf 945864781184254022) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 87421577519247) (lf 891801246032773128) (lf 87421577519247) (lf 87421577519247)) (node (lf 7822338331541218279556) (lf 8781596016378737475604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1826977) (lf 3260747)) (node (node (lf 128104447385737) (lf 909818394999078950) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167996997) (lf 7453367395972985421850) (lf 5167996997) (lf 5167996997)) (lf 1639371844329504812) (lf 7600743184681767469072))))) (node (node (node (node (node (lf 1106053) (lf 6198808649475800924176) (lf 1106053) (lf 1106053)) (node (lf 8560118005452542083208) (lf 91270270582822) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082885) (lf 882790197145141274) (lf 114912724082885) (lf 114912724082885)) (lf 139104127639725)) (node (node (lf 5167620113) (lf 6198817663272125448220) (lf 5167620113) (lf 5167620113)) (node (lf 33538661720085) (lf 747672312719130632) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 9224434976534976888868) (lf 1744981) (lf 1744981)) (lf 16712016089)) (node (node (lf 1252047977422454807) (lf 6862999530218191224862) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091067) (lf 9224254820455253835790) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 9224416980828165046342) (lf 67626072629275) (lf 67626072629275)) (lf 3178773)) (node (node (lf 8191210140627843104910) (lf 1071945231127920648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 1062930883705405460) (lf 47834058006599) (lf 47834058006599)) (lf 1777825) (lf 3277139))) (node (node (node (lf 4630683653) (lf 8043492064049366286352) (lf 4630683653) (lf 4630683653)) (node (lf 11879686309) (lf 1062960573539254346) (lf 11879686309) (lf 11879686309)) (node (lf 100948774286038799349235726) (lf 9224317877447106904090) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9298240007367613317292)) (node (node (lf 1216014783430770703) (lf 6862945485923151052828) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639143) (lf 9224317867551502254088) (lf 12416639143) (lf 12416639143)) (node (lf 990910679573217428) (lf 7748542329347709157414) (lf 990910679573217428) (lf 990910679573217428)) (lf 68727732019261)) (node (node (lf 84122774184073) (lf 8043699237328807100446) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 9224416950041839468558) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 9224444004624952574026) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490079)) (node (node (lf 99517413531813) (lf 725164212334313492) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964805) (lf 738672810045767702) (lf 48933166964805) (lf 48933166964805)) (lf 1062977070777794724) (lf 3342697))) (node (node (node (lf 11208417415) (lf 7600977371862391160848) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221927) (lf 7231763262812585050120) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532684431) (lf 8781397866791225835556) (lf 131405532684431) (lf 131405532684431)) (lf 111225898279995991730552880)) (node (node (lf 97316511015049) (lf 6862999529118679597084) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639129) (lf 9224047654872394416142) (lf 12416639129) (lf 12416639129)) (node (lf 14430134471) (lf 1071947978564812838) (lf 14430134471) (lf 14430134471)) (lf 1056889)) (node (node (lf 1270064576834273307) (lf 8043699242826365239336) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564833) (lf 7453223277486374420500) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 1126029657402933356) (lf 14832803997) (lf 14832803997)) (lf 3506479)) (node (node (lf 161631833538599) (lf 945844442500841494) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035269) (lf 909809595886157846) (lf 128107132035269) (lf 128107132035269)) (lf 132506789404841) (lf 3375481))) (node (node (node (lf 110510650499205) (lf 7379409281792660979736) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174686383) (lf 7453178234893030866952) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 891802893958037540) (lf 16174948557) (lf 16174948557)) (lf 7852433461)) (node (node (lf 10182981059645553156100) (lf 8043681221830785957916) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16845889723) (lf 8781388847497343172622) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 1062957271984472132) (lf 14564384921) (lf 14564384921)) (lf 3178761)) (node (node (lf 990895282853224596) (lf 88520216551438) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1459212463588810756) (lf 882786898610257940) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 14966972575) (lf 3162439)) (node (node (lf 97318121824421) (lf 1125988427864424474) (lf 97318121824421) (lf 97318121824421)) (node (lf 181425459003467) (lf 9224110711864247484442) (lf 181425459003467) (lf 181425459003467)) (lf 1941739) (lf 878287698908119056)))) (node (node (node (node (lf 1597575) (lf 7379400270195359711248) (lf 1597575) (lf 1597575)) (node (lf 12550774923) (lf 945863684692525124) (lf 12550774923) (lf 12550774923)) (node (lf 130306960629963) (lf 8560181047596826542106) (lf 130306960629963) (lf 130306960629963)) (lf 139104396091597)) (node (node (lf 1206988891270283268) (lf 6715326497336932417564) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 12685058213) (lf 9224254817156718952456) (lf 12685058213) (lf 12685058213)) (node (lf 51132995510293) (lf 7305793449980110340134) (lf 51132995510293) (lf 51132995510293)) (lf 8389615707)) (node (node (lf 118209782210711) (lf 7379535385880762466334) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 9224263827654508593166) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 1126008766682005574) (lf 121510733373595) (lf 121510733373595)) (lf 3277079)) (node (node (lf 270361) (lf 725162012908371982) (lf 270361) (lf 270361)) (node (lf 179226167279687) (lf 1125981278891311124) (lf 179226167279687) (lf 179226167279687)) (lf 1925349) (lf 3539287))) (node (node (node (lf 13221568645) (lf 8043537100045640073232) (lf 13221568645) (lf 13221568645)) (node (lf 15906349229) (lf 1044950573076250706) (lf 15906349229) (lf 15906349229)) (node (lf 114912858300559) (lf 9224416956638909235226) (lf 114912858300559) (lf 114912858300559)) (lf 201218077605934)) (node (node (lf 113811198697607) (lf 9297915703657241051164) (lf 113811198697607) (lf 113811198697607)) (node (lf 12282290327) (lf 1071931485890396168) (lf 12282290327) (lf 12282290327)) (node (lf 1761367) (lf 909818391979180070) (lf 1761367) (lf 1761367)) (lf 114852675792889672121417788)) (node (node (lf 6789122479188201341064) (lf 8043744273325080887326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564831) (lf 9224443971639603740686) (lf 1564831) (lf 1564831)) (node (lf 6241869901) (lf 9224416987425234813010) (lf 6241869901) (lf 6241869901)) (lf 3260709)) (node (node (lf 99517413499013) (lf 891801246838079508) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 8781397859094644441110) (lf 57729259986953) (lf 57729259986953)) (lf 15638257831) (lf 3342701))) (node (node (node (lf 1122313) (lf 8043708236831480463376) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 639585921662042120) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297806) (lf 7453367401470543560740) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507191877809)) (node (node (lf 936836693155233928) (lf 7896026204447548293148) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16711622837) (lf 7453178238191565750286) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 891820486144081988) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 837756402579759242) (lf 8043618181331607306286) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1515697) (lf 9224110708565712601108) (lf 1515697) (lf 1515697)) (lf 6376087631) (lf 3375425)) (node (node (lf 1035927981531660455) (lf 88520753315862) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128106595131529) (lf 1044917584707518486) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803273) (lf 3473785))) (node (node (node (lf 7379454317793297612932) (lf 6862945483724127797272) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879653521) (lf 9224065665972369047560) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 8781559996377811468324) (lf 16174948497) (lf 16174948497)) (lf 2040039)) (node (node (lf 117110136283269) (lf 8043744272225569259548) (lf 117110136283269) (lf 117110136283269)) (node (lf 16845856923) (lf 7305658328797149446158) (lf 16845856923) (lf 16845856923)) (node (lf 16711885001) (lf 1126007667170377796) (lf 16711885001) (lf 16711885001)) (lf 3178765)) (node (node (lf 52228882915351) (lf 725157614459142152) (lf 52228882915351) (lf 52228882915351)) (node (lf 112713432342661) (lf 8707754996888236507156) (lf 112713432342661) (lf 112713432342661)) (lf 778321) (lf 3293511)) (node (node (lf 128104984289447) (lf 909817295487451172) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058124478226456770) (lf 7748380193164053757978) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16846250187) (lf 981891931620196380)))) (node (node (node (node (lf 73733) (lf 8043483056850111528976) (lf 73733) (lf 73733)) (node (lf 102266259734666) (lf 107762944999492) (lf 102266259734666) (lf 102266259734666)) (node (lf 990906280989769924) (lf 8560199061995336056858) (lf 990906280989769924) (lf 990906280989769924)) (lf 139104127590573)) (node (node (lf 1171471) (lf 7600770212876601507868) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 9224263824355973709832) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 882796794214907942) (lf 119311307530389) (lf 119311307530389)) (lf 16846250171)) (node (node (lf 963870386017198214) (lf 7896044219945569435678) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228341791) (lf 9224281842053018107918) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 9224317903835385970762) (lf 122610245001371) (lf 122610245001371)) (lf 3473689)) (node (node (lf 1319065) (lf 882794047180668942) (lf 1319065) (lf 1319065)) (node (lf 113812943986823) (lf 9224065673668950442006) (lf 113812943986823) (lf 113812943986823)) (lf 1925315) (lf 3440993))) (node (node (node (lf 882795696851320965) (lf 7822194185559232315408) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1433647) (lf 1062977066213671016) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 1071941381495046170) (lf 122609439695047) (lf 122609439695047)) (lf 16175194287)) (node (node (lf 7600842271574581174410) (lf 7822194192156302082076) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825655833) (lf 6124985643284297842702) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 8781596026274342125606) (lf 119311441748167) (lf 119311441748167)) (lf 1139548160517701820)) (node (node (lf 7969822190145161560200) (lf 7379472340983537303592) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1056831) (lf 6125012668180596998164) (lf 1056831) (lf 1056831)) (node (lf 8389369933) (lf 1071972167820623954) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 1026915284316102788) (lf 1062938032678469652) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 99135754527527676485861384) (lf 7453367393773962166294) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1892551) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 6641530511643681980440) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959783715618958) (lf 7231790284410349322248) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448785) (lf 8781532974780047196196) (lf 5436448785) (lf 5436448785)) (lf 1085497268139327664)) (node (node (lf 15944596496389) (lf 7600896313666168111132) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 693632415725469710) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 8781560013969997512772) (lf 5973385289) (lf 5973385289)) (lf 3293443)) (node (node (lf 981886983952621706) (lf 8043681238323460374586) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1614019) (lf 7748380189865518874644) (lf 1614019) (lf 1614019)) (lf 14967070935) (lf 3506497)) (node (node (lf 1384489) (lf 882794047985975322) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 7231862351899992031258) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9150666052579048063176) (lf 3219847))) (node (node (node (lf 1171595) (lf 8043537104443686584344) (lf 1171595) (lf 1171595)) (node (lf 12483739828) (lf 7748371176069194350600) (lf 12483739828) (lf 12483739828)) (node (lf 6107603027) (lf 8781596025174830497828) (lf 6107603027) (lf 6107603027)) (lf 1892535)) (node (node (lf 954862087250813060) (lf 6862945487022662680606) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8389107771) (lf 8707610878401625505806) (lf 8389107771) (lf 8389107771)) (node (lf 51133398212635) (lf 909835984165224518) (lf 51133398212635) (lf 51133398212635)) (lf 3162383)) (node (node (lf 34636696838159) (lf 738678858701897736) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840311429) (lf 8707773011286746021908) (lf 125907840311429) (lf 125907840311429)) (lf 1827037) (lf 3162443)) (node (node (lf 128104984289445) (lf 1125990077601628196) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634058124478159274122) (lf 747682208323780634) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727060930637) (lf 6346364587667236257808)))) (node (node (node (node (lf 172037) (lf 7379409277394614468624) (lf 172037) (lf 172037)) (node (lf 128655344124042) (lf 1044943976006484038) (lf 128655344124042) (lf 128655344124042)) (node (lf 61028197556295) (lf 8560235090792355086362) (lf 61028197556295) (lf 61028197556295)) (lf 9298240007368016167084)) (node (node (lf 43433863667727) (lf 8855148809891132719132) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639143) (lf 9224281838754483224584) (lf 12416639143) (lf 12416639143)) (node (lf 119311307415701) (lf 8707755006783841157158) (lf 119311307415701) (lf 119311307415701)) (lf 68727732084845)) (node (node (lf 84626873552489231146975240) (lf 9297996769550045495326) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819325103) (lf 9224317870850037137422) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 9224416983027188301898) (lf 138003407790235) (lf 138003407790235)) (lf 3195163)) (node (node (lf 10773132750418941878276) (lf 1044923633766301710) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8486430125394151096454) (lf 7453223278585886048278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241445) (lf 3539297))) (node (node (node (lf 13355786375) (lf 7896026197850478526480) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 129753177555052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439694991) (lf 7305658340891777351716) (lf 122609439694991) (lf 122609439694991)) (lf 8855513644349823500462)) (node (node (lf 1140973577) (lf 6862972507520915324956) (lf 1140973577) (lf 1140973577)) (node (lf 8120639529) (lf 9224038647673139658766) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 9224416963235979001894) (lf 119311441649815) (lf 119311441649815)) (lf 1958079)) (node (node (lf 50031738724379) (lf 7896107275837910876200) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 9224065672569438814228) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 9224435013918372233320) (lf 16980353243) (lf 16980353243)) (lf 3424553)) (node (node (lf 30239724216359) (lf 747686058896179222) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 8560181045397803286550) (lf 110514274869385) (lf 110514274869385)) (lf 66528037642313) (lf 3482023))) (node (node (node (lf 9740061028098951421956) (lf 8043483061248158040088) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7583703057) (lf 9224038644374604775432) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 7748524313849688014884) (lf 14027448521) (lf 14027448521)) (lf 8389599349)) (node (node (lf 46732801187861) (lf 8855274910680699322396) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548475) (lf 7305649321597894688782) (lf 1548475) (lf 1548475)) (node (lf 8120901657) (lf 945863681672626244) (lf 8120901657) (lf 8120901657)) (lf 3449251)) (node (node (lf 6241361947) (lf 8855419042361449857082) (lf 6241361947) (lf 6241361947)) (node (lf 1613893) (lf 7305793440084505690132) (lf 1613893) (lf 1613893)) (lf 14967038159) (lf 3195205)) (node (node (lf 26940786647049) (lf 1044923634571608090) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 8560027925209495666714) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9150666052578913616040) (lf 3473789))) (node (node (node (lf 1663115) (lf 9297969744653746339864) (lf 1663115) (lf 1663115)) (node (lf 1523894) (lf 9224110701968642834440) (lf 1523894) (lf 1523894)) (node (lf 981902380739748034) (lf 1044925281288912932) (lf 981902380739748034) (lf 981902380739748034)) (lf 2039929)) (node (node (lf 47830836387863) (lf 7527046288075924013086) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 7453367389375915655182) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 9224317901636362715206) (lf 67626341195803) (lf 67626341195803)) (lf 3440913)) (node (node (lf 122606218076303) (lf 909815644542287880) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412634141899923931268) (lf 945837293393559572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1810649) (lf 3293515)) (node (node (lf 128104984289417) (lf 945847192018108454) (lf 128104984289417) (lf 128104984289417)) (node (lf 7315497035) (lf 7748515301152875118618) (lf 7315497035) (lf 7315497035)) (lf 1639378441399271468) (lf 7822104113566684741648))))) (node (node (node (node (node (lf 1138821) (lf 6420169578360718196752) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034123400) (lf 1125991177113255974) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306155323595) (lf 9224254827052323602458) (lf 130306155323595) (lf 130306155323595)) (lf 130307900154029)) (node (node (lf 5167751185) (lf 6346391615862070296604) (lf 5167751185) (lf 5167751185)) (node (lf 64324987297813) (lf 9224119709167897591816) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 1071946879053185060) (lf 64327135158341) (lf 64327135158341)) (lf 16712016057)) (node (node (lf 1252047979033067543) (lf 6863008537417445982238) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058221) (lf 7748524301755060109326) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 1062958371496099910) (lf 121510733439179) (lf 121510733439179)) (lf 3277077)) (node (node (lf 8191210140627843072142) (lf 88519813791752) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1468220762757857351) (lf 9224434967738883866644) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1712289) (lf 3424597))) (node (node (node (lf 4630814725) (lf 6862945479326081286160) (lf 4630814725) (lf 4630814725)) (node (lf 15906250925) (lf 1071967772794011722) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929432590) (lf 8707908122574102265882) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1957999)) (node (node (lf 96216999387275) (lf 7379454319987958022172) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819292327) (lf 1044909888126124040) (lf 12819292327) (lf 12819292327)) (node (lf 972894631594852500) (lf 8560199068592405823526) (lf 972894631594852500) (lf 972894631594852500)) (lf 68727329366109)) (node (node (lf 101715094462601) (lf 8043708244528061857822) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564855) (lf 1062927585170522126) (lf 1564855) (lf 1564855)) (node (lf 9224362949183415074970) (lf 1126010965705261130) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178789)) (node (node (lf 125905692598437) (lf 738678859507204116) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 9224110709665224228886) (lf 57729259987013) (lf 57729259987013)) (lf 16040927463) (lf 3178861))) (node (node (node (lf 13355901063) (lf 7822338300747308433424) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221903) (lf 7305550239107557474312) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 747687705881919524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 111225898279994892218925104)) (node (node (lf 114908697059465) (lf 7822230220953321111580) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622839) (lf 6051225688587089690638) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 9224443984833743274022) (lf 118211661586583) (lf 118211661586583)) (lf 1056881)) (node (node (lf 1270064576834289691) (lf 7527055302971760164908) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1548473) (lf 8560027921910960783380) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 1126030756914561134) (lf 16980353229) (lf 16980353229)) (lf 3359031)) (node (node (lf 100617059377319) (lf 1044923634303172630) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 9224281846451064619030) (lf 114912455598217) (lf 114912455598217)) (lf 128108608430249) (lf 3408249))) (node (node (node (lf 6198790635083801870468) (lf 7600770210677578252312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686313) (lf 8559982879317617229832) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 9224263839749136498724) (lf 14027432081) (lf 14027432081)) (lf 68727597867093)) (node (node (lf 99516339658901) (lf 8043699236229295472668) (lf 99516339658901) (lf 99516339658901)) (node (lf 1532059) (lf 738668411999256590) (lf 1532059) (lf 1532059)) (node (lf 14564368585) (lf 9224434994127162933316) (lf 14564368585) (lf 14564368585)) (lf 3211529)) (node (node (lf 1302559) (lf 88520753422358) (lf 1302559) (lf 1302559)) (node (lf 1459212463857246212) (lf 9224254823753788719124) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1826975) (lf 3211591)) (node (node (lf 101716168335525) (lf 747687708901818404) (lf 101716168335525) (lf 101716168335525)) (node (lf 181425459019851) (lf 7231871359099246788634) (lf 181425459019851) (lf 181425459019851)) (lf 16846282987) (lf 878288799225069596)))) (node (node (node (node (lf 1597579) (lf 7600761199080276983824) (lf 1597579) (lf 1597579)) (node (lf 15772115117) (lf 1044942876494856260) (lf 15772115117) (lf 15772115117)) (node (lf 130306155323589) (lf 891797396399898650) (lf 130306155323589) (lf 130306155323589)) (lf 139104396091565)) (node (node (lf 1207006483456327684) (lf 6862900449926877265948) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 12685058197) (lf 7453376393276635529224) (lf 12685058197) (lf 12685058197)) (node (lf 64327135043605) (lf 7453367402570055188518) (lf 64327135043605) (lf 64327135043605)) (lf 68727731871803)) (node (node (lf 819742003801809030) (lf 7527109338470707314718) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16980091053) (lf 7748542316153569624078) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 8560235117180634153034) (lf 122610245066955) (lf 122610245066955)) (lf 3326231)) (node (node (lf 270353) (lf 725164211931660302) (lf 270353) (lf 270353)) (node (lf 179226167328839) (lf 7231817313704694988822) (lf 179226167328839) (lf 179226167328839)) (lf 1876163) (lf 3318163))) (node (node (node (lf 11074183301) (lf 6420241635954756255760) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 1126015363751493665) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967751) (lf 8781713113267584204826) (lf 131405666967751) (lf 131405666967751)) (lf 16175194347)) (node (node (lf 6420178585566483398790) (lf 6641602571436743295004) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499303) (lf 9224443968341068857352) (lf 1499303) (lf 1499303)) (node (lf 48934106488855) (lf 9224281855247157641254) (lf 48934106488855) (lf 48934106488855)) (lf 114852675792886373586534460)) (node (node (lf 7969714099905612644488) (lf 8855419026968287068190) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 516157) (lf 1125977980356427790) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 8781713144053909782610) (lf 8389369947) (lf 8389369947)) (lf 3309861)) (node (node (lf 125906229502117) (lf 909815645347594260) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 747680009300525078) (lf 48933166948361) (lf 48933166948361)) (lf 1958119) (lf 3211631))) (node (node (node (lf 13745036271621) (lf 5829873772398985314328) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819226767) (lf 9224011622776840503304) (lf 12819226767) (lf 12819226767)) (node (lf 8781650092566125265038) (lf 7748515306650433257508) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1085498367919587504)) (node (node (lf 936845490254913678) (lf 8043600157037493141532) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416524441) (lf 7748326143371455447054) (lf 12416524441) (lf 12416524441)) (node (lf 14430036119) (lf 9224263857341322543172) (lf 14430036119) (lf 14430036119)) (lf 3219847)) (node (node (lf 981871590655615114) (lf 9298113875234985246772) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1515681) (lf 7231871355800711905300) (lf 1515681) (lf 1515681)) (lf 6376087583) (lf 3408193)) (node (node (lf 1035923583082487942) (lf 1125988427595989014) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107132035209) (lf 1062931983217033238) (lf 128107132035209) (lf 128107132035209)) (lf 136905372803241) (lf 3506553))) (node (node (node (lf 7379454317793767399558) (lf 7379454317788934766616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16174686377) (lf 6125057697579801018376) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 909817292467552292) (lf 1728595) (lf 1728595)) (lf 2040023)) (node (node (lf 810733705035423876) (lf 8855419025868775440412) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4094124085) (lf 7453232281387094294542) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 7748542346939895201862) (lf 14564270233) (lf 14564270233)) (lf 3244301)) (node (node (lf 34636696870927) (lf 725160912994074632) (lf 34636696870927) (lf 34636696870927)) (node (lf 125908377215173) (lf 891794097865015316) (lf 125908377215173) (lf 125908377215173)) (lf 761937) (lf 3342663)) (node (node (lf 128105521160359) (lf 945846092506480676) (lf 128105521160359) (lf 128105521160359)) (node (lf 8043708269824413548682) (lf 8560036932408750424090) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056427) (lf 878304192522305566)))) (node (node (node (node (lf 1409359877) (lf 6198817656675055681552) (lf 1409359877) (lf 1409359877)) (node (lf 128655344124076) (lf 1126007669787672644) (lf 128655344124076) (lf 128655344124076)) (node (lf 1062970472298815690) (lf 8781559990880253329434) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 130307497500845)) (node (node (lf 25840603766799) (lf 7822131141761518780444) (lf 25840603766799) (lf 25840603766799)) (node (lf 846777897163456660) (lf 7748542312855034740744) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510330785989) (lf 9224254833649393369126) (lf 121510330785989) (lf 121510330785989)) (lf 16846119099)) (node (node (lf 963870386419851398) (lf 8043618172535514284062) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309023) (lf 8560235084195285319694) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 8707908148962381332554) (lf 138003407855819) (lf 138003407855819)) (lf 3490073)) (node (node (lf 1319057) (lf 891801246435426318) (lf 1319057) (lf 1319057)) (node (lf 127007486173319) (lf 6125057705276382412822) (lf 127007486173319) (lf 127007486173319)) (lf 128658297356482) (lf 3473761))) (node (node (node (lf 9597689991) (lf 7527055287578597376016) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 1071984265468428392) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532717255) (lf 9224443978236673507354) (lf 131405532717255) (lf 131405532717255)) (lf 16040943823)) (node (node (lf 7600842271574581174406) (lf 8043555121041219354652) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825639449) (lf 7231790287708884205582) (lf 3825639449) (lf 3825639449)) (node (lf 14564384979) (lf 945847188998209574) (lf 14564384979) (lf 14564384979)) (lf 139104060407996)) (node (node (lf 1269787) (lf 7822230227550390878248) (lf 1269787) (lf 1269787)) (node (lf 499761) (lf 7305604288900155785236) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 9224444009022999085138) (lf 8389369885) (lf 8389369885)) (lf 3227943)) (node (node (lf 1026919682362613892) (lf 1071945231933227028) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912455614661) (lf 882787998121885718) (lf 114912455614661) (lf 114912455614661)) (lf 1892519) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 6862891440528599253016) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 7305577260705321746440) (lf 3288719377) (lf 3288719377)) (node (lf 5436416017) (lf 882795694703280164) (lf 5436416017) (lf 5436416017)) (lf 1007733)) (node (node (lf 29139004497941) (lf 7822257242551085383708) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624059232283) (lf 9224065669270903930894) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901717) (lf 909834884653596740) (lf 8120901717) (lf 8120901717)) (lf 3318163)) (node (node (lf 1286173) (lf 8043699252721969889338) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 8781397857995132813332) (lf 1630403) (lf 1630403)) (lf 14967070927) (lf 3522881)) (node (node (lf 22542605918217) (lf 891801247240732698) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 7305649328194964455450) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8855486620552901755048) (lf 3391869))) (node (node (node (lf 13624270987) (lf 6641602569237720039448) (lf 13624270987) (lf 13624270987)) (node (lf 12483739828) (lf 8560027915313891016712) (lf 12483739828) (lf 12483739828)) (node (lf 6107619411) (lf 945846089486581796) (lf 6107619411) (lf 6107619411)) (lf 1761463)) (node (node (lf 954862087519248516) (lf 7379454321087469649950) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074925) (lf 8781397854696597929998) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978075) (lf 9224281872839343685702) (lf 67626206978075) (lf 67626206978075)) (lf 3211535)) (node (node (lf 52228882882575) (lf 747686057956655112) (lf 52228882882575) (lf 52228882882575)) (node (lf 125908377182341) (lf 909808496374530068) (lf 125908377182341) (lf 125908377182341)) (lf 1827033) (lf 3195211)) (node (node (lf 101716168319113) (lf 882796797234806822) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 9224119719063502241818) (lf 1679437) (lf 1679437)) (lf 68727060930605) (lf 6862873421732043227152)))) (node (node (node (node (lf 303109) (lf 7526983229984559317008) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 1126008769299300422) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 8707809043382299934746) (lf 43435743043599) (lf 43435743043599)) (lf 8855504637150434525356)) (node (node (lf 1215997190170869775) (lf 9150296715071022415900) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416639127) (lf 8560235080896750436360) (lf 12416639127) (lf 12416639127)) (node (lf 121510330671253) (lf 8781541983078813581350) (lf 121510330671253) (lf 121510330671253)) (lf 68727732084829)) (node (node (lf 84628054252200188107210772) (lf 7896107270340352737310) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 8707908115977032499214) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 1062960570519355466) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244315)) (node (node (lf 1315075283132653572) (lf 88520216444942) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8486466154191170060422) (lf 7748371183765775745046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906676933) (lf 3178857))) (node (node (node (lf 10134610055) (lf 8043618164838932889616) (lf 10134610055) (lf 10134610055)) (node (lf 11879702695) (lf 1126029660020228204) (lf 11879702695) (lf 11879702695)) (node (lf 131405532717199) (lf 7453232293481722200100) (lf 131405532717199) (lf 131405532717199)) (lf 1974385)) (node (node (lf 3288473609) (lf 7527055294175667142684) (lf 3288473609) (lf 3288473609)) (node (lf 8120639513) (lf 6051207674188580175886) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 8781713119864653971494) (lf 122609976631495) (lf 122609976631495)) (lf 16040845503)) (node (node (lf 50031738740763) (lf 8043681228427855724584) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 6125057704176870785044) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 9224444021117626990696) (lf 14832853149) (lf 14832853149)) (lf 3457321)) (node (node (lf 1324087980348211239) (lf 882794047717539862) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035271) (lf 8781541974282720559126) (lf 128107132035271) (lf 128107132035271)) (lf 66528037642281) (lf 3506545))) (node (node (node (lf 9740205143287027277828) (lf 6198817661073102192664) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11879702701) (lf 6051225685288554807304) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 8560181053094384680996) (lf 16174948559) (lf 16174948559)) (lf 8121131061)) (node (node (lf 10182836931263069331460) (lf 9150422815860589019164) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685107355) (lf 7453223274187839537166) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 9224317900536851087428) (lf 14564384981) (lf 14564384981)) (lf 3482023)) (node (node (lf 846764701413228692) (lf 9150566947541339553850) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 46734412161093) (lf 7453367392674450538516) (lf 46734412161093) (lf 46734412161093)) (lf 1827031) (lf 3227973)) (node (node (lf 57727112224777) (lf 1062938033081122842) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 8707601877799440515098) (lf 1663051) (lf 1663051)) (lf 16040960235) (lf 3506557))) (node (node (node (lf 1946296325) (lf 7379517368183718068248) (lf 1946296325) (lf 1946296325)) (node (lf 1482805) (lf 7453232278088559411208) (lf 1482805) (lf 1482805)) (node (lf 117661972979906) (lf 9224416962136467374116) (lf 117661972979906) (lf 117661972979906)) (lf 13872528070710125068344)) (node (node (lf 47832447000599) (lf 8043555122140730982430) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 7748515294555805351950) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 8707908146763358076998) (lf 67626072694859) (lf 67626072694859)) (lf 3457297)) (node (node (lf 122606218043535) (lf 945844441561317384) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670170696942895236) (lf 9224317874148572020756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1810641) (lf 3342667)) (node (node (lf 6789194545579406164104) (lf 1044926383820439590) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436448837) (lf 8560172040397571784730) (lf 5436448837) (lf 5436448837)) (lf 132507057873101) (lf 7895891089861657165840))))) (node (node (node (node (node (lf 1597573) (lf 6641530507245635469328) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034107016) (lf 891820489163980868) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849541) (lf 7453376403172240179226) (lf 121509793849541) (lf 121509793849541)) (lf 139104396091621)) (node (node (lf 5167620101) (lf 6420178592157042720796) (lf 5167620101) (lf 5167620101)) (node (lf 12416622757) (lf 7453367386077380771848) (lf 12416622757) (lf 12416622757)) (node (lf 46734814781461) (lf 9224443983734231646244) (lf 46734814781461) (lf 46734814781461)) (lf 136904768684216)) (node (node (lf 1252047979033116695) (lf 7379517371482252951582) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058205) (lf 8560181040999756775438) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 9224434995226674561094) (lf 138003542139091) (lf 138003542139091)) (lf 3326229)) (node (node (lf 1318945) (lf 1125988426656464904) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 1071938082960162836) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 999920078052524192) (lf 3359063))) (node (node (node (lf 10000343173) (lf 7379454313390888255504) (lf 10000343173) (lf 10000343173)) (node (lf 12684992677) (lf 111061479882826) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300615) (lf 8781695098869074690074) (lf 114912858300615) (lf 114912858300615)) (lf 62129856700463)) (node (node (lf 96216999387271) (lf 7527028272577902870556) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819292311) (lf 9224416946743304585224) (lf 12819292311) (lf 12819292311)) (node (lf 990909030104334484) (lf 8707773021182350671910) (lf 990909030104334484) (lf 990909030104334484)) (lf 114852675792889672658419772)) (node (node (lf 119307280507017) (lf 8043735266125826129950) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819226783) (lf 9224434964440348983310) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956382669815962) (lf 8781695129655400267858) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195173)) (node (node (lf 99517145063557) (lf 747686058761961492) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 7453232285785140805654) (lf 40136939708425) (lf 40136939708425)) (lf 1908967) (lf 3244397))) (node (node (node (lf 13356032135) (lf 9298077826646756917264) (lf 13356032135) (lf 13356032135)) (node (lf 12819226791) (lf 7748272096877392019464) (lf 12819226791) (lf 12819226791)) (node (lf 8191291231262545068174) (lf 9224119724561060380708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192107241)) (node (node (lf 114910844559503) (lf 9297969746852769595420) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622761) (lf 6125012664882062114830) (lf 12416622761) (lf 12416622761)) (node (lf 14430134423) (lf 1125991174495961126) (lf 14430134423) (lf 14430134423)) (lf 3162371)) (node (node (lf 102815008776331) (lf 8043618180232095678508) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548465) (lf 8781388850795878055956) (lf 1548465) (lf 1548465)) (lf 14832738461) (lf 3359035)) (node (node (lf 100617059360903) (lf 1062938032812687382) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 945838392905187350) (lf 128107668906181) (lf 128107668906181)) (lf 136904835899593) (lf 3424633))) (node (node (node (lf 7379382255801213173892) (lf 8043492068447412797464) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686289) (lf 8781343808202534502408) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 7748542328248197529636) (lf 16174948553) (lf 16174948553)) (lf 68727597867061)) (node (node (lf 117110136316053) (lf 8043708243428550230044) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056379) (lf 9224110705267177717774) (lf 2056379) (lf 2056379)) (node (lf 16711885013) (lf 1071964471239229508) (lf 16711885013) (lf 16711885013)) (lf 3293449)) (node (node (lf 17044242358287) (lf 88521021857818) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747322053) (lf 7453376399873705295892) (lf 117111747322053) (lf 117111747322053)) (lf 778333) (lf 3227975)) (node (node (lf 92919941079177) (lf 882795697723179044) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416455883) (lf 7305658335394219212826) (lf 120410416455883) (lf 120410416455883)) (lf 16040943819) (lf 878304192388087836)))) (node (node (node (node (lf 106661890015364) (lf 7822122127965194256400) (lf 106661890015364) (lf 106661890015364)) (node (lf 12550791307) (lf 1062957275004371012) (lf 12550791307) (lf 12550791307)) (node (lf 130306960629957) (lf 9224263834251578359834) (lf 130306960629957) (lf 130306960629957)) (lf 132507057627309)) (node (node (lf 1207006484530069508) (lf 7379409283991684235292) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 12148056213) (lf 7748524298456525225992) (lf 12148056213) (lf 12148056213)) (node (lf 102762974726248130400632852) (lf 7748515307749944885286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139105067032763)) (node (node (lf 963857191877664902) (lf 7600896314765679738910) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228341815) (lf 8560199055398266290190) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 8781596046065551425610) (lf 138003676356819) (lf 138003676356819)) (lf 3408153)) (node (node (lf 1319071) (lf 738678859104550926) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 7453178242589612261398) (lf 118211393167559) (lf 118211393167559)) (lf 1925351) (lf 3375457))) (node (node (node (lf 13221666949) (lf 7379472327789397770256) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 1126015366369067090) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 1062934182240288794) (lf 114912858267791) (lf 114912858267791)) (lf 132507192058031)) (node (node (lf 7600770206283894702214) (lf 6862963500321660567580) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1499287) (lf 1125974681821544456) (lf 1499287) (lf 1499287)) (node (lf 47834326425623) (lf 8560235097389424853030) (lf 47834326425623) (lf 47834326425623)) (lf 139105000063164)) (node (node (lf 7969822190145161576596) (lf 9150566932148176764958) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516153) (lf 675621315750838292) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 1062964968565866578) (lf 6241869853) (lf 6241869853)) (lf 3326245)) (node (node (lf 810742502202318980) (lf 945844442366623764) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259970569) (lf 9224119716864478986262) (lf 57729259970569) (lf 57729259970569)) (lf 16040911047) (lf 3244399))) (node (node (node (lf 40133315338245) (lf 6198808653873847435288) (lf 40133315338245) (lf 40133315338245)) (node (lf 16040583343) (lf 6051198663690790535176) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092016033906830) (lf 8560172045895129923620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1085498367919390896)) (node (node (lf 936845490254913672) (lf 7379535384781250838556) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 16711622825) (lf 8559982882616152113166) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 7748542345840383574084) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227907)) (node (node (lf 981886983952629915) (lf 8043618185729653817398) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1450145) (lf 7305658332095684329492) (lf 1450145) (lf 1450145)) (lf 6376054815) (lf 3440961)) (node (node (lf 1035927981128999046) (lf 738678859909857306) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107668906121) (lf 1125982378402938902) (lf 128107668906121) (lf 128107668906121)) (lf 132506789159081) (lf 3539321))) (node (node (node (lf 7379454317793767399556) (lf 7527028270378879615000) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686353) (lf 7231862342004387381256) (lf 16174686353) (lf 16174686353)) (node (lf 50033618231379) (lf 9224281854147646013476) (lf 50033618231379) (lf 50033618231379)) (lf 2039991)) (node (node (lf 954848893111279748) (lf 9150566931048665137180) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4094124077) (lf 7748380186566983991310) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 8560199086184591867974) (lf 16711884953) (lf 16711884953)) (lf 3293453)) (node (node (lf 52228882915343) (lf 725162012505718792) (lf 52228882915343) (lf 52228882915343)) (node (lf 125907571875973) (lf 9224263830953043476500) (lf 125907571875973) (lf 125907571875973)) (lf 1056849) (lf 3424585)) (node (node (lf 128104447402121) (lf 1044925284308811812) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 8707610884998695272474) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1925323) (lf 5756068777307456864272)))) (node (node (node (node (lf 2483101701) (lf 6346391609265000529936) (lf 2483101701) (lf 2483101701)) (node (lf 128654538801290) (lf 909835987185123398) (lf 128654538801290) (lf 128654538801290)) (node (lf 1062970472298815684) (lf 909811794909413402) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 139104127393965)) (node (node (lf 43432789811215) (lf 7895918118056491204636) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 8560199052099731406856) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 7453376409769309945894) (lf 121510330785941) (lf 121510330785941)) (lf 1135045110511911098)) (node (node (lf 1253401) (lf 8855274911780210950174) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 8781596013080202592270) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 8781695125257353756746) (lf 120410684874907) (lf 120410684874907)) (lf 3522841)) (node (node (lf 1351717) (lf 909815644944941070) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093634) (lf 7231862349700968775702) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 15906709733) (lf 3490145))) (node (node (node (lf 10134560903) (lf 7600842263873569800208) (lf 10134560903) (lf 10134560903)) (node (lf 61027123585063) (lf 127554154299496) (lf 61027123585063) (lf 61027123585063)) (node (lf 113813078204559) (lf 1125984577426194458) (lf 113813078204559) (lf 113813078204559)) (lf 16040911023)) (node (node (lf 7600842271574514024582) (lf 9297933718055750565916) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639541) (lf 8559955861018387841038) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 9224317884044176670758) (lf 119311441748119) (lf 119311441748119)) (lf 2056431)) (node (node (lf 32437673631771) (lf 8043618178033072422952) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 7453178241490100633620) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 1126015363751772242) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 1026919682631049348) (lf 725164212468531222) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119310502125765) (lf 7453376400973216923670) (lf 119310502125765) (lf 119310502125765)) (lf 15503777959) (lf 3441009))) (node (node (node (lf 40134926016521) (lf 7526974227183351070744) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288702993) (lf 8559955857719852957704) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 9224254832549881741348) (lf 7583965201) (lf 7583965201)) (lf 958547)) (node (node (lf 46731190542357) (lf 7896044218846057807900) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624193450011) (lf 6125057700878335901710) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 9224281871739832057924) (lf 5973385241) (lf 5973385241)) (lf 3326211)) (node (node (lf 1946378261) (lf 8043708259921224646714) (lf 1946378261) (lf 1946378261)) (node (lf 1663171) (lf 747678909788897300) (lf 1663171) (lf 1663171)) (lf 1827035) (lf 3547567)) (node (node (lf 57727112241189) (lf 909815645750247450) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 7453223280784909303834) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150634525732254580904) (lf 3416479))) (node (node (node (lf 1269899) (lf 7527046284777389129752) (lf 1269899) (lf 1269899)) (node (lf 1491124) (lf 8781388844198808289288) (lf 1491124) (lf 1491124)) (node (lf 1522266157846528083) (lf 9224317882944665042980) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 15503909047)) (node (node (lf 1237015) (lf 8043537107742221467678) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 747675611254013966) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 8781596043866528170054) (lf 52232909905947) (lf 52232909905947)) (lf 3244303)) (node (node (lf 86441664369572614550765582) (lf 882794046778015752) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8412670172896167502018) (lf 9224281845351552991252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1827025) (lf 3244363)) (node (node (lf 128105521160357) (lf 891803996489564198) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710789) (lf 7305793443383040573466) (lf 59928551710789) (lf 59928551710789)) (lf 1639378441600868396) (lf 7526956208386795044880)))) (node (node (node (node (lf 565253) (lf 7600770206279531741200) (lf 565253) (lf 565253)) (node (lf 3288703013) (lf 945866983227408458) (lf 3288703013) (lf 3288703013)) (node (lf 61028197556239) (lf 8781596019677272358938) (lf 61028197556239) (lf 61028197556239)) (lf 9298240007368015970476)) (node (node (lf 1216014782356914191) (lf 9297870667660967264284) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1515703) (lf 8781596009781667708936) (lf 1515703) (lf 1515703)) (node (lf 990910679573217476) (lf 891803993469665318) (lf 990910679573217476) (lf 990910679573217476)) (lf 68727732084797)) (node (node (lf 84628054252200188107210760) (lf 8043681222930297585694) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564859) (lf 8781695092272004923406) (lf 1564859) (lf 1564859)) (node (lf 8191345281055680184474) (lf 9224434997425697816650) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3277083)) (node (node (lf 1315079681179164676) (lf 1125988427059118094) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8486466157489704943750) (lf 8560027923010472411158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906676901) (lf 3211625))) (node (node (node (lf 11208351879) (lf 7527172381168909221904) (lf 11208351879) (lf 11208351879)) (node (lf 11879702671) (lf 5460875831733246869512) (lf 11879702671) (lf 11879702671)) (node (lf 131406606491847) (lf 7748380198661611896868) (lf 131406606491847) (lf 131406606491847)) (lf 62129856946281)) (node (node (lf 44533509398537) (lf 7600842270470639566876) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639157) (lf 7231799294908138962958) (lf 12416639157) (lf 12416639157)) (node (lf 14967038163) (lf 1062940779310055462) (lf 14967038163) (lf 14967038163)) (lf 137454927200446)) (node (node (lf 1270046982769180699) (lf 8855337967672552390696) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564857) (lf 7231862348601457147924) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 1126027458379677800) (lf 14832804045) (lf 14832804045)) (lf 3506473)) (node (node (lf 161631296618535) (lf 891801246972297238) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107668906183) (lf 891795197376643094) (lf 128107668906183) (lf 128107668906183)) (lf 1621357445551554600) (lf 3539313))) (node (node (node (lf 9740205152083120300036) (lf 6420178589958019465240) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11879702697) (lf 7231817306008113594376) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 8707755005684329529380) (lf 14027448465) (lf 14027448465)) (lf 8389566549)) (node (node (lf 10182981046451145187332) (lf 9297996768450533867548) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16845873339) (lf 7748371179367729233934) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 1044942873474957380) (lf 14564384969) (lf 14564384969)) (lf 3514795)) (node (node (lf 990879889489084564) (lf 9298140900131284402234) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 42336097181701) (lf 7748515297854340235284) (lf 42336097181701) (lf 42336097181701)) (lf 14967038111) (lf 3293509)) (node (node (lf 89464347826477860678582280) (lf 1071945232335880218) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486237360290627659) (lf 8781388854094412939290) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16846266603) (lf 3539325))) (node (node (node (lf 5167521797) (lf 8043618169236979400728) (lf 5167521797) (lf 5167521797)) (node (lf 31339638464533) (lf 7748380183268449107976) (lf 31339638464533) (lf 31339638464533)) (node (lf 119860996235458) (lf 8781713118765142343716) (lf 119860996235458) (lf 119860996235458)) (lf 13872528070709319761976)) (node (node (lf 47832447049751) (lf 6862972508620426952734) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 8781532962685419290638) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 8781695123058330501190) (lf 50033349713947) (lf 50033349713947)) (lf 3490065)) (node (node (lf 7010483411371519295630) (lf 1044923633363648520) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8412670172895966150788) (lf 1044916485195890708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1810593) (lf 3359055)) (node (node (lf 8560118009301034123428) (lf 1062940782329954342) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6241755205) (lf 8707745992987516633114) (lf 6241755205) (lf 6241755205)) (lf 132507057873069) (lf 8043465042451602014224))))))
set_option maxRecDepth 524288 in
private def p28988 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc7334ebb80ee0b9410d4eb986ae0fcc0a480b68563010c1584eb79aca0f92368c6d100013ad6124803f03a138e671c83889d6700941b14eb183820a5c13b4e5b86ae396a757c073016d37366e681c28df31e3437c4d89804e36226ccc0391b313ab60ec81c09d57145c1f94ea9804a0d92753c0290076003a752c039001d3a8e20c8e909d43366c0e147af8f821eba74fcd490eb53a7605c80ae9d37140c1f24e9983861b4e00086d30e6d3a5e00e819c9d2b12bc7484e9389563a461c6876580021d943e986ca9d1f00ac6c44e8d807a05e405b4e8b8eea18ac3d6c7d30f593a266d281c29d0f0e941b0484383ce06ca41ac8351086026c40e4e858b6a094a6bbc0970132240237bc5b3089901be0b380a3000235dc37b406d80de000c0364e8384ce0332740c62907c20f5e3bd87b287ab0f542c083d69c1b11647064e7f88c214e42c346438d8a190a73ec469019939ee2a086b082c706440b14e6b85f61aaa6a9c02b0b32354a084c109058639aa73cc59d06f539de2ce837e9ceb15cc2bb84149ce7137c2ad8e7188b6161a737c03d0159392e2b88e4b02ed39b626880fb023938560168e149b5300046d4813e8dfb0af426d85710dfa0472735c4e3025d030e01a80c303e201a2734c027001d1ce639c81c086fb0de41be859d0829399e124821a9ccb0aac13b42b18562045215dc2bb03c11bfe3cc86fe9cc713140874e6186aa00ac1dd837a9cbf16a41ed4e5d877601aa72dc5ef0b29352e1aa8d4a9b7b36f43224e59877601a23e2c2fb0a6a1aa43e2867c9caf166c72ac5a70b29394e039800e9ca316841be473d8f761cf2388c7c90e211d3e3a7833a9c9f166c2ca47e18e221f2437d47458fc21d1238ac7990e29393603a87b88d5b199c3564e4b8e421e3a716c5710dfb1c443e487928dbb1b7437e47218fc21c823c2ce2d0f09391e1a98e469c9301ec0074e478b3a3916017837e9c87048c0894e4184a6086a6a9c3cb06f51d7e3af819e8e0301cc6a946e18dc21c023dcc03f001d188e1b0875f0339187e36e87b88bb7188c2c5861e8bb3176c2c485d88e831b843a04e3f83f206ca71ec367082d38ee1c58e3986c638de3ac87629c6b034425447d784b6115c32246ad85ee1ab23e2c7c50fab1f5c3ea4e33804a0d94718c7610e4a0682717cdaf03811d7e396872f8f1a1d7a36cc0250e5e1b641b24e2d8f921f6238bc6e10e2d38ae172827a9c5301dc0074e2785d209ea712c07102a51e0e00087830f621b42711c2e90295368e2d7839e8dc71f4437147398e72368c1c54d4f850a353a710c5610b0d051e18e81470305387e2e68686916f387c17982ef116d387e45782f911bd0e7e1aa839e9c2711847094e1d859209da308c6110b2905860c881609c3711f428f4e1985920b0c13b4e178b4206d270ac59b0369217e04c809710bd384e1b383d29bff0d4c22d85551c1e37fc2c383e709ca0dfa708c57906a117261b3853f082517162e285c90b29383e29b853906fd38361f384469c17219404a88788e9b1d3419d4e09864209ea703c63f0c5137fe22d8dff0b0d38161a9837c9c070c8c18e827a9c03068c1034dff876e111a3e3c6e10f351b6e36d87c69bfb0b1c16082769bf7111c2268df78bce16523cbc1911bed1b7e36f87970ae137e60c8854302c137de2a381608e371c6c384c7d30e1137d663b84ff18dd1c763e0871c9be716641be4df1848e086a6f7c5b70b2937b617182a504f517462e88686882317ac20849f393e60d426f5c5ed0b2937a62cb85949bcf0c1413283508257064c0954de586ce0f6a6f1c5df0b29378620e83889bbf269c1a84ddd89d204c26edc28f01d904c60c9813082ff063c18e817e8deb1bd43e987749bb3028c6e487669baf17946e74dd59a921dd26e9c5af0b2937462f48dcf8b5a16526e6c0a31b971cd46e4c7c10ded371e1ab85ef07e51b361c487650d9a1dd41f04dc38bda370a6e2c355098612023a3c7e10e8d36ee1ac8dba9b870b9c10d4dc18bca16521cbc355072d36fe36286431b7b0cec3dc87bb0ea136ee24c847e8f0f1f843c3477f8fc21dfa3d2c7d10f4936e62d686788e171ec43854d9b9b360e223b5c78d0ed536de6bc83e48d9f1b3c0004db5806a02ba6d9c1bf1b63067c6d7cd7f0e6136b600d8dab9b1a00046d4cd770e391b6636c87608dab0004369c6d50da5369e36c87389b4b1ce41c68da38db21db26d0c167028a028c38d8d9f8fa61bd26cec0290365366e3b5878d0e6d3666015800e9b2f00ac6a94d9582ca04523bbc7c10eed364e01281a08e4b1b6439746c98d921c940d04d9182ae006c0484d8f843a355e0008d5703411c660ab801b0286038c38c87038fa21c0a6c6c1570285362e075800e9b1300dc0074d878472070a6c2c3a50711360e0ab801b01c53606007820b036d35fe3e887248dd71f443754d7d805e126407a4d7b87c635e600087771aef1f043674d75804a06726b9c41b0ef60f926b8c3e31ac20d823bdc78d0ef535be1fb83e28e671b3439981be9adb01040074d6b883635a61f28d67871a35966a687749ac70f8c1b28d618ee61d663e887589abf0a5c13d4d5d807a003a6adc19f1ab300046abc7250fa21b1a6aac02104420fec0ab80909aa700d40074d5187ee0d926a7c021034135363e987649a9713142404d498fa61cca6a3c41b0719) (q (ReplayFast.packedGroup 6 0x202e4058083011220ba405c8b1010a202a49ac26f019d051e2af814689df13bc34348a190d224d406b88a09fcf145423f4fe58b4a191c31d4fe38a7214fc23f4fe18c8e18726f4c5df1bd13f7e11282169fbb3b641b1438789560e1a4a6c3f508320fba463cfc9126121ee4a6887b01ae231a7edc13911bd1d7e012875f06c53b4e2df8ed30bf13f660f381ce9faf10dc1f94859912e03e442c4fd591ca248c09b895491fb14640a648f9910a23f409d88f89fa717b417582189fa300c40d94fcf8a063ada7e6cec31f97005c6ac4f858bda3e127e4c95f026e23c27e3c07702a53f1625183788f4b1e943b94fc380ee0b9410c4fc18ef61cb27cfc0211f3d3efe03982169f7b00941b04fbb8db61d427dcc047039d1c6e0b381450e36041a37cc6f901453ede0d682789f6b01ec1f84fb380f2145c1f84fb19226241407e88609f5f01ec10c4fad80f6086a7d5c4ab07153ea6023839c9f4b00e47d24fa7805e0dea7d2c02903ce01aa421c02910851e6601d87989f47075c0df4fa1855604327cfc285033d188e01286229f3b10647444f9b852e3e6613e82769f2f17742ca4f958bc616527c9c5e31edd3e460b380a29c6338c41b04f8f83a635d27c6c1d703813e2e11c81be9f1300ec1ce4f87807639a20d5c1ab04f13e1603b82eb04353e0e056844a9f031b4c0e046cd88361b327bfc76d1efb004c0c64f7b87121ba43b64f79837e1cdc00986d49eef079c7bac03903993dce00f83a506c23dc671b83889edf167c2ca4f6d852a09e27b5c5e107dd3da613080cc9ecf002400280cd019609ac035415f82be058418380f29c3715ec2ba84e909c6386a7b2c30102c13d8e29b85229ec301d40074f5f80620dea7aec04703a13d6e27284dd072d3d664c985869eaf146423f4f558eca0e227a9c3a10ba93d4620d83e09e9f27141a846f18de21df27a6c3f706ca0f8c7a5c48309e211fa7a4c1571e8f02447a2c6ed0d9d3d0e14782789e8312ac79fc48308f93cf62d285949e7714642404ed3843a3b4a79cc6d10e3e050279bc30504ba0d4279ac5af07353cce4ec83509e63118c3294485890a2d5a797c28b05bd3cb6274812e9e5709a43274f2988ca01a2793c29703813c961d38a649e470b1c1024f2188ca39f278fc023091a354278ec58907353c6e023804115dd3bb61e58eec9e3300643674f178d9e3bf43bb8e6a9e2b10b47784f139ab20672788c52906c9382e20e8e0b07113c3e11981c29e1b16641dc837a9e17120c784ced906c93c1e24b847e9cd70e847354f0589e23c0e25584809e030e841bd4eff8a0e143c2c342a18b560a8277eced906c10a860f682a1039d3bee00a86d09df318fc2df4ef78de21d8277ac02b07763812779c2bd0ea93bc61da839a9ddf16a41dc839a9d8707547614eed805637ca775c45906f53b8e2d48ee29dd3005c36a4ee78e460cea772c4f107c93b8e1dc839c9dc30d4c2cc85949dbf048c76ec02700d53b6e6b083e09db31d640004ed780361b5276ac3ab07153b4e0e981b294c30ebc5304d67883a359c1f0410582320054082870b0da13b463be83e09d9f00540c642df85be09e2766c5a11cb90a4e14981b69d970c8c0c24ec9802a1b52763c0bb011d39ae735839a9d8b0774761c01703391f1616987c49d7308cc31e863a9d5702ec00986cf0dda023a746c2ab03a13a0e2d0837e9cdb1684018837e9cd710641f04e5d806206da72cc0711ab9382e1f08de787420fd41bd485f831235341c547d387761f4601d80668f930fec1f047c584fa09e23e0c41d07191eee32087b18c3e1d4a3d3c0791d710df61a9837c8dfb1b043e2418b83161bf23cfc85f1c151e7603c8eaa8f3700ac72e4799805639623cac18b1cd91e363608e6a8d5b1b0c3564771858e379a340c6c30d0119fe361867e8cfb1b0c33e46a78d821a9a322c6c50c8904860c58120823b062c08e411b8316046a08fc18b023d1aa636086a88d571b0435546418d8a19023a4c7990ee11c8e3cc8722831b1d240c6470d8e921c32383c7490e0d1bc63a486f08dd31d2437446ef8f1a1bba373c78d0dcd1e063dd87808f131f243c4476f8f921dba38fc7b10e3d1c163d887048f271f043d346ed8f821bb23c8c7d30f3d1b963e986e48f1f1f443ce45718f3615c23a9c7950ae11d463c985708daf1e442b846cb8f1e15c219dc75306751b1e3a8833a80031b1c000418d8dae00020c4c6cb000103060c680c082ef06240bb4e0d8aaa383273ec1951d0539e60ca8e7c9ca300c47284e7786a639e2061c029018539161a98e768faf1b143eb4e4386a63912707c3531c1d384e2728e12828f063c0a345c988c217226f9c3531be5033e0ca80ce81970654065437b86a60dea066c1950199057e0c8815e82bb06440ae43ef86ae0fba0c2c18f030906060c7818086f30d4c1bc437f86a60dfa23ec35908f911ee1ac847a86ef0d4c1bb439d86aa0e721ccc35507310e6e1aa839a88ff0d6423f448186b212021f5c35707d50fce1ab83f28267064c099412d832604b2097c193025d0fb61ab83ec87e30d5c1f84183831e060a6a9c3531aa504260c981088f2f0c2c3cb4dc780f6371a3e3c0371c851cee3e4873a8eab0cec2b887c70ea91d2e3a5833a8eaf0cec3ab8754889f01c47464449889e15dc2244ec182ce249275fcd4d0e4d3af6017800e9ccf) (ReplayFast.packedGroup 6 0x204c47388eb0532095431c8675117144e63128195031e208c84a8255125a18cc48046a18c4a06540c786a1026e208c84a8451125a18c449246a18c4a06540c88813212a1144476863111cd1a762bf83490d121acc0c78191226e23c434e86a1147544de09b8535126144d60c781910326219c09b885a9f771b0c15e84db1f7619fa899c625032a063c0c381910326245441e895f11b221fc4ae86c10a6a0af426d867f0f961f3430f909512b618c44ab855108a21b7a898c585069e1734329512f81821b743634ee781f20acc77381769fb73f6c48d512d8af21614039807b089544ae1a4834f046144a64eb83fb13b9449e156827a81b7008c06d8364a24b13c41f94e85865218dc742512384ba08c2890c29504e90b7616e8278a23f0f6c23384610bb5447616480e709d204ca88dc0010dd6022a88cc2490399445e2f4863a89ab1354332867ca22b14f40b0503f8bde40fa889c2cb0d0d033e13380cea22310241f8510f8bd2094410d510d9b46408c79a46f5883e08e437a510b873a116c1cf510982ce0402883c3f108b20fca882c6b10606440e1458278a20300ac1bc50ff8f221c9a87ec45d0ca143ee2d084991c853e261dd8f88a05f006481750f9883e36da87bc77d07c943d61728f42a1e7120c07a50f185ca3eba877c0290e0143b628b8480a1d7093411f8350a1d309e4873c2bf04f5397e2ba8577073e397c1cc50578bc6167c82b4fcf88363f3c6a34ff388b23f8c2408ff308fd43962488df2a1c7179c1f94e5186a63942171c2e321c30aa413d50df8e0a1caa86ec82f0aaa0fc286dc5a71dc1436602080ae915b088474b48758322064c43a80d71159435e32c8a1ca1ab146c869c659142943460368067005207fa867c4ab021d3e860c7819300863e82866c5850afe3b842ca8597082d36d60ca818f1b69432e43680fb11e943264be83ab1455431e2c181950b0a064c032806d00560f42862c195031e430e0208437015d430601d8583032a16140c983d1216a01b285fc3a100cd36be6d7819c90f71a6c142887aa17b075431150bb93aa0e9c4b850b992de07544dc4e63831e064c73150b7945219545134f598b0615e42c2857f1eb2121c4cc4e31804a38c285ac34d069e081c01c81fea1671c443a750b187ea3bf2857c2fb0d5142b610e81a0a15702544c746938d261afa854c6e5031140f61d783a512f1385616382bf039d07d61478e14816b163c2c481f506a2089c81e8218816702cc00480b4a14f052c29e8162a14b0f0401d839aa147019403584691cf9428641080f90ff9427e13b909d85fa09ea84dc5971e79426620e8e90a12f01ac03284df08d2161a6c2c4211b09425612d84570c851f8615e84db023e1f840605093812a0c5c0bb50918582097c0e28204a11f0af433e508d8aca0612845c0370229060e846827b02ff05fc18e81830982422a846c3230216060c845c5590901422627284dd073908be117822d06a1421e1848e7aa10b01d421b83ee9d070d541c78e831ebe14fc72850838b6e011c7fb839f09be0f6a840c5b50b2941fe2f3843d07dd40ee371805e8e0f1c1c3b046f98df21eca7d2c03900523e9416482c3207606d27d2c0651cf23e9283ec3250d7d069e00181a7039941ee10b8005001207342c481b2a0f308a42cf861ca0ef166c2d38deaa0eb08a420b50738ae6105a838c5ef06520c7c7d6506f89d6139c728506d8bde0c8418c8faca0d700c42d0807b0bde414c0db81b304320bf482c4e7180f617bc738903e9d0739cc2ad8e5109ba161a738c0310b423a0c1f88f5f09ca155429b8e70a0d317bc81f8dc707360e7c811c5532045419e23280cea0cb18fc2fc506387f20d82830c2290b3e188282fc233042d415e00480030432085c0d981b720a60bf482b505d8bd2085a82dc3f91db60d9282cc5ef1f5e085c82bc31b04be0d422a3c54702c541562a18162a0a706dc16381b2a0a300a40fa81b4a09f0ebc1b04ff7808e3fda826c0bb00bd412e2338650a08f00a40f39046a09314fc2c3504783660c140da5045899a044a821c1e90b5606cc00181cea083011c1cf503f80f60fba81ec2fd036d40ee2c481cea0731164225503789c21a1a81ac5610d7d40ce3748760a0631024118502f874e0d827aec5b71eb940b608c8060a0571554814c55b0901409e28a84809eeb086c17f821683df07bc7ba502588d609bc066502389be39fa810c41f07c9407e2db8047203d0b161628686a03f073480d821aa03b101c1db8586a037085c18c82c1202d406610d9017042d042e191810b0abe061237ac3e50dea028a7d7c5ef1f5d405e13282ff06a140562468362a00b00fc8025013937225bc805c195032600e4805501193a2055c4d3500b8052402a807c15712d940360c7819105ca052a805c1e700c940260ca818f2009376e01681910326376a803c2e70a41401612480aca007121c1b25001831e064c6a68d49071a070407e80ff10b93ffe01780ee9ffb06440c980ee9ff709c40a545458c36187418485450d613fe63b587a09fef16dc1cd4ff588c61942386c107071a1c343b64ff389ba3fc62ad85869fdf0abc34a827a9fdb14541f84feb863a15640a481809f7f033c06582611f7d3fa603a85eb07e13dae263847c8ba30b3c2e842b7856e199c33e48b18bde086c10b82ff04ce08c2417c4091ed5))) (q (q (ReplayFast.packedGroup 6 0x424c06085bd01f2070402686d285b315e41a182d8831705c40b585790686062c16cc6bf069215fc35a869e831706540c881391012115c362854d0a9e061c312863911a6025c14c818b10c219bc33688c911ae03e42688e4a8317136c0c5429983220d242bf852d0d6a237a0c5c1950322202422b825b0d8a160c0c385850dbe1b2c2b887bd0efe1b843218425018216e42dd838100960f644674171832a06440b581391012153c05f833102da05a418b8315117623242f2866f11b6218422b87e100a6013436a88a30e6e1a940e281bd0d461adc502416b831e0a6448a816b12b605c418b85e5129505c60c8829911b2063c48a816b12b61a947e482fb0a6a064c43f82d912ba136c15e86fd0b0a0d3c3278195107a063c48a81870bca18c44a5895704aa1544228875482d7064c14c887f05b2257437e819111b2065441e818f122a061c1a4857f023a1c4a0adc15b0ea9047612d84db057a0bec0c5817102d60cec38a811c83170bec29a845704b6136c15e875502d2055c0c542d98dfa0a640c9887f05b20acc3a246fd8532063c48a8191069215fc360871285b30a643a3873d05b2064c43f819111b2065441e818f122a02fc2c1834d030e0d242bf834f06761d343a786a70faa1cec4a986fd126e014c35a86871f9216e42e585350f1a07844ad81970bea08c44a346fd85321d1c39e82d90df91d1e0c78915062a1d16337894e8e7b064414c88d9031e24541a4857f05f61c4e35a8fc88dfb064c43f819111b2065441e8583030e0cec35385d112a51a9e38a84d90d190b660ca883d04b2096c49b913112b50a660c79135053204dc16c84d109b624ac336892e89ab063c187866f12110b660c78299026e065441182f1226a061c16c88f700a6096415c86a7125a1b1426a830f121219bc49785bd05720964029818f03220d241a7808102ae23e409082310e26065c39e82ba89ab0ae426a46a7832a063c41181870b0a0d3c32786310bca2494059890108a235dc1888963225d13560ab84d485b3063c14c8137226a0b6415982bd121219bc49742d9853204dc0c780bf05b20c3c48486a51262063c337892f0cb61bf2351c57906861a8a352c3490afe1ad2351c6bf0d3f17b434b45e58b0a0d3c2f242d9853204dc0ca818f104616141a782d904aa096c480892d0bcb18cc32742d9853204dc0c385e505e21d2c3a3829905e202fc16c46998b0a0d3c2e786528d1b0154340c157024117960c786c50d8624b4898892e89eb17ac2ca429983220d242bf82990d6a23c226ac05304b242cc090441180960f6214cc18f032222641898195102644d42c282f3053223bc20885b909ea136c15e86c1030e1d5c3e7865b0d01104615e84db09aa1b040c881951026061c2c2834f0ca623b412d87570f9e19fc3ef8191069e161432988ed0d3202fc0c7857f0b76238c2f286a70d56199429988e91faa0d9c20886968bcb1f7c3e780bf0bca196c35445e589b61a9484744d58d8206440ca8813030e161426a85b90cfe1f3c3ab84f584ae095412d88b5118223b43198f2a89ab02fc51e86c1032206544098583031e061c2c2857f069e194c51c88ed04b616ec2f9875711c63f543e784d511d20d9c24f84b184f619d424042d58bca1a5a14cc2f30d82063c0c88899062606544099135017e061c2c2834f032619bc33688cd022203e415989cd0d6e193c476825b0e961d1414c40bf831e06441a4857f03261a2435982d50cde19b408880bf0d1a44d425881371f9223ac27a88cc8963063c0c981110afe0d2434486b31262242449580fd09611a360c78193022215fc1a486890d6624544af8959129e13d607f84b1938e1a6c4e540bf8d1215e41a186bf0afe0d24359818f030e064c27a850109f60ccc2a788550d8202fc09c869d1f62244c26887510f1212c205fc6c1031e064c0888195030e064444688091192235c07c82b3062a134425889c70f161e1c35187170e961b2c05f811e8667063c0c8868c85ab15fc1a486890d66063c0c882d506661a3609e813b0d1a227a199c6890af20d0c35f819503222184199869f0d3a04e4404845708a2236c31888d28d3f153c26d82bd0afe0d2434486b310aa1b0427d84f5032a061c0c88585069e3eec36f85b90f9a194c33e869f0eaa1f0c09c880904b6236a3e1c195031e206412d8916866715fc1a486890d6621542a7857906861afc31287c3066521860c78191123204e446e4855831e06447ed47c3832a064434e8139062e202445d84570c66236a34ec195031e206422b8451122e18c4487454f831e06440c9885502722182199c331065e0ccc27d84f5031e061c0c88585069e136c7dd86df0b721f343de86530cfa1a6c32089170272236a16ac6890af20d0c35f86250afe0d243598195031e061c2c2834f0326153c32987cb05aa245441e895f10fe25744ad86c105f60af426d825b08ae1a7438b875702d204760ab811c85ab06540c7818705aa0b5c89a8137125e24c441187c312591f2e0ca81870322064c46c88f111de204c42d88ed05aa0b5c3e1c6c1057a136c12d84570eae1a763e787bf0cfa1a6c320454f8d1215e41a186bf0afe0d24359818f032216e489982d505ae1a742a786a191de04dc497454fa26a06540c381910d860af426d867f0f861f2c3e787450c3e1d5c3508fbb227204dc2a8854f02d6) (ReplayFast.packedGroup 6 0x1f7c3ab82b905660af445488cd0ad2173416242d78af20d0c0adc6890c621afa08ec2d5017e17c40c7811d226a04dc35086b302b60cbc16b84d50ad2136c1788653226e1e343ef864305aa047409b818f032a208c89a86a10d66056c19780bf0be20b5c17891370ca61e343ee86a7123e1f6c30f831112020c3c484804b00a623dc84885b90b9e1f5c33242f185aa047409b818f0322065441180bf010223e430b82f08daf1afc3398dea8d6706540c782d5023a04dc41180bf0d8a1b0433289310c160bc2352c6330d2e1afa350c195031e0b5408e81371046096c33280bf0322095c47c860f05e1056e0c782d5023a04dc89a815b09a2136c495866d0ad1056e0c782d5023a04dc89a815b05660af448486998cde15a2178c0831245056e0c3811d05e21a643ab87df0d8e187c0ca818f05aa04dc41180bf0be215e40c8834302b6159c040808311f23f5430b860f0ca61994355823b0d12189435f4699832a063c16a811d026e208c05f819108a6115c7ea86650c1e020447c46818b4e37a233bc6770b2904760ca883d023a02044a3411d832a20f405f811d04b61a0208ec6a10ca6065441e80bf023a1a064ad860f0d3104763608681032a20f40c9887f031e245416a80bf0be2160c1a68187023a15a434387470b721f5c3df8757056619bc29a46a1832a20f405f86170d33020c4aa468182b20b5233ec25b08ae36f2334c191032a204c46c82d5017e095c12d88b50c1a1992333c4570f621f5a332c18f032223b409b892c8cb717746e7456985aa15a44ae465385aa063c0c888c68c230d3c1a18219042a01cc12945f5845208522f9cd830e0600022b4c18f03221a8229ac2d5031e06444a7890502722322258c3d100cd0e162ef861085f708cc05942d98b4a3b8216ac18f0322053c4f0834d06920d3c1a1865709623cca15dd09b0d0d0ade2ee909a853310f4871423b84b619020c5c25b08ae1eea0b8c4db1de505ae6bc83e0817f06442bf818f029e02fc1a486b513c21a7c32a89e2817f0aec312823b032205ac0b8813d032a063c09d88010316226c22b86c5030e0d242bf82b5017e42543de82990dbd02fe0b58171027a04ec15a82bb047606440ca818f1002062c44d845704b61b140c9884d017e160c1a68187069215fc1a785b90d6e1acc51e889f0a5a0bcc2fa87510dbe23e436d8687113a0af42de82b70676220c444830f0346222c15681fe853314b414c42bb832205ac0b8813d031e04ec2bf83490d6a227c179852d04760654400818b1136115c36280bf0af2061c2c283430d7e0ad434b86d70bd61f5435585f3082a224215ac191031e064c42684d109b6225c336889c847705ac0b8813d0322063c09d8579069215fc1a1854909f213dc2a5889711260bec0c8816b02e204ec09e818f069215fc11d82f305331ad444f423b82e205ac09e813b031e06442a588930c72221c18886350c4a064c4268549112e19b444e82bd0ad20654400818b1136115c12d86c5017e160c0c385851b7e0cec2dc85bb0e2a223c1c783d905b2012c50e8121070a006c3b2418b82d605c409d813d031e06442c2834f0c9e062c2a586311125062e0b58171027a04ec11d818b031e06442c2834f0c9e194c352889f05e614b436085b9032a20040c9884d017e061c36f85710ea21f7439f87170ede1aa414c888f00aa0ecc1ad82b5113a44c403682d5130d0ad60c78193032221342c1857f057a19940908e3511290a6611d818f032216141a786530d4a227c2dc81951002064c426834d06920a6434c889d11060af4333805304b20aec4448121032e034414a423b831e064c0c8884d09b2136c44782991139062e0b8818f02d604f409d8191032a200422882b5112505c60ca818f02e220640c5845708a2245c15a890e831705ac2a7823b10c2136c15e818b031e06440b8888d0a5e061c1a4857f0a6a1b7c3e6867d0d6a196c42a46438e2e1a0229ac16b031e05c405f854909f213dc2a58913121e14d431a863905b23eb451445e5831e0e3c21a890b0b76288216cc3490afe0b6229ac579069215fc1a182fb8d7e0bec26bc5790b0a11142618a1e85f717ac16cc6b50d2d0ad62c2834f0c62193a11dc18b031e05c40b582b505b208ec2a4866d1225062e0c78171069215fc360818a85b3063c0b8816b0a9e135c26c89111216063c0ca8819032222342c2857f010638f448642998b0a0d3c14c42b5831e065440c8585069e115c22a891712160a662e58652847705ac0c7819102e2223429781951032153c0c38585069e1b7c2b887dd0e7e1c5c11d89170ca644c42e588f312160ae4346423b82d6063c0c88171111a14bc0ca88190a9e02fc2c1834d069216142bf863d04b608ec35a868710aa16e42d3878d0be617d448688f90532244416c8903056a1a3471e890a85b30d242c2857f069e08c420b859b03460d9c2ea4299831e065440c8349069e19a44818231032e068c47980530572078211dc18f032222341a4857f215e062e35a891a82e306540c8816b0272202405f818f0b0a0d3c0b888db0c9e179431888bb0166025435b899e82e305c40c8816b0272153c05f818f0326062c16c823b10c219bc33688c9022203e435b89cc847718940ca81910272202445d809508ae096c362854d0a9e061c26d82990dbe1b2c2b887430f7a1c84370823b0c86)) (q (ReplayFast.packedGroup 6 0x17c40c3856d08a62344307860b116e21543ab87df0d5504760c7811d11e6065440c811b017a0b5405f85790686077c22984570d3a243448b86bf0bfa182c34b41df8a9e063c0ca881900a60644446852f0fda0af426d86c30be2061c1a4857f0c861f7c3df857109f6152c3c6890f10aa1ac40b889170d0206620b8c5bd0fad04760c787ed032a206405f8585069e04743e1825511fe05c43198650823b02f40c78191111a14bc3f681951032046c16a854f057a136c36180bf0be2061c08e81df0b7205c4333891682e315e41a1817083bf063c3f68191111a065440c8583030e16141a781df122e19440cc86250d3a18cc48786cb0ae223fc3bf87170c860264212868d00960e041ec890a83bf17c42bc834d030e0d3c1a18457031615c431286430d7e012c2ef8205040e16d47b7411d831e1fb416a80bd0a9e046c05f85f10af20d341a783430ad613e427b854b0a92243c489811d0332245c0ef86bf09ae19d433885df0d2e3dbc1c281ff216a3fa416b81d083bf063c0c8888d032a206415e84db0b06161431285e504761ef43df86a70c86104448541998b0a0d3c3188650823b063c2b587ed0be215e41a185b9023a191448b81718c8e170c6f486be823b16e42a782bd09b61edc36d867e82370b5405e811b0276063c09c8195103224643f680bf0b060d340c886870b4e020404188f9121a1814866411b817a0b5405f85f10b060d340ca819102e21a1c08e81990a9e202408d81df08ae115446d85cb119d077e0ca81911012228c029825903be030208dc19503222024451805304b20ae40c7888d069a160c34385b90be2061c1a4809302ce025404b816d1176234c15a88db0d8a1f5c33e87bd0f7e1c543a0811b03c203440cb8283052a230a15ac5a70af206542c2834f0686064c2e5864700da094c226896f099a3ea20efc19503222024451805304b20ae40c7888d0a9a0d342c186870b72061c2bf81930df61bfc37087110ede1ef432288db0b9601b4467896109b20ecc2b8812106b614a406884a911a906661a68583017a1a1c2dc82d5017e06540c781910692064c09e8801109a0aec44182b904b2014c0cc889b0b96191c036888f1306261426c8455056a1cfc0f081df032e0bc406086fb0e2204840688285052a2222178c1b9031e06441a78343012608e41298886856b06440ca818f100211540c9884d09b215e42c286ff0e9203041d880930702108422688928333063c0c9819105aa02f409e884d032a20040298259057202fc2f881870d8a115c3eb87bd0f7e1d040f0801d0da21b3c38286ed056a007438a82b90dbe048429585291b060664048411d85aa02f40b8834d0b061a1c2dc80bf0be204742e882f1032a063c0c381910a9e202444688db119e153436284570fae136402a87bd0e921b7c1d9852b0a520c4e00f8f0885e30d342c180bd0d0e16e416a80bf0be206540c781870322064c09e8801109a226c44786c508ae1f5c26c80550f7a187c3a483b3003e06343b082bb0ea614ac78842bb817a063c0c885490cda225a0b8c18f0322218409e889c823b160c1a68191023a387c46e411d817a0b542c1834d031e064409e8e1f113902f616a8583069a06540c8811d11b2204c0b8825904b622a433280bd1c3e15a205ec0bf023a05c416a819111b20654409825b0cca02f412b88b50c1217fc19b818f1132064c42d87eb09b60aec08f80f901f6233433b88ea857704740b886690ca606440ca881304ae22d405f82d511b2096c332860f11ca14cc22983350672063c44c85f1030e1c3c38887d50ea21aac2a882bb11cd05de0b3816f1c5a047a05ec191032a02f44094171817e064408e87eb02e205dc049818f1132065440980951182025c47382d78af216141a783430c723a1435f844b070a177c89683f082ef05c41a4857f02ee1a2435841778326064408e885b02e20654409817700a622a402a88e300961fac05f8583069a16141a782b30bbe1714162c3d9040a081c2db8f6e85670d242bf86b082ef06440ca811d10260b1406086ff031e22640c9885b02ee15a43f080f901f6233433a88ea82ef05c40c8811d11b2063c44c83130fd602fc0c3817705ae0cec17788b50c06184c15942d78322047446c87eb05aa02fc36289690cca177c30382b38cd616520bbc1930322047442d82b30cde23320b8c191031e047444c819510260b5c4738171012a230431c86a282e304740c882d711ce194c0b8853111d2063c16a85331faa159c46c82f30d820b1444c83130326216c0ca8813030e3b9c466866f0ad20af4363833b0dba1c8c06081770096015407d88e311d60e3c70942d78322047432981710a6223a40c782d50a663f542b388d905e61b0416288990626064c42d81951026061c04b8ee7119a19bc2b482bd0d8e1b743c080c10096015447185c91c260f741c0842282e3064408e88d90ca60bcc36082c5031e2264189819310b606544098187065e0aec47380970aa23b9c0b882f085771a242bc834303220b5408e86bf0c4a1fac05f8583069a0b5c31a82bb0f950cbe0c8811d11b20bcc360818f11320c4c0c9885b017e17c40c386ab0fbe1d5c15982bd05e31a6446642c58322047446c818f11320c4c0c9885b032a204c16a80bf0be2160c0c3856f0ada114c22b84511faa1994473860f0c16194c45b82d70d56) (ReplayFast.packedGroup 6 0xcde01f911884071784888420184060d2c1004335878e4392199c22920ad0cc603a90c2865f17747f2432d8bd63fb218bc59b20850c560399008862301cc802430f85ca3f1a17cc3590f390bde01d879a85e717bc7da413d808604f208dc31f02350bc6273911285df01cc88742ed808a398a16bc07521890b562d490a485a30cac84642c58b6e3ea215ec07720190aee16884ee85730d4c83742b588d624d2159c0771fa50a862f78fac850716847af425b80860a8212cc5e3045206c40db80050052085c848827684af00641d7836284ab0b34097423b88be03320f0c3551bdd077e1d28fbc833315f42c0845b1f89062e21082391d1105de16d90ea82e3149c2b98524828f002409187c7028e04320b4c2391b0e18ac0adc7af0e6904f62da8e8c82770abc13b41218a761ac208fcb07163e106c587411d8b1e1624201837b08b60fba08dc6950aae1afa060c5b3208102fe34d89cc817b15e40c78191068602fc2f882d5017a030409d813d023a046c2b3856b0a96224c08f889f05e61aac3ed861f02421afc2ef8696824306440ca818f10021894318823b1135047e0c7819105aa02f4060813d027602fc08e811b0a92225c338819510021f9415985df070a16544488613010a23e208ec3490afe1a2435883328237063c0c882d5023602f4060813b032604f442684db032a200436180bf0be215e40c38343023e0cb418783111116221c0ad811d113e1aac3ee86df08a6115c448889b0bfa1a9208ec0bf02361b0c16a80bd018204ec09e818f0326064442684db023e0c3c4458311110e056c198819510021f942f88579030e0d0c08e87530c3e0484448808511f21834309889b0316189436b4121823a17c40c781910c16180430b81211135056e0c781910fca0d242bf852d0a56227c448815b0c6e0e14358415b8af20d0c35f8673070904860c88195031e20040b88641110618940e28610823f063c0c882d5023602f4060813b032604f442682bd09b6065440087e50d8602fc2f885830af2061c2c28343023e1efc09088f905de095c0ad856d0a5a14ac294889f11222254305889b0cfa19042dc85bb0c4a223c35f8367070a16cc1e8415b8fbe17c40c78187032215c4355811d113d04860c88195031e20040c381210ae2114c22b88910c1e226a090c18f0322056a08fc11b05aa02f4060813b031e064c0c8813d109a0af40ca88010d8602fc0c3812111f2047c0adc52d0a56227c30b8890823f0b540c8818f017a030409e818702361b0c09d81951002064c42682bd024223e426d87e5017e17c41a6834f023e227c08e87530c3e180c30686131136096c33381710eaa16e444182ed1112068c2ca85b503fd048617782570ead047e08d82d5017a030409d818f0326064409e884d057a136c0ca88010d8602fc2f8818705e61aac3ab87dd04b6095c36f889b11f2114c3078890823b06440ca818f1002114c22b88910c16226a060c11b05aa02f42a782bd09b61b0c05f8195030e064408e854d0272202408f88db04b6115c06088af02420784296852b10aa185c4684121832202f416a811d0272030445781951012047c46d87e70a9a046c2a784db0d8602fc2f88583069a061c2c2834f0096014c02a88a3119e048442a86030c2e234429586670b720b12090c0bd05aa047409c81910a9e065440480531146012c06088af023e236c22b825b0a9a046c15e84db0d8602fc2f8834d030e0d3c29686670ae205a42dc8757040e0bdc0d188c2818306540c880bd05aa047409c88090a9e02fc0ad852d0a5614a442a88d111aa180406080530242228a060c0bf05aa02f40ad852d10aa047409c81910a56234429488d5032a202408f88db0fce046c2a785f10182024c04a809711760b5c4694121832223443f38195101201540bb85c5119d03060ca81911012115c12d82bd09b6160c2bf80c10df61bfc38887bd02421f5c06885bb09520d9c4674177832a064440485830b0a012c02a8de5119d056e0ca8191017a0b5408e81391012047c46d845704b61f9c2a6811b0a9e0af426d86c3017e17c42c1834d030e0d242c2857f069e09540c586670ae2228c31285b90b761b84467815b10aa1ac42ef817700960b120bbc177018105a608d82d5017a153c26d81950322047409c8809023e236c22b86c30a9a061c2b886e1017e17c433385b9057a0954451825b02da0c5c18a80c1117614d4025909082b7046c26d8187017a153436186df0fba02fc2f8857906860be435586890d7d047e0ca8191017a0b5408e81391012153408d854f057a136c36180bf0af2061c1a18283023e228c0ad85710dbe1c5c3ee81df115e095c0cc88d10c1605a445b86890eaa0c5c35f86331175077e1418195032220242a782bd09b617c41a68349069e183442a86ad1186068c14a80d10242012c02a82070b9e233a0ccc195032202144044169850617c40c8860f0c1622dc355885482b702f416a811d0272064408f88a3032a2024228845511a6233c2e78198823f02fc16a80bd02720a0c0ca81911012153408d854f057a136c3618579030e0d0c12a845111a6056c09c8191032a20240c3854f0a9a0a0c12a845311a2182c42a860f116e014c12c85f103be1aac0b487d90e22047a141c1910a5a14ac42a860b11a10956029825903c305dc2b886e10181077e0ca81911012)))) (q (q (q (ReplayFast.packedGroup 6 0x3932314c62911d5245632385d29227106c346491184fa355a475cd4d1a920e2447581be83bf0e94365876b0e5e077a33fc3f91e11146e2f5851a88ef12bc26d847706ba19fa487c16704721bfa486c1d30381242623189089217175c484c26d0c9d241621e832e920709f40714901803e063247fc29711b51ede27f841b0f6d1b2e39687370d9523e62d38e5a91ef140467a48f3883e1a32399c733031123c627f83e491df191c2ea48ed8906360a475c1d31ea5220e01188828c5318f431448e98da6361a473cd491b0d23960b3814491c713fc656419d9c5e06722e4c5c903391cf63478dc3043a08cc39e46cb83ae1b2a46fc55d0d7d236e0b388db0da111ae1cd846b073d1f9e0b387e70da1237600f86d491b71c2c0834293844e0a4a46cc57d0aee118429083ec9193402c46448d78c7e3b4a322c0230c89235632c8be288d70b5c21b846b2109234e32c865717151ca600f872891a317b410d48cf8cb2321a466c50307c523268238f7703ce210c0e781b504ba0c8470a8350918f385479b48c38a5e11ea2a5c5e70a9523062f68cac8cd319a45be46678cce34d245dcbc90caa2f1a45ccd130caa344245bc3f5207d22d624388b189fe358a457c48709fe0fdc6b148a9890e095c76787609147075c41148a18b12133433c489f8472028a44ec167083e1be244dc019112b0ebc77e488d8742120c1b1488b81062312444c233052e3d72443c025050a1234383c3f90e0d220e1d7902c90ff2c942cb8b2090c33b6c7de480987ee202242dc3f51f79215610e8081042e08cc04e483d85a636a2411c6d31f151106220842f0b0d20662648441073d204e20f8cf690131cbc3bd8e6b1f791fb632b8c2e8fd714946ba47518442008c20081570ea20d9237cc2390df2381a3f3c71f02891f7e1f987df07dd1f967f58eae8fc319e419290348fbf0f9c7fb902301811f7625c839c8fb708847554061875604640ec80608fb307640df47d789fe35ba3eac3fb09b51f3e3508bd88f9b1a7463347cb8046123478446f187f6355437883e28f8f10746db47c38cae305a3dfc65718511ef618e81808f77075c78947b79d6e18ca3d8c41d1ad1056e31f815a8f4f12ac3e046d78dae16642ce8d388f3b107403747878f0e167c2cb8c7a8f372e8c2cd8bca8f272f842cd8c288f1b2f342cb8bca8f1732fc2cb8cb88f130e9430b47879902166c69c47839706165c5bf47819a32165c68e477f831a1074768476f8efa3d42383cd830e0e0d923afc6ef0e591d5e1d28efc8ea732042ce8c548ea33bdc04846c780421b1a330cd2f0b3a336a2fbc6610bed158e2b181808e9f08846ab474d99b61664694474b9852165c61747499a52165c6974747880208840484745880208847a34743976a16845d1474197c21684601473f803a006c59f473d83ae36bc7d1473b850a17ca394c4011e111c8e1108d4e86170574180830b04311c86135823a8e2f007c00d8b648e2b019473c806a8e270bbc128843d0f4d1c462008e868e1f367c04f46ff9bb20e2237ec421047201ba37dc233037d1ba632a8b7c8dc3059c5ce451b8a360fca360c3a70d811b7e1d2876d0ec2077e1c4894d03bd1b762108e908db719ec2e046d799c6165c66f46cb833a14947d146c7850a355a362cb630b322dfa361c2ad1fb10cde82f80a08493162c2c482491d6a0cdc80d8e668d833dc481746b38cae3112356c3891ff23be22e4c5c90bf1184e23686128d57437c7cf46a79a02165c68246a58cae2a42351c65718c5187e1d384870c3d1a8632b8be08d3b195c6364699874e0e22320c3ab1ef61902347c2e704311a3627f8db684ab0954034467f895e217a095c12b00c919f667d865519f117960ee86410bca3e7a33bc3a51ee2077a336c3a71c71056e314815b1f4519ae32a8cda8cd319545bd46678caa34ca332c26106a1194e1568eb48c8b04641d7825720660182321c2ad0cf1190601083ab03ba40b2319c4af071918c676c825688ef13fc3c184768c3f0d8c71b8617895e0e2a309cae50cae2b7a308c24b03a1183614288a089db2bbc32b8af6825704ac09784ed00d1182e1a88e110b06133a303c5551ec518160eb81d51491180e2c5860185c209ec190821a8bff0fcc1f785530a7214822fec2c909c604c22fac4dd09511796373872c8ba30fbc2aa852083970ab40e545cd8afa11322e5c1a10bf617263c987288b8f0a5417390e68b8b0c8479b45bd874e3bf22ddc5890b750c0e34783028b7712cc844847c86070c0c358457187e6441c7f8456f8ae615d4254456d8afa1604254456b858604ba2b3c47d0ace12022b4c193032203b22b3c5370951154619486be8a9f40ac223454d8b1219e4271855d099d152e21a83f3221a0fba167c2cf0d0d15262e386788a6b0ab413b4533a0fa19e2297c5370a7e0fc2296c5570b0d14ae1d2838a8a531ba43d1452785ce09e2292c21d20bd13ee28a832d09ef3fcc1f944ef8a6e161a1e0c03b07820e7226dc4ff1af513661728278894f1334022839c894b129c2bd84a489af3a7c1b144d5874e07543af446ba0460fca22fc0ed1bba03d222bc3f507423bf205ac029016909662cf825888a7079c7d244518b423a0a212c07b20b1108e1da901c882301ec45843b3a03e3d720ccc45903310ec620490dc870b004c763433b819e3efa19cc5e30be9) (ReplayFast.packedGroup 6 0x205c04d882c900b06540c78191100a026c40048bf831e0644042809701062212418c8bf032a06444188089101921f60c78193120e21f443180ff1101241e48e895101f6241a48ec0fd01f224727b8c9971d5625ea506ca0d1d6a281a7b0c98b12d604144c44f5f83a6068c7584a0d9d6a28341d589769ebb0d340ca834f0326074c10290bf0e711466174851901793d4e157810c9e8f08cc7ce48bf8106063c0c888bf012a224a799c3a11ea93cc62d6863a9e5717747b74f13832a063c22190d89dcf177c7b74d4f89e240824fdc99d091a262248fc9fb0cae280a44ac579031e06442bf814d02960bac28e46d986920d3c81846239a9e123436c420b804a06540c98efd00020e846bf8f8f00d907861058ee70bde0d5c0f0859484170d6c2c2857f20ea0d241a786150461078610581e106b616142bf9075069a0d3c2d385b3218207fc863420b86b616142bf907506920d3c77382310c2a0d241a78357046216d47ca41e19dce17bc1ab835b0b0a15fc83a821d07ea06540c78349069e08c430a820b112a0c447898195031e0c447ca81e10b563ad43118fbd03ba1d743768f2a912b00641a4834f04620d5c48f8f950b4e22544f7491f843a3cc447c891f13f93cc61d786f70c45247e00c821d123d3cae1c2899a84173b9c10583e706b616142bf907506920d3c11886151dce0d5c7ca89730bde01ec795897312ea009436a86cb0b4e25fa795c02506b60fd42c28f2b12fe420c81e8efc9e5717bc1ab85ab21993c4e755898e9e230b9c6f5867304f53bde4ca87e7137d3bce13e85689dcf0d6c47ac5850afe104a1cac2e70179082e6e38419031e064405e820b029a08241ad85850afe41d410e83f50b060d340ca8349069e08c430a860f072a0b5c18883d303fa23d476d8ee691eb0d3c1a681fd0b0a0d6c2c183d311ea3b6e2d385d491eb0d3c1a681fd0b0a0d6c2c183d3031e064475a8edb0dee188c47a88a5127a04e44e74edb93de42f44fe46f783ba07644f243958dee371c20c83f51db60e547688ee71d56263c4cd867713293b9e4b9897f0cee25e276dc3571f293b4e2bc8585072a16b422646f79b8e0d5c0c78579032a16140568e5b0cb61bda768c5790b0a16a42d2844c9d9f007c77e4ec78b661652742c3571d093ade2c181910afe064c24f80ee9d6b40f44bf83a71435127627882d30179126e24d849d0b0d3abe02290449233166c48c4e8d84ca0812742c0351ec13a0e29f84a29cd70a1c13b4dd98b4200c40f88dd900d938ee1d28e3a9ccf38fc0974e63855a427429a46af8b6a072a2a0c6af0d6a141c2a0847e9c9b14d4178903708f9392e273847c9c93073c12f81d09c7f138c274847c9b5f13a46d74e3d89c2444a71bcaed15ea106c5754e358b3638fa70fc4dd0a82161a70bc3090d6136e66dc86be9c2700dc08648f79c26301c47b8cec9c27384c67d85031811384e27f84fd181d38462d385d69bf3167c0d94665864219926fac5a1036537c613082169bdf0a3413c4de580e60b9475d82791e6e08626eec22303e206ca6ecc2670365053e255847c821709c4240847f01d2053c0a880710215058e18381629b7f00942e2c3a51ea90a2615f868f0b8a370a079c29f051209da076c0ed1bf203ca6dec6571a4914b629b852c9b67005c0ea8db2819303240fd83cd00d936be073812e926b093c49a45019b5e13fc2808cd69b5f33742818cce9aef35bc5f18bd909fa2f5a6b7cdf50a0614046334d698bde01ec1708df09a2300c470b4969897e1202471c8e3196e2fac2818ca291c7238c28084fd17d1238e4718bf48a5f14bc4b44d058bc64182671c005042d337e03d85ef042d2f361438bcb853e09da30dc59f0c352ed67b584c7055e04ec8458b4da23a0442577caef02e12c3e14d8043161e09da0d3c23d034d2cfe5728ba302ce2f82242c485191e324c2448b4c890b2cfc2428b52967f12342438cb48e0f12343834b1f9c1e1482587c29d05920432577c5210a7240fa0d3c1e3034d158e0568563016128f611885e30435069e1118a3d0b1e162c0d341c980860aac0e44a4985ca01dc1094a3d844608f483d40e18232005407049158b2e245250ec5970c8e261630e8619061a39ea27bc58f09ee0fc24b4c4dd0ae1258e1d58f5492c314dc26e85530b0d25764ae8e0492bf0fe41f1495d86fe408c23f495b9c0a0dec26e904892b314043f343278cb22cb212ec25d064d255e0ea8ec30a4a06fa4aac27d042e09dc1198297037902760b3809c92a707e40fa470780361c1a05ac1f10169236622d88d880c300540304711803e1c4230fc0230c3d13d61ab84f4919300e4464494f802a40b2361c5b50d851c4e2f3871289f717ac27d44538696114a329c5b50ca50a4e016829292970d646f5481980822062308c5b10c211cfe00f873e8d1f17b434743b18bc20ec23e9c02b0fa5146e03c851a878316a41e044a78b66129a4a3c35700823d82193c153064e094a49bc3571c9124d61208350926300346f5492f9d3e095a42dc3a110b524b620b83ec92570ebc0ee904c924b075c0ce492380f6162c2c48251087a085c88b903f04d23cc218ac4351b45069e0d881a70365092601f83150491247e6ac8ec282c30d547c34131826215ec0b0491b804e1c0248cc1f9122f00a40da424980e60922235c075086e010423548eb86ae)) (q (ReplayFast.packedGroup 6 0x1ff425790272191014e2f687e3042206540c78311069a0d3c3fa82050ffe21f4173868f017a04e402988030dee19cc7db85949007063c0c990ca80a706540c988411102014c49d47ff8cea1bea3fac5ed0fc619bc43e81110af2160c267835920ee17b40ca818f062212ac86d82110db20e2c3b1876d1afe369c7bb8019031919be2d385ed0fc606540c78311069a16141a782e7017a0bbc09c90771bd207f4327866f0bb11f8e2c1858507b2436c1e946fb85ce09ea36cc6d9042104e61ab8359112a04e236cc195031e0c444fb82bd05ce370c05e823302721b6439b81bf03b2075450d907713d11b667648ee91356376c4f44211832a063c188897504220b9c6e180bd1abe13c428a897b0db225e40ca818f062225d411982510386260c6b98736888b15e40ca818f0b0a02bc22280ac8db306540c78041015e02b420c8233038637541f24211872a0af44be81110bda15e41a683490afe0d3c1a1851f05ae182c173811112de0b5c4bc84af032a063c1888975043608641198211083240fc0f089770db2357c0e187371dae0bb66ed896c842304444b78195031e06440c98e891d22066e850807d10b10446088818f03260abc5da8e1304f625f41738986827315e42bf835706b2147a09bc2710ad10446009891d1f420af40ca8191032604444e8813900ae016409b87ef0336404209ccfa10026044409c891f033724747d082ed1f52066a09cc91d069e3e841a6804b027207f410882bd00260444808419b93ee0e9c4fa41399f420af40098111009624741d08ddb134e4044108819b13ee0e9c00089f50dd61c0c1418e5107ea120c046805501bd044609c8111009624747d082bd0af206542c2834f0686064c17689d521760eac73789d313b626347a389df089a094c210823910f2015441b41118272012c48e82bd031e064c41889d521760eac73789d313b626341a985990df60abc08884ab11f2169c7ca89d722523e9237dc353057a276427880bd05ce278c27e89d70bde371c49082f2842306540c8819310060154427419b831e064c022810d05da0d5448e83a11f420af42bc834d032a16142bf834f03fa08142d4859b073637ac29080bd04e2360472d8595000a08442f48f828273066c1768137031e064c0228faa826f247415e8579032a063c0c8857f0326015c02c87ef0fe204e409b87ff200e1fd20cdc91d057a15e40ca818f032215fc0c9819b00ae01643f787f1027204dc3ff886b0fe90d766ed89448337012c7d0834d069e066c0fe8ddb06ba1bec4a28e6f02ae209237dc91d06ba01541a78fa1069a012c0cd81fd1bb60e8437d83a71cde1f8a412c0bb13111f8e0c98191031e21343998001012a1c0c4c4899301be120c72846fb86ba0d3c7d0834d0096066c0fe8ddb032a063c4d580bb1dae265439b803d00e61bec056435d869e3e841a6804b033607f46ed891d074220943f189ab1dae000439b86eb0e0602341fa81c105060a5c503827706ba240a3f1c191032a20943f1834f1f420d34025819b03fa08142cd82bd0af215fc737884b1f6a147c41585209097212c0cd4825869e3e841a6804b033607f46ed8945104a212e7da80bd05ce0d3c7d0834d009607f415e8e6f040a15e42c2885d088e3e644258659133e1074514485d86ae17bc45e8dc6905701ec17388d0904b1b4c15e8579031e15fc0c98f5f038206fc14b8233021a09ec00482e7042e17bc291419b83360af42bc8195031e06442bf885d1006205409b8139104a20ac435c2e7176a148242ec91d031e06440c98055109e21744358ddb128a1ccc737809502ae2622435c9e90e6639bc855419b923a07541a78fa1069a012c0cb81fd057a15e40ca818f032215fc43580551006205436a8137027220940cd882a90d70af42bc818f032215fc0c9884f10ba1b5409b813910d621cc0cdc2e70a4617bc03d819a9cdf063c0c98e6e9f3315e42bf89990a3e287c20e80bb1095066e3968737038206fc14b8233042e08747cc819a9f7f42a402f4fab9f7e043248ec91d10623eaa7dfc2971f013eae0c782af176a09ec50c82e721ad20c602288309f0f00744f44f7f93da376c4d74f478bd20b62737c03d219e063c0c9803d00e639bc14b810c923b063c0c982af0222384c13d82e71e8e24744c3c659130d3d1e7bf818f055e064c7d58110870f10641c34525814214940454ed1883e23c2425c195031e0644406881f0272212a222c25108891d4624387509c9f27544a2c157135520162d28dc08def201437b89fc92433b4486648bd9da2393a41ac9f71f0e25d2402c1d503b227ba04cc195031e064440288350132251404088bc8133025404c89209cdf00f40ca818f1cde3d1c0574fbb804606327dac18f17692526012819e91c31674310483f83ba209a405c1950322202c470883f010225227d8c5790afe01dc49b852291a30d3c1a18deb11a216941294fad802625b27d4c191032612647ff4fa5883a1f046b283de9f3b102473b4f8f8b563b827c3c3ab13f93dee00b81d51ab518e61a4834f0c7208c410b4f7792ee27d44ab89e69be70ee46f94f5d80f2052a7a9c195032600ac032806707963d724a8c4ab10bd2476263897c920f00142bc818f032215fc05e814b0a3d22fe1fc87ca8c5b18b42e94831831e064c7a9482d80360632402c195031e20c445f88050112) (ReplayFast.packedGroup 6 0x3d3c0ff90c103ae102445343ff822202b4045827d075a0ff66ed89b8875b00746ab41db815a020c03e81111e16076c4de432d8caa27320b7c0ad022205bc0edc4990eb905be08889c1090626f40b6c01f0cfd02b6045827d015a120c15e80d58222268400d85f2817f063c0c887f4815b044405d896f069a022c1a482951342006c0148195032602b43e98eed1ca226fc1d080bf0912270c4a8847c817f0d340458349052a39441d08111137e02fc4e0841d1ea902fe1a78343069a04441a48f4f01160a5473683f51ca20e842d0818f0afe0634204876d0f461eac35a89c70712235c04b89c90d6e02fc49440ad822202ec4b789a1003606444de848d015a06343b083650106021445940ad82222684246834d01160d2414a81950326068c03683a11fb9022e088808b137a1ffc336898b100610044e380ad0b3e035411481b681ab04442c1857f005a00a44d084a90ff502b60458803104a04444de8401138e17841fa866d1316160c1a6819503220d242bf834f0686064c4dc80d501e2127c0b68569000a009c196896f0d6202ec31085971e9e081c88f80ad107d05b6088808b100620941fa89bd0802271c2f085830afe064c0c889b901aa03c424f8fb3136e03441fe83ff0cda262c3ff8965032a061c10e82f3207e106423c8569004e25bc05d81db02de05b440387ef10220a042688e2d0f2905b600f81871aae0a040b641db8176007c0ca818f0326027c3f886f31afe1d6474b805906c505b60ac801f02da05bc48080010ec235fc1b18e97075a076c3aa40d58222200c3ff808b0b0606442bf89a109520a1444580d4904b04444de83f91381200e08887ff01160c4c4de475d8cae270a336c111011626f43ff875d0cda1f2c4d0475d8222022c4de87ff0cda26842c1857f095203540c88401010602144e388c511660a1411489b88cdb04444de801f032a063c2b480050006009c057896f08321d741fc89c105ae19b44df475d803e04441b2875b0eba35343bb8699137e0b5c1f089c08fff044404589bd0322064c241848d01e2268239ec69b0b95022e15e811101161cf44d0801b0ffe120c2f9408b8222022c4c5873d13420a144dc82791a22168401881b706a60d340ca818f069e0c44106870121b60812045c1110e7a26844018285137209e413b8d110b4200c40db82d3052e074c10e82bd136e055c00d81111dae00046d487370dd6022c05d8095202606f44dd48038ffe120c088873d1342006c15e85f38be626da029c07300a51ffe0888657138609dc33a847c8ff725bc05d80d48feb145c3d9c07902991ebe1d08e5081ab06540c881931072203c06a87fa8e7b00bc2b4473586920d3c2ce82308db310d412944458222274c4c987e713790bee17d839185ce449a028c195031e064c40d80510fe10bee029834f0686370c35b8252827308a46fc40ad82220d341a4834f068625bc7a783af1379017e1a68195069e064c10281ff007600a40334053869a06540c7834f03260c4402980351b6a017c05681390722434209cc05f00a6065401a818f06220d341a790c703fe02b42c890ee815b017c0298035032a063c18885ed069a16142bf834f015a0d644a58139218e11140ff832d1ede168420b4139815a252c0c7805f00a636d40ca83110b060d341a781930fa604e4014802703fe01b41c78566815b02b41aa82d71bd604e417389068273017c0298035032a063c188834d069e064c03281ff034a1a3a056c05f00a600d40ca818f0622160c1a68585069e064c863813903fe37ac01485a10961017e1a4834f00be04e42d390771bd202b2108c195032600ac1e5806680bf0d54108405380a60d5402f82118b5237ac6f4859b06920d3c056c2310d1d017e0ca818f00a6010405680af08323c4c16b82110622017c17d89e5002e06540c7831105ae27e417380bd031a13c487b42fb832a063c188821100a6010416b8f13015a02bc20c805f05f519be36a86ca85f71bdc00982330e65017e2c2834f0ca20d3410282330bda15fc17d86d9082a1cf402f83a1050619bc51983af141d19be1d08283032a064c39a8a2107f619bc02b80590fed1cd61d78a090e6a284239eca0113fa27e44ff87358c7e0fec74046d98b0a15fc114859f0c3a06cc018841280bf08cc1aa805f146a004c36a87b30c5519be0df87371d92376c4d8405f83b206fc39b87350dce1dec3d7894f00be381c3e48a2480bf06442c185850afe19bc1ed8413114a24e4009808300bd19be2c2857f006234442d081b3045226cc20a8d8b1cd90bee088834d06920d3c1a189bb1e9e07647bc4053842206540c783110bda04441a68191069216141a783430db21f8c02989bb05f608147a786b7075607644e48651104e229449f863f138e19bc4dc8229010224ca337c2110db20d3c1a1834d02220d2402982fb1e9e0eac0ca85ed0fc6063c188820513760764413819310da013439e405380a60bee33786fa82730d5c005844480a7084436c8053075606540c78311069a0d3c102883502721fd44f78017031206540c78d49200206fc20c82fa8ffb126423e47f5941a0d4c2f687e3032a16142bf8193050600c42d081b31bd608a420a8671204e4324257882900aa21c209cca0d06a60d341a782050bda1f8c2c2857f00ae016437b8283006216840d98deb0452105433881950326))) (q (q (ReplayFast.packedGroup 6 0x694293827d09a200040d18d7f02ae26a46ed81a113cd068e04586d10e3e068a02ac01f034a015403d82fa80ab06940c7819100aa01dc47e889480ab01544eb849d034a06343b083f90322064c6ed89cf1d52120c17d800501dd127602a81a50b0615fc24e83f913ae12a45138f570cae287a044c0890a31023e0c88193011e215a24ec055034a136c24e89a289b7069402a87cb13c212760c7819100ee388a047c195032621dc04087f680ab0694367871d00a6015424e83f9011e136c4c487cb1339136e1fc808b12021d843be818f0322059c04488910a32055c11489b30fae3d344d7449d811626b44cb81570347059c09f849d0659023e4808761011e263c4fd8ea8811f022c0c7819102ce02244488eab02ae25b410589a480ab069402984db07f2015478484830d1e00147fe405580021bac0c88193043a023c784848301e209f477e8d570d923aac02a8057131e068c43746c98d9225cc0138ffc8d93064c0c8802d01dd136e0d280530116265c0b380890a32136c2008a23045227ac6ab827d0a4d136e7b88f09004e0c4e2418ffc811306540c7819101122244040881c811306540c781910112021440041ab89e2257a0d2c5790afe069415e85230be6007c18989d713c60fe46bd84fd03562762189c1a5057a17cc2bc857f0a46007c36486d9062618e426d8a2e8db3069485b46c987f242da336c4fd1af516c6336808b0d92287c2d88a2e8d93022c3f3895909fe28a2336c99f0cb22662189c47f09060c4a31cc5031af516c628187e6893f0fe41f189010ef906ae785847e834b0af40d281cb0355081e2bc857f0a420bca0e5c07520fd06ae1a185790d7d06962bc8343207e19b42bc903f00f60d5c1a683490b0a11340d585b10496396c82e82070396069414a8534840f0d341a4834f1bb605bc11882b7040e1aba0d5c1ab0af215fc179852108da127c81f84190bde01ec1ab85f3003e27443648ddb003e16142bc844d139e1b5436589db056e18e2364c5831d2212ac2b343d389e21f9a0d5c08b06ae17cc00f81ab05e601ec2f7903f09e210643f386c9132a24046d581890d9e1b543b689891a921c743968ddb028a263c36c899102de14d41e9827d21591b66045819503263d544ab83a1071a25ac03680ff12191b262bc83430cdb10d435f45f3942a19545094519832a063c0c888fb110a020c40b44d1803600744d48ddb13cd127e50c80bf13a90f4e4ca85830b0a0f4c4b583a7101512261d38f5487ff009c07741ab85a602f40d5800500123ec2102c27d0d921dca0e3c5dd1ba506ae16981ab1bb615e42bf80bd031e06440a5852304f209ec14b827d1f5e0a8410e8233224e071c1d689e6838f007c36a872d0e6e06840e189e4835715e42bf82d3017a063c0c882050296148c13c8359069a0d241a78343207e3ebc15081c707fe094c055800f03560a521ffcfaf069a0d246e881ad05290ff61a7834305ae1b620e3cfaf043a0a840c781910296044413d829704f209f41ac808b0b0615e40ca858503260c440e381c50496003c22680110356159c255838f00da3d8446d8d57139d0cb60b38f38840b02f42bc818f032215fc2908f5d0a39076e0c78191029905be0138ea481d7120c6b1408b8222022c4e540d586aa17a46e9408b8222022c4c5865500a62732056c353069a0d3c38082048117035404580eb0832044405689bd02223c241fa83f9207e2702056c0ad02223ea43ae40d5815a044400e83fc811704443ae8483015a03ac20c808b04fa04440c8819306b23ea407789bd002200140168027057a11fc088896f137215e42bf8d571dd2000410e82210e5a1b8c4e3868f033e24ac2f18523217227141f790cd0b5626ea056c0ad011604441a68349052a268400d80d50906122424689c3137a05bc73689b707ea055c7a2808c81ab0444045827d01aa1d740b7c34901160d341ac829501d602b408881950b0a15fc05f851913822734358841d083e26fc4e485af1e56271c20a83fb0d36211a075c08b04fa160c2bf816f090603ac25181db0a3203520edc111065903ae6ed82bd022203ac4dc801d1222022a075c111136e022c0b7834d06920a5407589b9003a09f42bc857f043a08844e381db0012003403d89c107fe067c396877b1d36273417380bd09e2147c1ef849907f226f21ffc111137206540c981d300ca25bc85c81dd137627142d583378b2e3e520edc1110d1e0cb20b7c0ad011609f4088834d069205bc4dc8295003a3ff400281db075a1b3c1108dc9138e178c19b41db822226e400e8d8e82df04440ed816f043a02b4088801b057a26dc0ab911a83b702b408881950322064c6ed89a103b620343fc80d71091076e08881db1bb626841ff8157057a26da1ffc0ad032a06444078ddb02222684244848d138626f423e838f1ca1076e0568093022206540c883ff03b6203c6ed89a1091212344e189bd08fe383473641db822202b40ca8193093e1fcc0ed8832893f16140498579088e04440568195031e06440448ddb1342055c4db80bf00f2270c0a684891c1a21121ffc0ad022206540c88193101a1fe442481db81ae05be6ed89a0815b044405d896f015a009c7fe816f015a044405d896f004e024c0ed83ff010a376c10e835702220d340c88349069e0d0c4dc8221138e01ec2f78937042e3a9412989bb056e) (ReplayFast.packedGroup 6 0x17e02a804f8b420d4c6e8404d810201fc00d804d009e0bb2028c08b0222160c2bc8381095e133c02f404f8112015472882830b4200440ca81930fa6019c0048035009e3ea44d58989011e017c23c80510832107421089ad21c626d2028c05506a615e42c280511da637ea047c0551f5226ac255838300a238342404089832a063c0c8881b00fa223a028c195031e0644449807d103d013e0c98055032a1f4c04581110b0615e4267805f1bb6023a026c18f03260144026804f10c501fe040807f0111021e2bc834304f61a546dc407f80aa006c009807f06ce021a047c9ab095e26ba043c4ab032e015404581950326376c23e896d1efe1f4c25789aa80ff06540c78191010e200403f8890810f06540c7808700fa2072044c3a10102015404581110b0615e40ca818f0326006c009805f1bb625b43e984cf13560e2c3b387690e3a1c2c083829704f60b4c15e89a3028a04fc278808700fa11fc1b3881c8103007402a801b134a3ea44f6865713e1017e0ca818f0322208403e889680af06540c9806d216a019a02ac2bd01020d5c02a808f015e178402b85a92199015e05f8081011e0b5c02b80891336007c0d181571362017c06c8027074205ca06cc0572162015202fc057011602fc040808f05ae02244cd801f0d9e37240b38583032a063c2c2819307b625fc05d881b0fe2027c02c8419102a3fdc02f4089817e020402a808f05ae015c1fa889b01b20e84044817312d6007c0d1900f011203c20b9c19503261f42078c05700aa0fd400f83131e11022604580bf00ae01541fa889b010202bc2f0808f05ae06440c98011000a02244b586cf1e12059c0d18dc90906055c4b6802d01e225cc13e88551aad022600880d90742022c05f808f032a064c0368029004e074c02f8ff7058a1064255808900de222446d408980aa02041f3808f05ae015c1fa8989131e0224396872f1d52120c23f8f5881b3015402b83f51d9d02fe02b808100aa007c045808f05ae26344b383f5032a063c0c381910326063436a87610e5a02fc4b8803b03b601b403381d30052009c4e789a31f7a3aa40cf820b09a6122c17a827f01b2036c10f884d0fde05d40b984550ea9076e02b8055003e115a05fc08f00ae01541fa889b13b616a404080af0bc20d5c86640af80aa16142bf8416811f01542c2857f082e023c02a80bf015e015c1fa83e900ae007c02a81e10b0606542c28193034a00a41e88067006a26541ae81a2811f015c04080bf003e1784057834d069e0bec04781db03fd0bee17d80bf00ae01541fa8195032601b41f4c9791136023c50d42fb8b06161404783d083b7020402a805703c204442bc8195031e161403d8faf042e0c4412582d31dee113489241a5805238d205fc081015e02fc06bc5970bc20d5c72a40bf80ae007c04085e100aa015c1fa818d0ec23a1c77e80570d9e1c7402a83f50322064c75a8f09090602fc515848707fe26c205fc08100aa015c0f0808b08fe13c41f483e71b6a266c25088e4815f015c02a83f50b0a15fc4ea8417011e007c3ab89da811f020402a85e106ae169c86640899f3e267202bc4d100ad020647a805480af01542c2857f0826020420c805709e2371a040c57f0b0a0154209805709e2063c0c8818d0eda02040478a0b0f66022c044899305ae18cc50340898112274a047c0810afe161402a8413017e274c04789930113068c0ab8088811f15fc2c280550826015c27882d7140e3c0c74840818afe161402a8413031a1db402b84f10116023c04082d7140e3a4431984ab0902282a047c05709e2063c0c887b28103264c4f386cf1b9200046bf808b13a6068c0b38157013e26a404080bb12ee009c77981a080af134402b8a0b011e281c2bf858500aa104c03d808b017e274c16b899302ce105c2f083f50312068c6cf815710aa26a4755816112ed023e2f98057141615fc2c28055082602fc20b85e10a2a409c05e84ab05a6111403a8ea307e5015e02a85790b0a15fc2368413082e0d5c2f080570c2a023c03a82d7140e035c26882fb015e0fca06bc0d70022006c0d289a881af15fc2c280550826023c16b8a0705f6136a047c08f00aa15fc2c2841300f61462047c0550afe1614209808f00ae105c30a835708da15e4057cf110a41023e26880bd05a601542bf8585082601ec0ed844480af15fc2c28055082611b4045849d00ae01e403a83e913a6264c0b381a501ad015e24e857f0b0a0154209808b08da04442c18579032a063c0c9808f05ae281c26784af0962146c4bb82fb015e02cc01f8233031a06244fa876d1a921ccc1c581c300ae428217dc2fb0115146e045857f0b0a015420982d7140e12bc7518db4896315fc2c2805508260b5c2c181950326007400989e712ee00d471a84b0811f13444c9849d08da14644e981a302ae023a28cc57f0b0a015420981db07ce15fc2c280550826136e28d90d2893b15fc2c280550826063c0c88005093a43540a6449d800a00442bf858500aa104c20b85e1093a1114250c2d3043112760018005002215fc2c280550826022c0ca818f05ae02bc50382fb88323a520d2c46d1d6d035e0c8818f1132064c43385830afe26a425080d7124d023e75b89a88113376c4d4405580aa06940448053132502160ca81910326023c42880850fdd02260458055057a274c0b38089043a)) (q (ReplayFast.packedGroup 6 0x5ca176c5550a6e12441768173031e3baa08ac01b02ae0cb2057c10f022a13a405743e9976a131c07d814909010f9e2ac855f09010cae2b2832b07a317b42f486be8767048c087439588b20f0c1bd43858ab60dec22c834e870711f4303848086fb0d646f44375868a0b1c076436f86de11f21b9cda5037d01360268de486df01344ae436d809a231a1aec04d0cc90d460268934869f01344ad434d809a126a1a4c04d1c3d0d0e026852e866701342b84313809a13da144c04d05110c46026896085f701343ef42ed809a110216bc04d09f505de0268176816b013405a422f809a08ba15ec04d06650a66026909684ff01348754271809a1142116c04d2031087e02684248423013480b420b809a41aa103c04d1ce10786026842283b7013483441a3809a0eca0cdc04d1e6d06560268efe8327013473f4191809a39ca0c7c04d1bfd061e0268e2082eb01343b84173809a161a0a1c04d06a104fe12b80191db104de026852c826701342c4839f0aaa442c23e85bb09dd04462018111000a0fba088c3b508060fbc1bd80091e39041e02684090b3a39141bb800500060ee41db83b50762152c10185870a7618643108269209503fe00f8e3a81f70abc13d40f980ea0a62078c0311bea166c141860f1db50366116826d1be902fe03a83b0817b033473e8df0815f0b0c09940ad8ebe0e12026c2bd009902ae2d08fd0811f16747cb408789e20b4c0a1405f8b3a1024417800506f5015e0158e8480ab10741f040538b523b82026c055069a0d2402b80531f520134261848100be0a5434a827880bf01541a985b30b4237aa026c0570bda015c1ca805700aa014c7d486b706a60d341a4804d0b2a168408d8f6c809b015402690db0b060d343438673010d013602b8053011e01547d4834d069212ac23c80ab052a394473683a107ea13c4026818d0efa217c02f40ab8a4e015a047c5790b0a14542f5902708fe1adc261808f07d63fa4226408f80aa0dc433884f480a7015c35b8057011e02ac02980550bd60d4c84085a10e6a046c7d740538bd60d3c1a1805305ce01ec72040ab872a015a04cc00900cd023e02b85790afe147c1ca408b80561c02042c41b1d35015e02b805506a615e41a18dd10d7d02062d68df680ff10242f0861880af0154045834d032a0d240c9858b0b4216640408009000642d4042873501563ea404c829509e209e413b853505a60a5c10b823300fe1f4c02b803506d20db481f847d083212ac0478e89132a1c6c4ea408f811627446d0899080ff01542d0834d06920a542ce834f0686023c03f89d113fe27945018ddf04420a1443a8718815701542d080850e6a020400180090b32162c0888579069a06441a4857f032614841038dc706d20dc410b805701de02ac14a8277055a0ff402440858af215fc2918085013301542d08599010242d4001859d069a0d247d4847f09020a541b8836d098609dc29a912b00ae0a5c047880b00fe20d2042c5790afe148c05e80550b42166404090b5000600242c1834d0d0e16742c48353022206540c78349069e0d0c042831100821c0430586790d7e0a5c09b827104a2128c82e821d01320d242bf86b5009a0d340c8834f0686064c056892513fe280c502887b1bbd02b60c88193146e25fc4d886f70c1902162bc857f0a4602f416980550b3a01340c6877d015a275c4f189d9225213f41f14081810201542ce85a106a606540c98085005e3ea47fe800f126e0db40398067015e26344e7912913ba1f6c4b840af817a0b4c056c04d0b61021602a8599069a16841a78349052a09dc15681ff052e0d0c04581950322064c04287d3011e01fc4f28a031bbe25d480882850232214a03fc34900aa16841a6834f068601fc04cc9f30caa27c2047c0550b320d342d0834f03fe0d242bf859d0d6a064451b8a331472276c4bf89b10d361bdc0ab88aa80ff01542d0834d06920a542ce804d0116064c49281d7044201fc4d98a3b02320a14434408580aa16842ce8349069e08c42cc834d052a09dc15681ff052e02042c590c70fc6021402a808f040e0dcc49b408f8afe01542c184a30b320d342d0834f03fe431c2ce83490462162c026858506fa1054002880b042e20d4044c2331d31021605e805506a604442c2847f09020dc41ba84ab05e6003c10780731ec2153c04c408180aa16642d0858b011615e41a683490afe148c29087351f520a5413b8535052e24dc03d821700560dcc1ba836f101608cc1f7847d08320ff425588351d12393c4bc89ab0232021203fc221130101f6780838880bf0f8c50b4051883e0f82026c04d0022015404581110b0615e40ca818f0322064c02f801b003a004c4d289731f521f4c10889ed1f0e133c004803500a212bc2b4898f00fe059c03e8ffb139d017e02f8ddb00363eb202fc055032a064c1e581f900d901360088055011606540c98081009a006c0098ddb12da1f4c80589ab134e0224255805f136a02b44c4808f01f2062a044c01b002625b4805819300aa06543e98011011601fc04480fb00be023c056c19300aa06543e98035015a431a047c9b5135615e40ca818f0b0a0d3c1a181931312094c22684210f3e1fe2044c01b002625b480589a7032601540ca87d313563d4c01a805f1312062c4da407d832a0644465807d107501fe0458195031e06440c980ff0335) (ReplayFast.packedGroup 6 0x15e2425c4e5026d1cd629c8e750a45030629b90890181128639a827883eb00b42cd828f1e8607d413b84a1036d06660cc8ef09093077400b819e906b20d413b480b8bd2202a2dec0190b7915a600f85688ce3004c3384601844e1802347c41f0d1d211e0208e52908b177450e449d893a3b32273c43509cd0c061dd8300905300ac41440c1808e0302420c01f20b520fe14d8e4c90630b1c4184127806e049a303c02b0c0d16162cf8584857b0af449b43958b320e521d9c0370765041e2f0810680ff167403f40d980620362040c357010120ee2d78f149073169448a48378052377240cc2db22051b0e01c86c289430b0425048078886201a24dc4e509350c0e29d830283df16ac0f7473b8b662062310c01b0e75176e2ae8678893b02ac01885a11c8a0a0c84385db0c42177424e4835806e00f423e8183169920ce1a98ebc8ff700ec01489368cdb00c43fd8282878316a41e0464f8cb22c0a14ccc050caa300a137c2211d8509ae1fd866c819b09bc32740cb80ce05cc27180cd019609ac14c431b832a12020cdc31b033520c61328e008a6309a4328448f8a62123a415c5b309860e5a414c3c91ca213a40334827823603ea412c535055a16d423c44f58df60a261448526843301dc1728ebb09ea08622b0c04506aa03ec2d985610b2920861d3838a8a3f147c23e481f874e20760c6885f0ec2152a40dc5eb0a2a0faa40bc4090b3a3e74272837e902b1674204882f07622052273c5b300f617bc26190270fc210cc28288c2886710cc213817309ce054a40ace431f4e116c1a6481180da0b261648dae901f0e9c20d8f54835f07c40d7480d85ca0a9a405c25100e6085c24580b0900f010479a48038ec21c943ad8d49100307043ffcf9b12911fee2f18139093a41e2078c1f9079603c23fcc01512c50f061dc83c08fef048c04c415586b2196a048c6eb0eb202441b2815521e51fd601c81d08133001404c47f38cb2315a191c32302851fc661c8c41074a30ea3f7c04305561eba3f1c5770b02133a3efc40302e51f6e1d285c88eaf1d5c7a147d783ae15e23e8c27b0cf216b408d47b3800600142aa8559016d1ebe23c82768f3f0d0c1f947958a1a15dc2b984fb090217842ad892c8223109c08847858cf20c7c46f47718b320fca146c28d05bd1dae03a82d68ed312f43afc49502e51d7601785a10eaf0a3c39ac60b04ed1c6e1568e268e3300c46f9470f89fe1f1a295c3a50a9614aa25bc42b07dd0f062cc839d07360e542cc83c082071c2c0814127896e049c08946db89be11f221fc6db0cf1104e21f8412860300ec7c483010735136e20c84da8def0e9455246f394f6195453c454d85761532265c2bd0272132c00746d9851e14d2364ca5b0caa2962354c65514b5190e00f801b0026294a121c2ad04850ca61948ceb0cb2336a194c6550cae337218bcccd0caa332a121c29b224e0c5c12182fd04ed0c5e2da86a906520a6c1c886bf11be15d41568643062e1a1a35ac65718051aa6194829b0412066c156827485370a6c7354693850e066a347ce8b204119de3b5877b0daa0044705467181761c3c0c4466580ea3f5a31ac5b309861204319c47d0c330e7c88585550a6e42240b945618b660e7c2b0831f0c6a1a4a30ac4c30acd123e3548785091d183e2f18fde8c03088c30081428783156c1a742d58b3200ac1e08eed1cc20b5426e853f0ab60e540b9460d877216a42cc84c3073a0e5c0018df305da1202305c319036e06d416082108c0f168446445fd8756253a2f9c3f910c1173e73384e90ad638722e5c3a51bc1172601190148abf0b9c153c279054e09ea1b3c0310b4239740d9827d03a603844a784830f5d0c062ad836682a711fc23e8505096a05ca0a6c5170806101c03c8499092205cc0a6855f21d905360a9814d0602151a2d8c41f07f20f82153c2bf05423ebc836819a84e70a9c17082728b0f00b414981b5036e09940a144cb8b261634265458580ee178c11481390997086410b81b720a6097c17e4367805e0dec7028459069909c67fb82c508b209c2062c36702461f4c6ec8465019a0d34265803d005e048c1d9806702fa03141a645838b060e94792458394c2302a2bfc0371dbd15e6717819e8ae301ec16b43338b163c1c1994569880208842e5431d829a0c740a84565a1fe17022a7c4f11ac5152e2558f3f06c503ae23e84f101d514be20082211c610d861c4894d06c114b65bd8d891541146e697871119f10d0e28b83430901057e262851a826704cc24040ef82be03ba28fc5fd01dd0d0e2c5851700f20d0a28dc481008a04ca28cc555000638341bc845b088e11f4282819089f712041a1c34308fd13de1f48183176913d613c90e9033513be03b8e270512136226dc03b1cc20eec78e444b8aaa112a269c49508fd13461f583ed0b1600141bf44b18632050a250c3190421127613685cf20950c7618e8184893714fc230817289171194067447983a2392470a827b05fb0bf418d814288ab0fe433b4451803a08841fd836d8c7e17220e6c031008e16dc0e68fb91a2237d4190836c888b20bc2ce8203031e3e72220c49102e50e4e1c9845b07b110b61a3833d0432084c2f48252884b16942cb88ee8847116c0b94413885a05ca1ffc1d5002e1cca1fec0251aa10fce017849906dd0cb62aa8e5e818316dc060910b0aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x438c00f85e707d616bc00484570735126e03d84350bce0fbc29c849b0d6e155c40685208dc72a8c32a8aa08da71f6475c865c8cd715d42a983db072d102e2868858880b102c2028172897312e424dc4350bce126c1f7800909860c5224dc4350b5e130c18a839700121184871850d0936054a25cc4351b8e12e421a85af0bce14e436985130cd6078608881e08cd71adc3358cdc8daf118c20b46d3897214e435b85570a4112e621a903e83c3078425c81728d4f00740098a6e8cbb07642df41c78b2e0d5c0e341e586420c641a0833d147a084a0f1c1e303ca050a316c0750812205c101837f1c1e128a308c009109d17067028e8306f502d6160909104be0c840ff825300e602d22ddc13b01f60a1c227c2e10285096e03a81cb01f210f429c844f04b605f4290458d9122157c290454187ce1ef219dc063067514ae16d8305042906be0148223035d149601a856283f737f40fd41758b160b6c0ba423d847a11be16d81428183011c060443f83ae1ffc7c643df8a1a1414220847c84370abc10d43878076040a1b1c84906c33afc76a433380722092184c65d0b810bee0b7811a85bf0b6c03982c78c1e050a162c07b09f50aee21e8100849712ac21f419d852e0672124c1670e19086e75782bb1141076e0eb8025037b200440180a58eda14aa032c009000a01ac03280a504c239e20ddc58b0c5906ae33a827a8347150418482de82df0ab40b78dd1001618420b7c24b0b160ab4357861104ee09ec163800905c208b20b2c07905ad057e25584f10f6104ce6e58f90822f14546e24103898604ca080c58b0b1201cc12882170c1218ea04fc65500b9025e0c6877d07ca3c14748405d80ba1e0436b83f9012e040400487870dae009401d804711661e2c36a872d013d040602e87810dae0fe40808097812e1a9a080c6d700ba1e041fc87870dae01743c080250b123c5a04bc05d0f02025c43f87870dae009420e90991e120634050877d0e9211bc1ef40a1a1323d047844097812e09243c5409780ba1e043c386d7004a163404b88b307f21c04013818d1e121e0c3be8483090e1d240d5847e813f1e1c0ea86d7004a162c761819f043a09f410b823304ee0a5c36981bc812f1e1c36b809583aa0094046c001031235fc6a488b5033d0176448807b0f0e1b5c012858b0b121d2c02e808d0d4e11ac01d816110fe076c3c1841902ae00040c486eb1b3e149404a806f0f1a057c3a488950cb2165c2af8d3e811b1d2c02e807b11561d843b687870dae00942c5809710fe00d474280270f06055c36880010e3e1bac0468419071a12ac0518dad09e20fc424083f520061d22046c07b1b8e0fbc27883f5028202340b28e9c812f1d2c02e807b11561d843b687870dae00942c6858b01420d841d080970f0636243c6809f0832371c27887e701470b4c153409f804a00046bf809f0fd601ba04bc7870dae009445587610eda162c03d836107420174162800103121bac6cf8d49012e0e34255809f0f1a00dc0ab8525012a070c05182971b29027e0c48d9f0da21c2c0e9816700de027c0dd80b90202045c03640978dae1e1c01280010dd61b4438f807b0b1610646e383ef09e20fd40ab809681431d2c02e807b0f0e1b5c012858d0b161e2c0b787830da200040ab871f0dd6028420c8dc707de13c41fa80978282025c04640a18dae1e1c012805d00f616343c5816f0f0606246cf80010dd6055c2c58525012a01bc45340958466025441e821a80bb01ec3c386d7004a162c45988c30f16092443f86d10002062438f86e31b3e040c3a480a10d4e0e9c2de83f5207e106442f8e9509561e3402180bb110a01740b28117021d0286124887f00f6162c17d81a3083208cc05d80a08207092443f88ab0ec21db43c386d7004a0d8c3538047020616ec199878286c70e9c2de836307ea120c81f838708f9230e459878700f61b5c012858b117b00040c48d7f1a92255a44bc72d0e6e255a162c07b0f0e1b5c012858b000206246bf8d491aea067c10e8954820b13c46d64103808e22ac3b087870dae00940818749090e0d8c1d085d7112e0b1414b878d09560412081c34302be04cc3a5878d0956040a400cda70e4a200245acf9b038122ce5528597155122ae3c386d7004a0632453c78d114b010c44bc2ab0bad225669786d7112a0fe444b48998cb2350a44acd2f112a225e3c086590abe350a44ac7831a5e1e1c36b8025112222d43a548918b1601dc3018218911f0094445c6cf031a1ddc3b08f4c8baf16243d7425b807a02da0f6c58b0b1e096c0f686850cf2176c2eb84cf89be133a444c5dd0b2e3f82245c07b01f2072c21e82ef04a23fac82e848b016522161fa83f107de13c420c81410106027a0bac21502ea09e2440c2e101e6050a43ec43b02e507ee0fd8142876f0edc259839c90f7195c642410382ce04640818efa90f3195c5f948779a5e195469847dd876e1f7243acb190caa2c6a439c167165d21c600d86d081a7034c0a043d7883e3b441eb8e0690df0084451486d991e195c64947418cae1d02435cfcb1091219e6ac8f9e875b08841d648639df61c140704861a0e21afa2e9c5d71212174a42ec90b0ba5147e28f80f4866704cc25e858900f6076c199842710b314140b9485788023bf225cc4b9072d21562d98853808e214629a884f855a11e2426c01703aa) (q (ReplayFast.packedGroup 6 0x30546c280c3159503c60648c11182e0bb424086db1e8501ae0648c1102260bb423e84810a6e166c4a981f900d6173c078856f0ada12a427083cf1c2103c60fc8d53079603c473a844103eb1194036406b83f200a423e803700d6354c1e580f11cea3ca4220406b89020ecc035411398220bb423e8483090204346038a63079a135417d8b8f052e2fa40898c130c663ab45fc873709321b9c0308b368227304417683cd171e0324531847d09020d642cd85a703ea165459b81130ade09563488f62822703242cd8c1105da11f42418031094209f443140cd805a1d5a064cbd705da04346038c1108fa120424182fb17d2305c26a82970192304c0eb8f8d0e6235fc7cf8b37093209545fc40c998220bb426a829717ae305c1e6811308fa120417d8be901922fe424c84911aa60f2c59b85cf00420a142bc81d300da119416440c98b4e304417684d5052e2f5c60b83cd022611f424082fb17d214dc1ad802501922cdc2e7856f0ace15b41428f6309c20f3c2bc837d0d6e074c2ec80cd00d90b2618d86448193304417684d508fa305c2498113053e0aa41e6865518320c6c146814301920b2429344d5890211f413d855702361adc7b143cd890211f44138bb50d6e1ff2089cc1105da120417d8bd714c6044c1e68b8e85f70ab417d827a879b3044176847d090604346038be903aa305c1e68bf909322cdc14286ab01c10f360ea87d909aa1d6c13e8d491d61044e23e813b055e20d40894255804a09521d9c47d090214dc1e684e502e6159c2ac83b280d700dc1ac857f00d6386c2b347d9874e3aca089d11d02251cae29e85228db71a5432246d3897e12f2176c67505d9191632a8c1885db305c32a86fb1831095e03984f4825b0c7c1e8410d982219142d98c1104ae2fe408680310b42130c23e848105da0e5c1da86da821b1cac608825717f22fa42618f8917ae0804608825717f21cac2618c1718263e2453181d908fa120426284830932124430c8b8f166e04b40018119050a043443442579822095c322c7d90181095e3958c1117d21f642d982568c6724bc7564257982611f424084c50906186429b8b8f007601045318acb075e076432282570c662cdc3ad8239092635243c88c150bd2104c36947d989863042319c2571d3e1f62262c4c5008a18cc6a5484f8ade3d8a395cc110b52130c6e2847d0c32002460b865509ea3062086cb3703aa012c13e911d021a2e3c07087050e563e7c60b410d982e2cdc0ea8c1106b23e7c3938d49109e003c086807303050436793810c909f00f427b484b97c2195435b8be285770aec491483d89ae297240dc3a5102f007c42b40eb870e29745ed85990b2e2f4c5ee8019102e2f5c1fb80ea902f1e4c2619027100719545f143c587920f12285c50b09791f3e348859489af1f3c26b8bd107221ce65f1865517c1135e26b8bd50756076440184ab0e720a5c5f086550df62f8a401c4d717aa2f8432a8be3204e2f5c35b8bdf083611e411c84f500e62b1226bc5b30986371423e861900122f8432a84f517c509560e083a509ad019e12a8066823f047c4018d17083a33fa401c421083e33ba3ffcda5038111e61d58d9b0fb1010e15685b5008611e473247fd87ce3d8a3f5c22909391d2e70486928db7212c24044c18e963c32213c5e111c104461da84270222130436d461d94fe2a740eb8a7282a7054c286847e88bb0c7c35f405f88ba119c02f4191805e1ff424c819106f10c362ce85e100fe080c186861c8fbf167432646db8b160dea22dc305052a0d2c118418788b6061a326c5e1130910ae215887c861b0c3409045299df214a44a744c1800600141f7858f073505f687e805f0c9902be260803d02fa02ba272c4e50db5128e2b9857509451ef628284d2831f40fc0c782f28f1b125420581730ab612023c5c5e707de0fc4214840a8f0f00f405744418a7e11022c2c0310b0913860b984e11c951e0e05880b3007a1e067018180873301041cc476980760e623afc49108151a6e5b58b6f0d362db207ac02f01e910ce2d984330fc11d2e0018ee28e93000c1a744d184422dca25ec4dd0ebd12ce11682171eea0d0411843eb896612f4203874907d6162c26847498966109c3b4840b08fd134625e84b3080e0fac2c784d1076a1d2477844d1897a12cc2038769081613421f5c11108160faa108c2a71bfa0b6c1708211043d1d26001837a8e1715f42c084a30e15192e0a183510c9618ea385c3b51c0a0ddc00184591de10f161e281728847101c24a881b08460dea2b5c44d1035101e20387de871f15ac70e812e86231784083840902220c4410183eb000a0e3c7ce455b8aa6156c1f544b780ea12da206c40d078a00ac73b454fa10a14e4332451384523b32069c16701a64422285c3c506f5115e7b584c70906153c24044358efa1d841f184731aa10c567a88d651a8d03ae26180eb1b8903062db847d01821202189c0790a2e0c4a0e3c31508ae11b435b84350bce01ec6e385ff038d0c5622b84350b5e179c03c90e30a26142c23683570b1a16520f0c6591809071e21a85e7062a071c00483ef0aae101c0f046eb803600740098a4e83c310d42d785e703c119ae32b83268973195c61b449b8cae2cb20e3c45708da1adc21a85af0bce0c541cb80090076236487183ef0a72148420b81c70cd5115e25c84350936) (ReplayFast.packedGroup 6 0x5bc13b827b213e00e42bf827d05c219ec165823d02861abc0e981eb1292160c2b281948a0f13f46db443587ee10d2269c45105122352005c851001642020dec0c308a20a2442981bc899b214c0614455844238ca228c43101860e44141443185120f9406182ad0a6a13540b78e3d0afd0f96144839f01850ede8178d6100a90e7e1568e6302de09ec2bf82e10d0a0e760a1823d070f07ac357437d8836025a184cf051b6d0a261c880c284e73c141f241dd89563b5209fc1dd0e5a1e841848848826f107434c40c9802e297a061c0c30192040e5fa865517e5032606480c310f103260618bd117d603242548bef17e604dc5f38221020504de2b78136820701ac17183cd0d8e2ccc24c8dbb01e60a3423e84f10a1e141c0a184ab096a1ec40c081731ad62b1c0638bf1048a10c405940c981862f44064806b17ca252c27a800900e6040c5638be7083a1152075c3a5071238e43b384830eee3b9423f40c981862fb4064887917d50326061806b17a20d64064856117c903261be888f17dd030e06180c901d612e41ad813f0f7e0e1c3a041bd8cb2303a0cac6591855061e01784991b763dac23e851f097e1caa0b4c4c31b8a11f42ab8f62826f130c1db839d22160e7c0ca84d3030d030e06480eb00d6030c09b816918120a241414169819203ac1a9806b02d209cc015825503ae114438081bd0592154432a84cd15a915460358ad3099b10744568fc10f911146015859d081a0dbc24a849102e60f6e2ab896884e703ac0b484bb037a0f6c1108fcc84ab30ac32a8c2882d30324075825508a200ac254835300d61334139806b1816106c37d8701052e05a456744cd8bda161a12ac0eb0952032412a8451870e1adc613425580d611441398a650df6149c14b825488a30e1c612437388361ab209bc0eb0192030c035813705060dcc35b8c1e86e712a460e8c1b04e7075c228413780d6130c6e28f8909aa11f427882970922155c09b8f63076a1a544158279083209f41f2884d0eea35241b940c397b2030c5ea8be1100601ac425855117bd030e5ed8353098609cc6e2847d01861652064c0c901d6133425c457980820f022b0c5991bd515260398d5c819303ac2a484cd0ac20a0c1a9859907e60f340648297053e399c25d8f470bbe008416486330c8a19541428a6b0af200ac1e581d30e0201b481285d48c8b01ac6198a691aa60fd42ed463383aa21340e082850e6230bc6bf88ac8c5319546184619972619545c845df9676195459c457f8f0a09ea2b0c60d0505152639c84cd8b3204fe1a98dea819316641f9827704f6427c06440eb827e03ac25cc659097104fe09f80eb053104fe075813f0505129e15784cd094e15242b0413f827e03ac2bf87388bb706343b7457f804a01ac44581bc887f1c0456943db94d6195453441bd98621954617413f81d60f6c14180eb06b23e5409f8739004a17c40de43db879e0a0a0dec2c907b6075c0de43db813e30aa09fc4c3027d0b7e61a865518650b26607865518190a0e6118655184104fe240847d07063d8c30c882b1eb615dc01d83da81d703ac35a813f01d61a8432b8025185206240008d491afe10fa09fc0eb0d4201ac2bf82830fd903ae075813f17f62f6401282df183504fe075806b027e0b245fe8387803a0b7a164c06b01d604fc1c386b7004a01ac16482df85be1bea164cc27181613d437d8073052e0b245678f4103150f3626383cc8bb3106c6df438780d603ac09f84c312960e1c6e285db14be005c2ec45db804a130c6e283870bb3135414b869504f209f442687d714c904fe5e98bdb0bb22f741fb813f17aa0e942d183591b821b345ef413f898611f424084830c3200ec09f8a5c8bb30d642ef859504e62f5427a8073158a10741fc8f7284e70e1c41e40eb80d603ac5fd8bd904e63024144c6fb052e0a240398acd0d6e10740b48c1e8aff165c274427386aa37a460e806b0df60a5c144827300e61adc39b8acd1b0e307a075c06b06fa03ac4a5858b0bb2176c0d184f505ce01cc34b86b7159213c42bf8c008bb7223c03545d98b1601ac2c3c1a309ea0b9c03986970d6e2b442788c2d0aff08e4347456f801213d2075c5b9129603ac2b786b717bd15be5ea8551883613d437d8073052e05a456244e984e21bea270c7ad0c51133e1fa8d5289770d4c2ce8f94811f0d4c0474385805600ec7c483bb070a0e6a254c3530b3a378a091cd8902463d9c3fb43cf86b20cda1d9c21d084a216c44443739f1a29921a7c21d04290bb6812806c85bf0a5c173827904fa1f5a164c5ed052e0b9c13c827d07f23aa4719875b043a3524787821485070fdc012818d086909ce004880884e324c4144425584fa2132035c7c300d508ee1388282827b16d433c85db0aa204f40e887e3099e1d2210dc75d1e85066601585b3077600ec1ce819909920d3a096c3b9094d032686d85a70192176c096410f899a086c2b040c58b4239840628ef4815300dc2d0802b07763bd42e084bb105213a43b48dd9021e02a411d4113851e09cc2c3410d82ee0b8416f40f1884208e41b940c98d0a0a52061c55704a901ae06482ed1822044c0148bcd09aa0aa403585a109420a2c41b814280d703c459b8c1105da135415480c9179a01ac6098113182e11f42408537021a301c5fc856f09521f6c7b184e50eb63cbc35b8d4d0286))) (q (q (ReplayFast.packedGroup 6 0x29c400c88e8818316dc40480c089cf1e3442a84e70dea2c4c32a8b1089cf139c2d98025031a1d843f184c30f5d139e6698c8d0c6a10fc01d8a8686270d0c1898e5a877b0ef420543978b66130c6e284e708fa143481f83971eb6064a404c01f003a312a3f0cb9b069e2e9a37acaed069e2b72306cb3100422e92284c1670a061bd2262c481109e11f2209cc53003229da1dac01314a10c760b485b30986183426286351b8a11f400485090a22124418e83b51056104c35f87e1067e1a1a401cc57002e2a2a3fec01f00362ad2347c01d0d1d1fde3fb8a41004228fa3fbc017002a2ac23e7c0131509159e2d083f28377130c2d98355090206ec2d087ce837716cc1aa8ee70376159a29bc1b51d1a06da1dfc3bf0a6d09b601885e3045219b409c861b04da3fd23e9c35500760eec73087d3001e11947b347ef8bc608a467181388fdb37546c3478d8f1a1f8e2b786348fbf107c44f47dd8caa2c0a3edc65515c91f665818655160114de2618dc50b6605a4288853308fa112c29b84910fc21a1c19f90348f1b0f740b48dc50a221e323ebcc550caa315a3dacae50caa2b9a3d7c3830f5d1a465d18655174918ae20f87b50c55069e0d3881902850c3e172807721ea0c3c40c90a68acf1adc6e285b306aa112c348811b0b2a3d0c2d1453388fa03cc24986870a6514de240847d072e14dc2888f5b0ace05ca3e8c5e904311ebe23e888d072d159e1da85668f1b086471582a907a11d2e66186b5197d0efe30681bb86aa395c2cd85a9019a18542258683077e06ea3a3c3f91199030602380c10f5e12ac47f450b8056142a325c5e90c95108e24884228c3b12443c64433838e10ca2d5c01f0e8d15460cb861c873f16ac1cf418f831e0dea1bac4090fbd0c36204830c85470b6c44041ed854607b2166c2cd06e912e600f892a869315cc1a444698b3a1542230c59d08c1091e25c8282801716d400541c58e9609e20bac33d02e902d60e280b4847b091c11e433b88d20cea0bed04b02f906ee2d281ba8f871f44240432d8aa60cb21e7c5a7079d0f361f483cc884f102421346118b6a18423dfc359001d1a9e00f86a6858b17bc16246f98b661f72370c019209d044620181108a87006440740638bd2018a216c5031b6d0c8624680e2860b0a54182842c843338ac10c83211d7514ee28190f888f73a6c466841907ea1be2233c18d0efa0fec46640e98a220b9426c8e2b01d23b2c0a54443852e38aa1a4c53b069211fa18ec1730a1211ec2a1831c842f0d3c35b8c7304ae2b7c20f86e0819f004c53940638b5e0d544238443100e01cc1288041222e02c410b846700c6033a370c34f0abe095c37d84ef15be0a5c157828904721b846e6442f885e3bc202dc11900b51eb61fc8f168f430d546b6445588021152048c02701211e161d686630e5119263248230876706343b08d570766356a3b7c07311791da60c6877d07f2257c7a58f088ebb0d4c6cb42eb8442100404842b380ee058212ec07705d63e1412e82b285d30d4c74741ab9e760ba40d544a78b52129a33bc6770e6d04ce20f823902663e2a3adc41b11e11d5e1d38017031a217c3b084ab1e7e1f623a4c02109d51d062ce83f28e7312ac6b3472b9f1603c439b84ab0ef6353c24046f99e1a000c777444b8986371430a847d0b02112c7ad46db83aa3e7a0afc4991b76057c23e43d385a60f4a1a7c01d069d051e1a980fb028e3a3a1d9c1d307650dde2ce8376869f1b5439b85ed05ce1bec13c829704fa070c119834e89c3108411c84e08d6b16bc047461d8372075430e43018b6612a20ccc1990b660c02356c351042902460488000869f0d3c6ab46ab806a122a056c221015a09ba34bc4c70901122601284888917122c01e869688e311c474846a1a0761d8a34bc43d1016072a347c01f15b119ee00d8b468cf3108437c464580362d02244c48908320fbc320c3f50b7914b62968bc68c670e8476e462d846602c22ecc5151b75175e0eb88ac8b231fdc6c44587890618822b5c27d1b65051e15781468acb005c2b0c1d50daa1cdc0e0829704ee09f47bd40918122355a2adc2211a5d155e2438728812309f4048436d83ae0db2235c5b308d5154603a88150c59143e015844489a7094c19e833f09a513ae0eb808c89a741b4890436d803a08841b644cd806a39a223acfe30ad5118628a848108fe13742f584fb000a10242ad842288a31234310443f802e0754411443180e6094482e43e587ca0a2425c43e58512040c14143d988360d8674884751b6d095600e8db682070a2406185b502060b3c1e680c30b5a16cc12a82890b22162403581d705920d841f982df0c32106c2ef864107b21954534886f005610fa1ecc02110ce30da1b0c2890532095416780c30b5a0a2403583610bb20b7a1b0c5b305910b3e144873884ab06f412a82898186074633986fa839f106c4208483019106f62d380c2819311f40de847e8187030c0b780c301920f942668431051204f615681eb0072175c0e881cf027a091c16785750d7d07ae156885104ee09ec2bf800900060b2c17882e1047a1abc116858b1c0a0dfc23084eb07b1078624c847d1b7606f625584f11ad5065625583611d890326035819508a2030c2668bf717a607843f786b7171a3004257841b10a23a4401c80c8832b114406181bd0702134c14482ad10a2) (ReplayFast.packedGroup 6 0xc1603b82e509b243a418244e18f8e1384184824889c30e040f580370b321f1c2d388f9187a138456e41eb87020e7c19981ea8fe31854124417f914a0fcc73282ab04f638ac84f817f10151f1e3e387ed86fa09223e3c653070200dc37a87b98b3223e228cc0730f710be600885ef00f60d646cc88eb05f214621afc2390fe20d7c7c8475b8a061f1a36ec3f90d9918d603d82e90a331134375430988360f7418486dc889b01ec017849910661ef46dd85190a1a18d217cc51705f2441c814844c8ce30bcc6e3910720e61132124c67118e61d6c63587ed174212bc4148ae3083a196464386fb09de0a5c1248bde8fdb0abc3f6482984ae233a3f6c6fb119d1d6e3388c730abe233a338c4c30eb6095c37d84ef0abe203c56f83e518ce1fb45ce81670ce229cc19988288fdb0aac414475b8986095c37d84ef0abe203c14b83e50eb612bc3d9870d02ce2b723adc55f09de0f9437d829704ae0e441578b9b157a2e543f6875a8cef224471582970cee361a417cc6f0f92320a415cebb224643c2414c217187d209e00d8b4a89c313840c443b1905e0ec4186805f089917362f7807b067a0d1c1298f748aab15542e68520901f106c2108adc8dbb1b74748841b15b91ece27f8d6a8f0335e42d8435f9b3e0d7c3ba8f50816f001400187b30f0202da405cb0f05291f8e00d837c8f7f37246cf87670eea382a0b5c16b1bce3d523a1c0130e291bfe2108e948b1f126472344c387da02e2225cb4b1b5a2f8a0f5c5b503d504860be8269068e0484213431b89220c6a1c9c39306f10b1e1a882c6880b10143c5408788121674015840d0c3a0dfa01bc0370b1e316201ec35709ee3dac09d8075007a362a01bc037010e112c35b8c6e810f130c0434635a07e03bc71f8406810f021c31a4105854e0b14169810489bb007c61c449389f6102c1dfc49302a5021e04383bf0abe1f5c1d286ff0fad135e20c8f54810f13742af80b900f60b1404384f10056015c17487bf0e8619545f18ae7174a135c08a8b4a8e870b142788be115ca2e8c26b81151691135e2d682a705c20b6c162849901e6054c28c864a810f122c03d855f054e0b4c0438c7717c62b9c16284f109ee1f8c5d24087854e0b4c245807b06b6021c32a82c509e229e426b8ae509ee02043a187e380921f9c00887be89bb157c2f38397017100de01b84dd0d391e562108f5489bb00dc261c55f07db195c32c8c88829b19646324037806e130c0a681ab0de9053601b8313098501e628b847f0902137403c8495029a0fb2261c80d18cd00de261803718b231ac633806b0cf22b74636862d09ee2e6a316c2390842059c6e682970df618b233ccc6d04ae18b632a8c6e806f00dc2c7c55f088b3194209c65518c500de01b83bf8abe02e663b80878caa31d201bc4c30abe208c043858f006e0efc271803700f60d5c2224087877e00dc1ab807500ae003c008808718f229dc1d581d91eaa3efc3998419017218b2043c357006e01d40078011077e20cc2098bdb168a055c367871d054e021c162441386ae00dc03a800f077e015c20943bf806e19e41df8c5318f21dae1d286ff803e20721dfc3bf0b1f2f6c570880b09ee2e7a1dfc07b0dfe0d5c1df84f70b1d1bfe1ab80f7101e01ec1d286fe8c6b157c31a46ff801e004440e467980ea157c32ec79510c1163e3d78b96888b003c209c0110b1e197201bc55f0012000c2098827088a208c2af86350abe1dac01b86ff15ce2f8c5d28c8302ce19e237fc6ff0fb6108411c86550fc62f82413c55f1046157c31a80350abe1bcc3ccc0130b1d1bfe32a8ba28827104c3cc86ff14ea2f6c63c8ae1006e108411c87e3173d1bfe37f855f1047321c32a8c848dff1dac01b86ff101f2f4c5cb8ad91017108411c87e28dff0e942af876b006e1bfc5738be30fe22e9237fc0370fb60e9421082390dfe195459f47f18842243a3f1c2a7058a0b4c2788da08f5f0e9440e479980961dae27b804888f3108411c84788827157c209863598fa195463d4413806a18d453b8c5308260eac40e4635806a18d432ec55f0de518d601a855f0b1e006440186278caa31522c7c1d9075606347aa87330f46189c32e44c3898630f21f6c42b07d9130e261858f0c691c561d5885e8b1f1dac2c74615898e209c24044c38986185431ac6b3187d185600482d70b1f311c299c6551889130e61d8c4315ae108462084c30a66004c4b1453394da138e0158936898730ec3f88c39003e3d521e0c00500120f02219c41f1d3507fe0ff8798819731142cf8cbe818b138c2bd80ca81530314054432182ae0c82217c01f20c50fae166871481830304020863484ab140c12a43df8b1e0862088c01f02210efe008800e877b007c3b441bb83e2367208bc041085d04461fc8d708183045c0608111038e16cc26183bd1b8a11f4282850d086614cc7ad861482d336b455d4117822e03060dd816901810c7666b865519a903060dd83bf018106ee0dd80c1818204443f1831c822304441f583df09011e3600f8c56877b045c2d484c31b8a11f4282843310563d6c1de43978a2e01e427d40c1872e030435b81698fa205a2060c4f701811bd6637844b8caa31b2060c0c10b66130c31a8dc508fa0024074844a8b6f195454c44e784fa1362060c78d0206139c6358add1736312c0608c3d098618d426a803b052e)) (q (ReplayFast.packedGroup 6 0x5bc58b410b80de002c09e81eb161a042c1998543148d042e037800b10aa2c12037c00b00de0e4417d406f82de07ac005813d06b6009408f839100de042c41983e4821710740c6879d0b6a0ab46db876d0466140c3fa810a80df344c68782ad084238ac1f2818d00de17147aa877d046634341d381ef02cd047e00581eb027a009408f885502de33b467d82ad19ee14ec7158c08823f002c0f5813d004a215467686b710aa1e0467b400b837a002c1c8865903d9002e11e811f037a04f401283910cae06341ec876d086a1e2432c8b2700ba2cac2ee800a847b06f40f583910cb22c4a08fc1bd027a07ac012839d0b6a0ab4199882504ee09ec84f804704fa291437d816f1c560b842bf83e505961a3411e814310d60e1c08f41bd827a00940de8361027a00940f581bd07220ccc1ad816f0cb2348c28b8794837b05bc0de439d83d6195c42a8cf2837b0ccc0f5813d004a06f442a839d00860ab4213860c873b010c5db41bd827a07ac0128855073a0e44156827b1c560b4c0de88f70fcd0e7642a83910b8e196415682771a0609f443542fb808622ea0f6c043158507ae0b782ad0b6a0e440f6413d82de04f40f58afd073a333c66c82ad05f638ac5fd90f90df6140217dc33305f507ae1ce813d03d6189c57d862d08962bfa316c043157e12bc32c87b316061c6c564462782de0e7409e81eb0c4e0e4432c83331005189e15680431c560f943878cd30dfe2eca1cec13d0abe0ca2116c2ad0b6a07b603d8d690bde15fc13b827b059608f411686ae82bb19640ae413d83d60e04156813d21b607b413d909f05c20e72306ce2b07c907ae0f58855002e18341998a8e8c1b005c19986a48b8f1964549413d855a16d40b786fb027907ae0f58855160a0e4432c8b0a88971adc32742d18ab206120f5c16f10aa171c22481eb07221834676844b00860ab45dc82d11c5606f40b888f71d8118362e381eb10aa0e441568e2b037a196468488f319e9171e0f588550722010c2f7880d1f1e2fdc6668cc91762028c4ac41eb90aa0e442da813d199a1964664407f80fe017c0f54361883a0d82052c7610149163e01382ea8a9706343b0805d074a152c42f455d883a1f22211d0270aba108a2c5c3ab19a115c659182b7164d14ce20e85068a6310242c7452b895e1c5228cc58b07e5145e54d83a719ad143e20e8e9a89c3140c6c644dd86fa2ca225cc07b0a1d0e7e00e839e894f00445a3444b90262c12213c8f317790e7e85484b886d706ac2b8828886bf00841be42eb803a0baa196c01118c10c260088c6a85f7009417d413f9dd20eac09f416b883605aa17dc01715110be683287a51ea10aa620d87c883d7109c298807e831f004463941838022321a0bfc6571a15059e54a8085153d057632b8aae829f10042de410f881e0dda085cd3519ba2a8c20d869881a7160434183c710b902e61d283a7152d00463128011017203045a0810b03562f5437d85710a4e095c14b8c5901a62b6c0c1844902ba191420f815711d2224c61d816705562e62085c0b90182189400884448173189408580b90c4a0fb4085c2e70df609e407ec0d3057e0a52074c4a7021d039e3518c5a814301cc02085ef086e199484285ff15de0e64196836b128d027e124801101ce314c04f82570abe2b8c635801f07f20282073c0110492027c12b855f0a4e2b8c63580d302be171a069c2570bda0cf41a3852b0722094a04fc8230023092404f810b029e106c06480d300221bec27a8527052e002439f86a70d1e039c1c884dd0e5608e40e986331d410046069814f07ba042c04f824900221fc4074810301fa02147e787750956352426a82970a66361c3ed40fd88362b9c6238c5706be2e92074c011019201dc71584d901d20c12008c3dd0f1a00440818fcf09560bec240401180220d6403b8ea50d4d034e0a7810b0492078406985ed0df6149c1c885c705520d1c129852a81a7027c124814f03c20e0408583dd089203243f885cf03d60c140c1810301fa02142818fcf0eea1de425587091a921c7c26a829702fe034c28487da81a72b5c0698b3c82ff2af46c38b9481fb106c573860d188e059c11c87df10ca37346e480fd0ece351a0a7c10b013e09240c781ab0df6157c0818297101e2b74404817f00362e6c5a181670932053c386418f813e063c00f87d6831f042c04f801104920e040bf82f9006e0cd42cc8771060a063c61e8b9b15ba31b43168102831f0b142868407031d0be6124809f07020be437a417f8492027c085838102fe00dc3b883050c6a006c5a1410b813e0924085801106b21c0435381e10dd5042e1248359002214643808381006e1a9c3b886ea813f092404f81ab0abe040c085837d0abe095c56e8391187a1bf43f0410b8492027c12b855f0df60a5c155830903122b744738c3c81d303a4085409f8fda1bd404f8381073e00dc2dc8249058a0a9c28b84f105a61fc422588f9106a1954622879b0dfa2b92225c80b17c5027e37a807307020e7c01b85b909c2092416282a70a2e13c416988f906b2112c41a8627013e19546d68401169216f42668a78906b19543c9444b86b2315c40e83a714f613342254833855a38aa1cfc4e10ca620cc625880f073e17146344833849220a6162811b054d202e57387c78fce2e92270c24909c2095c18484e10bda0e041c890db006d) (ReplayFast.packedGroup 6 0x356a085c0c1160e33f40858bba82e30e2c3b187670eda1e3c3bb8da702e2048c3d883e307f62c720b8c1d71f463e342df8233052e18f431d857e8247346432a8d1a815b086c056807b102a17bc261802f06a6086415380f321b6048c266817706e205c466f83f5043a05fc1c880cf0f7505fe32c8657070e014c1b68d44824702b42f790db00f620542618353054e0a8c2f780f300f604ec1c8887507b2075c3938d4d1a921e440df81c11f1608cc14b86670822337c25981c7010216b41349117083210a433e83910712092c1d086e302461534036413b8276014a0b8c02f126e17bc179903f096e05c421d858d069a15ec1c9417185e640fc21d8b1e82b717bc415413b803a19ba099c0730f4102b6056811f828e22e2056c13b015a130c017835302e2199c45d811f0e0221d411c841f0266056c32a850919f20acc123415b82b633ea099c41f047219dc12381331f22075c3df85990721056e16a8199072216740ad8d30823f00bc37181d5002e05fc43a80730f42062c32a8cf90836047c2168246823f0b9408f855b0339062e371817f10ea00bc03987a1002e075469b8a2d146233ec20d818b048e3f347bd8db71d220ffc7aa82f5050213cc27c84ad046e08d41d4875483170b9408f819d044234c20bfc1d5047204cc6d984e7048d05c61a986590cae2f3c6a2817f155e1c045968239083e080468584af0f6e05c40c5420185aa0664029859d02b60e1a0bfc6570cb2075421f8b2d00e61e84685841b095e1edc3ff81718886091a0a3c6591b7904ee0b88353005e152405684c30cce21d40a3813b047215ac371417182e20d4c0178549015a196432b80e9028e05fc6a28b2d08f22aba0b8c17100a71964029417186a600bc2a480ad09860d1c32c8657027635145968aaf04fa08e46d940ad815a22e432c8dbd015b05c41eb83b3015a17a4261802f06a61c0432a88750432308420e825482e3130c7a383b30aa206e410083d7015a17a41ad83530722195437182191ba230841d581710cc2140c49e83fb06d2250a1ebc3b31e8e130c2d684bb003a35641eb40ad815a0ecc33e8f47098616bc1dd8f8900760e1479a84c91076167420c834d22020fd41f087731afe0f661eb83910caa075c4568d2e87af34ac2eb8d30815b0ecc33e86b500c6130c1eb88750dc619540568d2e87af018c5518d31015a2c6a1d9c5e909860d4c32c86571ba2086400e8c370b3a1f541c343b181761a846f040ad87f602b21a3c353005e15241e58d53024611942c8407f80fe412c1a386b0822f1cec02085b30df2045c0b9439d8cb205fa1c8cd290caa34aa0cec19d04f50e1e32b889886eb0a5c125c5ad03b20eac1258ed486e31c0424540d38b4e034a050c0c101410d8601587d28693030438540cf803a033a0dec1bd04ed021e2f08086834f0a6c0d3405b802a016a1a1c01d0cf50cb604f832c807b00f41e643118afa0d220ccc0c103310c06229800a8513030478d417d987e05be329800a827b00941d940538cae34fa023c047027a014c56f80c102de2b6a09ec0470f6903ae06083590279014e3098047808e014c0058c3f068603aa029c05300161aca08acd7900a1014e08a86a307da157c34e805307da1bec14b817d060223a443d417d89ea1bec004855f09de0a240be83018cae007c62a417d8d1a106433a8da280a70fb42af869d07da1adc2f6855f09de014c1448657190a31ec180823907ae3202083c1c7020e0c442048375098205f403f83471cf50d0e2af821718cd04560b780eb8986011e060811501d60d0c2f6800b1876157c62c90db18ba0d8462f81ab17aa11b427b80470d6e2274630436181820d642ce865b07e60cb21a1c11504910cce1ac85e70b5a165419981530b02100c3c5433389220dc43c542fb8f3e1132165c4391b8d045604f81150bce0f7407580c100160b2a16cc4090c8e211418680051c89045604f86b7001603ac17d809f0bd20b6420e84f70fa2040c0af8115105e2d2c416877c822b19542818b49022a2e8a17dc09f05e316740aa42d981820b2e16c803681d7030407582cb001630ec62486fb052e007c47486b718c10b2e0758249818211120b7c6b7013d03ae04f86b70fae027c07585e707ba030400580370b7201ec27d84f106b216b42f38595068613dc15382d3003e05bc32a87c717c505be5d187e70f2503ae07586f5013e10743e8810302de12ac23e8483108105be6b387b107ee140c64140eb86b2027c32d85f101d6315c32a875281d7002c1ac809f056e030407583dd006d03ae04f83590cb6002c15b80c1112200dc081841d02de31f43c680ea82df143c32a877518f635342e5414d9b4e029209ec2b7006d011e5ce80c11731002e0a682ad008e002c0b7824904f604f425f86fb08b9092642a8c5a829b002c0b7809e808f002c0b7846d04920ab441280470df60532158cb0b0caa2c22155c021157103f607e86fa847b2f1432a8bc2845b16dc54d41ef9a3e195468e41ed8aee105a0dec47d05e21f0a005c16f00150526155827b0902052415841678a061ec2005c833001504f6156827b02361202005c00b027a0ab426a84bf055a09ec1c8845c827b002c29a861105ae08b208fc3df0975017e06085e10762167420480051c8a193402f861c821700743a78f9b11b501be06084f71781002e005806f0216)))) (q (q (q (ReplayFast.packedGroup 6 0x3740b38b8507f603646e88b8881b31b3418a83a109560dec39a8480810b00c42d084a1050e0a2c1ac82290bc63e4c3f581390a8a03642e18ff50c5e050c170833880fb140c20d8d6b010a12ac3ba84811a9a1cd403e4167806216841b78483094209f402c414d80b22dd206ec05916ed02265c58059846a21c2004c0c101da01640048bf7166a02242af806b07f21f2c60640898012030402c82c8801301641ac80ed01123cbc2af85ed09ea0b9c37d82570a4e01ac0028009052e0a1c21380b5064a050c11182150466097c1a8826103861cdc1e6872f0ef604ac0b382551591022602c80ed032e0224014814d0532062c15382bd10320b840e780dd0f26206c61740dd803e1ebc06e41cf805220dc25082870285062e00f818b103a0e94614418b83160e9406ec65518550226060808900b203742c180ed0c8620720c5c06b098a12ac1c587630eb210ba0b3c167074e10ba0b3c1cf14cd03761ac859b07da022402c80dd11f201aa06ec1cf05bd022614c8059818203b402c82d701ba3cbc2f682e70df6149c14b82870111037607680c100b20b5c06e814d062e059c5b683bd020a33ca0b3c0c101da0f641178105091a030443887290e0a33c4190827d04b1044632a8b0a81bb03b4060805901ba04440b38b6d031604140608cf2831703041fc83791efa226c3be88cd1a05059e2cd88f9018233cc06083f906f23df43be88cd1a15044606e80c11995037607680c105ae03741ea834d02ce29545b78b69075e07640888b67054e0b1410885ef0606250434d822904b21fbc30d828702e3098c17e41118a0604420b3c0c1091a22fc0828a8d0c6233ba06ec0ed0182166c1b683d90182123447c816d07ad0166076805901ba3cbc2f682e70df6149c14b828705ea022619281430446022410a40dd80b20d64076816701ba00a438082f502e2062c3d78b7e831705c417a83a9020a24041d284c50eda34643d38b2082e30bd45808ceb16c604143ad8cd481bb059c02c80ed0c8603740b880ed0ed62dfa0b8c3a9074e1bda06ec0ed16c603b432180dd10e20624382871f1a9a038c25587c10846351c27082d319ce0bbc5804167829a166c02c816702e223e41ac859b07da03b45c38a590a862dd20b8c0ed16c5059e2cd88f900b2059c076864302e20ea41d38a9882e301640b380ed0c8606343b6877d098a12ac1fc8821119a2aba0b3c59b11f203b4321818d0eda3354368870506b2166c1f680e30956351c673405981da01640b38f2f0abe17b427a82e70df6149c14383250286088c0f8821500ca0f3473340b59f2604e419c83510169059e0768059029a059c1e4810502ce1234076835900b200a4380814d02e213143e587290ed60fd468a83111a0905c645f836907f2107432a8f731701059e07683b306b20164014870101da059c082831c82cf0f7426284ab02ce42643ee41678e2e059c3fe414d8b36246441b828b050e02e60a182e121c101660768643071201640a681710abe02e440e417181da01643218171103e1aa20b8c0ed071201640a686430752041405c414d83161bec12b8527052e09f438383f902e20534360841d156d05c61fc8a5702e228fa0c5c8bf079101661c480ed0c86016406e8b5d058a14541d940dd875204142c58a8680b3190c21a86fb04ae149c14b827d00b2294c5b08ab50756062a02cc6d50da21cdc38281c101c6055c1d484ab01ba426402c8a42886b0f7426284ab0caa108e545874319c10e2607683590b360fb42138389084610d432a88f916ed10d621380ed0c860ea408286550a2d108e1ee84c5095622fc1fc83150caa2e221c4c4270712108a213c35920ed108e2cd80ed084623e45ae4423820a0fde32a8cd687db17a479e438987120d64076907707650e26076864310e20634382876d01c612ac84c8d47071219541f6438986b2095c1c48afe87db33a42f4813087b319545b743d78caa33d2117c48d0cfd06ee0a1822f03750f2632a876b17010ece32a8b64876321c41c9874287531b4442f83938e0a12ac071c15708fa120424184f101c61f146d643898b3620121bcc0c115210db6060834c86d32aec32a8ab886230c44882434d8caa33321a3cb650caa2d8a18ccb6f0caa2db217dccf50caa33ca17ac01f00362d8a16bc01f00362d6a166c01f00362d7a161c37f1c0a0f2420341f983f2069448c83cb1aa63bb479088108567108c7f342af800a0b5a11ac7051b0503b67a1828f04ee0c6407690f5035e08d423740ed9e860a3c13b802d21ea03b2149c5e705230d646e7425584aa2ffa140c655181d04c61ac8e5681db0b6c07682c3055e04c212ac55d00d508de01d828f005a0d546c08278822700b414790f5052608dc08981308497088c0d9825f042504c609880ec846f00b414882cd036908d60168345025203b2100c6511fea15f470b8d04826304c422f419d874a1b320a6c019029a3ab20c5c1d9076105fe1738f4282e310747b940f58452132a056c0ad069e086c12b8046815b02b42b380f4821743ec2d0802f036e1e5c6be40f5815a1264017835308fe0fcc23e88910aa603d42a487010a3e14f42918f65054d03d6056849908fe11f42a984ab07e622442cc859d0b1213c428c80c1005e011c17d8523020613dc07984b50afa14f429c8687088e03d41bc827d074205c408581d7003a) (ReplayFast.packedGroup 6 0x8c40e1826714e20f342924061800601840c58003008e0ef47a3807309ea1f5a030c1030096000c0308c5b18e2033c06940618006012c1ee83cd00260ef40308c4901a6313a030c003015a05e4030844483170f7402387d104a23d1c0398bd91b8631346b7849e8207000c1ee8047020629cc10b87d100e635dc3ae849f1899040e1ee8003008e0d641de87d10206062c056891b14dd062e1de835907ba000c023821f045e312439f807309ea374404b818b08320402117c003008e089e039875c843f011c03984f50de5083606081ca840703040d8420196f234cc36d8a9e83ef03040ae41f38006315c056818281cf039c1a781d9873a19f2073c00301cd073e15a863a839719ac43a41b796ee19545ba416386b217c40b18655165201740aa415d82ba1b8a0dacd311e3e34da030c00300c21bca0d9c003008e06c61a781b10006011c1a7865910e906c624d8b1a835b0d3c1ce4147869e051a090c3530b3a080c18680d70cb604820d4c003098505e61a78003015a1adc19640af9ed6131c34b80af0f0e05e47b14061800606a432a8b4b174a018463e41a980062d245d18a7900c231ea0c5cc4b18a2119c62b4171803a209a0b1c5711655053620e876d0efa09cc3e0414188061104161413987f20eda09bc6ab0e25047600d8f4881f7143416540ed86ae0dc206ec5a10565018600a90a900c1034e0ec818d1f021db43d183748007000c07680b90bda0b9c40c82e30ade03ec0e884e909ea1bec13c8005052e0a7c0d481ad0286085411982610256190c74c40ab8bda206417380ab09d209e414381ad0d5902e61a985a11e2102ae2f682e7103218dc2938215050e088c35c8142809f0fec17c400991220472003c2e510320372001c0030452178c2cf800719be3ebc40c80090362013c10f40098b3e0a1c0b88544800f000c11485e31f86002407680ab000e062c08f40078506047c1fc80068113167c2f18229005220dc0c281a5036e0a2c2a2808904020b8412783388157002405580028137026c0a040ab8b3e178c114832906a6127428990db0cb6103c70b826c809f07dc12c4003809e000c05c80ed0b360024069823301561fec09b83870aae234a09bc35b059a0e44334867d00020e943ac85c90a3502ae055801f0dc60e440ec8732817303b40018891009e0024123811f06b60fe40038657070e234c17a88ae800f047c1ad82cd0cd206343e5877d119a34da001c139000617bc1ab80ed009e00247638e570102001c055c65711a6196402988a9155d001e37186670cfa1e641c84003800603b40278009023e001c04286e30cd221d47dd876d0efa04dc33e80d50b62199a003c2e5061e136471580fb1d9615cc2ac81630155000e02781cb00e620640768009023e021437180030b7603a4111823f0cfa41742a1866680070024371801f0172000c0038dd10cce150c33e85b30f5902e6076801f00121b8c45d866903121b940d980b9050e05340da839103a6220a0d9c2230366074c0f988830721072e172881904320376874822f04fe2922027c00901ba013a0b3c581025d013e0278139830a20dc01480b989420a2c05c411d906e0c3c40c80d8809f002402780dd8b420ca2069ccdf01ba06b45e5404f809e00c40b3404f809e0024069832881bb206466f82a10446113a069c0d320e2082c11188190d26050c0e581b481a7082c111881905420b840a182870c1604e2027c04f01a6059a06cc2e51c5643a419140d381da00242d0803101ba034c766811d05160364055808481a7089c00485a1006203b406e811d01b202ac00480ed010b021408f404f809e002419485a111f200c42d081b901a6344429b833f03970b0409cc35704ea374481a811b1b8d034e105807b0bde0a1c300404f80120ca4069804f001203b409c867c809f002406980310b420d4c0dc804f1a223b3429b82c10cfa3b1c106827481570b940e7404f81da00242d0803101ba06e402781cb01563c8c1a086be839f01dc0a841cb850e0a2c11180b881a703b400481cb039e1b8c00980d2845f088c10690e10285034e2d08031023e199c069841b1e6617020e7cf4703970024027811f0722199c37183ab03b20dcc43b41c38bce03e40e5843d048a14e436b863a837703e40e585390d7a14820c5c8d3090e05b20c2c28720a1059e0048328829b166c14381f7036904e62d485a1069200c42bc83b90e323c342e084a30a7e0ae47ad8415107240e2042c2470cae0e1c04287d4823b383c28e40dd894639d41bf40d9a0aa151c1bf407d80fa2dec32c8b8a80fb195c3744009801201f4172830f21d2380c1f381430446292413f83e9030902262cf81ba810b006c0098a5880fb0a2c16e40098012168406e807d001200c42d084a104fa0dbc24180c101da0214606805916d9021603e80c1050201f4060800900621684250827d06de120c0768059063101f600485a101ba01f400485a1006202240358359010a047461783fb01b23744619408981120dba08ec35900d6374408e80d907f618a208ec655186901f600485a100fa037637d867304e101f600485a100620dbc03e808980f60b1472d811d0ebd01f600480310b42128413e836f090603b404280dd01120dbc241814d06b201f409c8dd1170d04e61b7848300b10376004808500621684250827d06de120c1ac80ed0caa)) (q (ReplayFast.packedGroup 6 0x6de06e81650006011c0608b0b004a0e3420c81bb0cbe3b640db41bb8006011c13e8568836f00941fe8365116e2c4a0b2c0dd15f2195457b40dd81ba002c6f68f2f03c603fe12186ae81bb1adc0da80ff01ba05945768ab315d2008c0608aeb06fa2bd20b2c0c10a2a3f9c81389690ada17d435b847481bb06d407f8ab315ee06dc57681651fce037456384830c42011a0dbc1b501fe2acc0608aeb0d6e1f8c57a40ff818206d457580ff15d2176457681e10d6e2bd207fc0c1036a2bac1ac83bd15da3f9c8138483095603fc57887290d022bca0dac003069e011a0d6c1e7122d064e11d816e80ff0f1c03f417980f60a84307844e8103020464c40dd855e03720bbc4191d260e0a0b8c2db1bdd04de1ac82b6817b21c41c9909880db01ec27d850d042202f42c0878b0326119403684f7027a0e3a05ec07b09f602f4205821109ca38fc0364127881212441bb410d80560cd42038d5281f72c6c1cb8ad481f30e5c607807b054e0f4c27d40b7813e3192050c80d014102c6039854f086e199440685ff0a420e642ac833b066100d601a8073026e036c12880f9087a03ec05b80b108220434202829d024d04360b8810d045609fc150417199be05dc7d741678442326a0a2c221197d04b625c8087028904a6013834b02520faa095c3591ca9046609590a302ce39f208bc31b08f9043e0238c5f00c631fa04dc0ad00b60d6c0f9800302e2026c2758b22813702b4001817101be016c1ad81f301820d540c6877d021e00ec0158e2907ca026c0eb8d2b1a7a3b4468d409b800605c4368871f0daa1cdc7c581bf1a4634d45c484ff0d1a055c04d410f815a000c0b886d50e6e1cb402d835b03e6020c7c58b891f3e351206fc0df00b60d6c0f9810f00f617bc010866f00a5043e06080df06b607cc02d8d2b1a6e075c7cf81079dae1cb206fc0ad018201f2041c1d703aa2a9a02dc0ad018201f416a835b077206b40b181b703aa06d408381791a4a3df40c486d10efa1b94382812d179e046402d80bb165a010408b8eef021e106424183e10106037a0dbc2d503ed06d61ad83b9035a05e46a1826f05aa0d6c1dc81ad02c635620bcc65701820b541ad83b9035a05e469b8aa3050a3dea0b1c02102c506b600181f3100e011a0c5cabb015a2c0a0bccb7d015a33720b1c34f004a005c0acca8b015a296a0a3c6571955051601584688277000c624834f199903ce0018c5d069e340a06dc25105de036c245843d01f2096c01a87e481b71a5407c40d382a60efc24b8173019f102c4b440c38ba20fc2027c221009d020632b8c9e80bb021406180d300ba06b404082a705b603cc1a885ad0546337c1349117083201ec30182c7069e00742368329070e11c4394405d81a6020403d85e90cae11b41a780cf11a60ca42dc84870e520172069c5e91e8e01ec067c34f0275030e0a3808581a6030c042834f0cfa0a9c169807b0bd21f4427d813d09e20b246d68318810b000c2d68081054e0b6c042834f003a0b4c03d83570bd21f4406d8329048e072c067890111ba1b3c1c887ab112e1bb406b88770802088439485ab0e9e205c2fd811d02b2198c1d1848f0d161f9c29640db800616b404082a705b60214169807b0bd21f4427d84f709e204f40b180cf01b60d3c367871d028a03ac0bc865510e62ae20bccb310fce05a206dc34f01b6177a09ec081054e0b6c03d86030bd216b407984930852192a042c5e90862094421e80850575036e1a7818d0daa1b3c3b0872d0dda04f42a58401044216ac06d8d56827b19543918285185604f4618416380f613ec278834f053236b41a340c38186040e1a782fa8187034c2d6834f063a047c0ed835902460cdc0618757045a009c17581ee81870d3c08f831d0bd20a442d687d10006030c0db80eb804a11440ab87450a95034e0568f4701a601ec199834f07221d2403e40d39e8e02b41a781230e9206da067c1d710021b7a030c40101a500de01b8061019e16b43e883dd0006030c27f834f08da127c19440cf806e018404780ce81a7088408e40cf803a0d3c0ec8769062d023e0308003069e00740c68761011a074c0eb808f019e0f3c2128329074210ba067c34f0bd216b41ee80030fa2030c00e808d03ae034c0ea80cf01d60ca40ae858f10ed03ae1ac80970ed21074545891b0fb1034e0c6877d0caa2334069829107f60172067c08d03ae1b3c376818d0ec20d3c06780eb0ed206d433440eb99ca35545b240cf831a1df41a78655019e034e3a38328819f1b3c3768291077a01746aa86c4811f17a431283910522025c2d18419083a04040b14061800617a486d85ad011e02b41ee87d101860d3c00e86cf011a1bb40eb80611702355469d4061831a1df432a88cd07f634e2025c021011900de00181b9008e018402580370bd210c412882ef05fe000c02385ad010a10f434e4085865e192431d404b80c2000c1ee846d008e16b4067804b0fa2094403982cf1b86034c056808f0109033e00183dd08da011c3e8825100e60bbc1678dc305a635bc067822701a7000c23683dd1ade127c3f940cf800636b4527849f015a29ba030c0030372018401b8061019e012c001804704ae122c37a40cf8006011c0678a7318ce1f441288073006a157c12d8905082206ec2b140cf8006011c2d681b901d61f4421882511e8e01cc17782e105fe) (ReplayFast.packedGroup 6 0x13bc66380a300d600040608c9f0fa20e9c36e8cc2801b324c1fc800d018216f464f400d96ae324c0118cb5090a22c2004c07516ae00240c28bf302ae03742c9800d06b20c2c24284a50fd10376014807501b232fc044822905ce3cbc37d81a5016903665ab8c93004601ac00087291116121203ac0310b422d5c03a84a106de09f41458483017e01645f940bf8062168403b82e5061e092c06c40b980d6000420e868d0a662fcc2778cc680eb32d405c807480ff327c06080a280d701ac03f8cb48147196465a407f8abe01d632c8cc680d717bc035839716ae04145f9406b80d6324c00f807b0bde030464f8357072e13ec1538bf309e20b4c03a807f1506190481f407f80d6324c0608c9f06ae01ec05185ef09f613c403a8a83074e135a03acd89099a2eb43f3803680d700bc3cf87bd093203bc03584031b7638fc205406b8f7a17bc179903f1f6613c40c88bf316ae0a9c1698dac80bf0bc402f85e108121ef403a84b7017e0c340b9807f024d00060a38ca30182325c0358c3d0232000408b406b800232340a380ff194500060a38ca301f6000461e8b5101ba00840a38ca301c2329c0608c9707be01ac08883a914fa0eac1e78ca480032d4408c8137194a32ac000806a81bb051c65180e1194e12a406e4137828e328c0708585194d04666558657194619542138cac822301ac0708ca70b3a00ac0888b511956161c1b74117994a1dac64640ff8182325c65580ff0f0a329a07fccab01fe32ac01283590caa32b434087af1949044665580fb01ff195c65140fb81c21d0465340018caa195c6568ca30002329c2ce80fb14fa00ac206836f0da6045a07dc6571946030464b80150761038606e800181c20002075c701006d038600e801b187a159c5a840018d12230486d8ca50d6e32b42dc80010e0606343b086d501c2030464b8b510e5a1c446468cab0e4630f401885a1094206ac1b7827d11da01aa070c6d50f5206346548ca5028e328c0608c97014a32343a08567194e30f4655863f044217dc1d640dd995a195465540cd82a20b440a540918122325c20f8c9c8123108420e8ca8810f027c61d404386aa000c7538a7e80730a2c0dd827a806f05942764013802600dc01c80dd079e195459340398182037408880370072166447c8087008605941ad8003008e037432a818b06be2c4a043c037007203747a38655165500e601b8039008707a4005403982ca06dc13c82d30caa000c02380c101ba2c2c581802511162c4c03d85ef058a12242788a4d0b1e0374236816901f500de02181650006011c06e803703ae03345914037806e0a5c02181650006011c01c835b01ba07043988d7f00263e7c32a818a806f010c0b28003008e00e4056827704fa024401b80390086059405684f7037a12d41c784bf04ee03740158e3d010e16242bf40cd8caa004a01bc04302ca03040018047006e0172043c2770072010c0b280ad0006427c14a8dfd008e09f41b78087012318143fb8d5a810f12f424a83c503ea142a021c03901ba002c41f80310b42128414585b501fe0ab42bf86bb03c500e601c81650016010c13d909f0375010e01c82ad02c900e606e87d90026000c02380dd0182195415881db1645004e0098b21036600e4048800b008e2bdc1a780ad165a2ae4010818d0efa1eac0218b2507f608841f1868b0bf5010e0218b19010e2c24023809100162bdc0568ab90042004c590859900720334015816b02aa2ca2066c0431632011c048800b15ee02b455c80210072021c58480131642292c1ff8233019a0cbc26e40cd87ba04dc22440438016010a043c0470016080c57b40138122004c043800315ee16d43034043808e2bdc1a78326802703ac009816f008e06c457b40139496004c0018af70122168452580eb1632010c56081890da23534372870501c234440e9852b1612064c1d0894f019a2ae2070c00315ee292c2dc809104fa0a3c55c80e106ce120c4188e51039a0e8430b8b088087000c0218af681d702440608b09010e000c2d0821b15ee2ae4018836f0942120c13e801b01d6292c38a886300b212ac560814915a503ae250829b01d6210c0f381c903360712043c0910016011c57b81d7015a0aac046403981222c440d68b1901822c2401c80870a6210242f08a4b15723ecc00a8ad302320ec45904119962206b458c80910072037416c805e80730244588803900162bdc0568ab9035a2c6415382c5101a0b4c2788dad15a500e60d68b1909ee000c57b80910b422c940d68b19158206cc590803907e616d41498ab90c0e2ca4525811903a614a208cc00301fe2bda01cc00315ee02442d0803101822c241d083ab1ca2292c24c81e700720c0408c88428367000c0f48af6835b02441a98659165a06d42f58af70016168484040eb8536079c01c81ad10860a3c08c409181d62bdc0488b09018206ca075c09110aa2c22048cb0101222c640758af70016010c36186d91582292c30f8ab881d706cc048cb010386002c57b8047004a076c0f08b2114960f3c59281ef1622203447c8ad301d610041108091157107be44780468387000c57b81c30a6907a60f480fe83c3000c3ab80468387449c005828b0377090c18f81e30d5d06de0b28003008e037432a8b03004a1d940b281b7095611f42418003008e09f40dd84011c6506ee0018221008d))) (q (q (ReplayFast.packedGroup 6 0x5412b802e802b030400a808700160004048801d012d00561ac805f0182002c0008029192216841f98b55002a43bc04880d8802b017c0148c910b420fcc5aa80c100160004540801500ca01cc048809680cb0d6402f8029192216841f98b550062002c00080f500ca152406e803680cb017c0148c91006216841f98b5515020dbc2418bab10c6195413e8527000d00a600580010caa001c03480290bda0d64213817f103213d406485270df60b9c14380b503460c9434f81431fde088c0f885cf00ca0852034c00b0002106c0bf80ff012d017e0058074806b00d424540558bde01b401ac03501d900be32a8006801707ac2af80a3000d001600581b5006e011c2af8001000a1cb4397877b1f7a015402883e10742326465984190ade3cd2002c00b036a00dc023801f06b615bc2f684f50df6149c17384ef000a0afc13e8beb1b26067c10e81d3042a00244438b53051a0d441ae8cb3083e17cc1d08069005e027464c402f94fe04e46474007800e325402f8150800f055c003802b0182328402f800101c200dc1ac8700800f017c0008007005e2ebc0ab80c119422a140a78c9500120d640968cbb030e2d642f287f9188e106c2d08dd11989001e0178baf02ae017c00080c119422a140a78c950012038401b807916b204b410c800719761794623407982ae017c00080c119422a140a78c950012086c3b88c47027e32ea017c15700be00040608ca1029e3254070803706b201e472c802f015d01e602f800102ae0304650814f192a038401b8187015d017e09b812b01de2d6402f8409198201e40af8c4680f3033c542805f07ea03bc5ac8141023a3aac5fa8037011201e465b4141843a082a067c05f0812330420180ef16b2006c36a80890e5a32dc0048723188e16840a981410922033a02fc05f1982081c62380ef16b2057e004813184421b1a02fc05f02ad03be03d815f196e04dc077812b82563252077c02f0f7a36ec28c84990f3e14340778e3f080e06441f7412b8256311c0448130825704ac004415f801211b40854131996e030465085ef02621dac65d40c589be03120a0c02b028102460488e3681bf071c06f409b836a026a041c34f0105014e029839080e301c426641558126011a062c575018905260058304826f3284060815681c304dc0708b58826f057c09b412d825a3d1c662412d825a052465b87b9000205545fa87cf122505263dc8001025a030465087cf031a1df41e78f4719820aa4662412d8b320d4c01583cb1aa61c041fa8165000201ec09682e9198207e4623801d0292088436a87ab0bf21cb431e88ad03a63b6a0b2c02b06a61c0401b82d51942354c1fa8eed00aa1df40448cb7093220b45ac4157811232da0aaccc702aa195c65b4155818232847a3877106260f3c6628b590002330400d8d7905510546000814f82a20022095c01f029e33040a880010bc2195c0c68cb7014a32ec2cb812a82a3195c1de8cb6829f1004110862316b2053c2c78a84829703044364149803a06320a3c04700c60c220a2c5ef086e0444332413782160022093c2ed1db5046620b80c2822f01ec2f786710aaa044681f8aef0a7207b2085c6570caa32da080c17d018230ea01fc03f001503fe00d83b481f70d5476340eb800602b414a40e3890a3c22070c41d01b1037665e801b1af2157206cc01b012d032e00083f50176323c33683fb196102ee1fc8000813b29fc0748ba91e321ddc1108cb10bc6027401b8257026602c4065409d9e321ddc6e48221196208741aa80bb073e027465782330b5237a466f80cb996e02f63a38000817313bc0518cb6814f119483380a70c1e1052051c6550011017e230805e8113195c004406b8a2205ec712400d8a06127a004c00d17e60b9403b8891001201ac649808904f20fcc10c90e9052a0c1c195814a811300345f984ef0146331a035c00d17e613bc66380a300d601d61de8000801b0024622800d192601ac0008089175a01d464f802508ee1da465a408980ea327c0048c45001a324c012806b0002022465a870f006e196412b8cc681130034649806b00020fe40048c45004a115a03ac0c1196a01ac00084ff001a127c649400d801231140068a8300ea030464f808916ae1d0424c8771028a11f40ca8cb88113003454180750182327c0048c45003a01ac0008871031a1b3c382876d0dda038c6aa84ab197e1c546a384bb1972169466140758012311400e835300d6000465a8075193e02e434687d5122600dc20c8cbf198601fe080865a80eb32d40048c45003a01ac000807516ae00bc099803711e61f543a5407580d6000465a84ff001231141a986f1197e178c2ce8ec6801b0024622801d00ea2d5c03f8089196a00340158353017203aa044c07516ae00ac0048c45003a0d4c03580010182327c38080bd006d01fe03580010b3a32fc0a283fb023901d60158009188a00741a9806b00021c0401b80750b3a32fc1fd807f196a030424c8c9f0e7211f203fc59d0faa32fa03ac3f3196a1c3c006c199193d002600490f5051e05fc663800d0216028a006c00902fe331c87a8bf300d60004649874707f21dcc3ac800d1506044c370859b1971003600490f517e605fc663806b0002324c3a387730eb2254c0448cb9197e1c4403f4009832e01d40068a8300120364065400d992601ac000800d17e6) (ReplayFast.packedGroup 6 0xc601d84e2805f157c017401b800e157c018801b005f015c050401b803600bc0034031800e04d4016801b026a00b4017c55f0419006e00081b90b9a001401088e9052e0a9c13b82e1003500b6060855f0289001e003802d0abe0762016c005020a00b40038655101a3032016c0070abe20346074029800206e42e6800302b500662c082c50a0a031c00c4007800e0e04014802d005e00c403d85ef0abe030c08c84590222441a018c55f0ae62182017c5ef0002000c75d815b049a0d14026402d8002157c00181b90b9a056c08b40298abe001c03d865c8037000400181b9052a116c1a5825319bd001e00280010006027c2af801b000e0b1415384f10a1a0b4c6d68029021a015c0098003013e008416f84211d2223a42558297037900a60008003013e006c0028007058a13c415382d31b5a008403d85ef0abe436c30a861900521b9c365889714c900a601486551856020c2fe8a6a805330a453481d70bf9006e2f78001000606e40ad833d068a01342e640078042000403d85ef0abe19bc86d8052800b000400184a7069e01f40008003094e0d3c00a8b8b002a2e1c00a80c116da001400a8b750002000c2538007004a005400d85e311162e0a00dc41b0002000c2538007004a001410c842d07c900160008003094e0d3c002401980f608fc2158782800f00540038b62802b001c000800b0006129c1a7865517022d941e78025170a222c5bb8005800a0a9a003c0010006129c1a7801900020054015800b0006129c1a7801b079e001a00dc001069e006c2f790db000d006e00080c1069e1b24014872d0ef6006c32a8b6f16ee0aa45c2401b96da2e0c1548b74802b000406083590006129c1a780150b32006c38083cb1aa63bb41fa853f005a169c1e7841508c617540e9801302923e2c39a873709021dec255805101e22d9a016c10d0a1a0b1200dc0010006129c1a786c90002000c25380150b32169c72d836f092a0f3c19a83590372075400d801300e6152400780290e4e35240df823307b605cc1ca83c306f6118c05385d30baa02cc34281fd04ca0d0410982e5030100a60ea80290caa22b45c14029869e09bc5c2401b83aa08e47c587311b4e35fc761862b09a10056000800b0006129c1a78006801700540008003094e075c7c080010006129c1a7800b00332e2432a8b868017000400184a7069e01f40008003094e3e6c0058239069e075c0cf8725052e1c9c6a680c1002601cc00c865516da000400184a7069e0a5c0eb8f9b033e1c943938d4d001608e400980730032195405285b916c606f43ae84ab06c6296200cc0c10b722dbc0528b650eba05640ee81bc802b00040018343003a0042005c1d71b623e8a003cb810caa2dfa002c11b063e237c2404001800a00040d382a505c209ea002c16f00030054000800903a2042a000c0090112005400d817d0032002c0008005191e042c25d85ed1dc232c465786b7009e32ca002c089002a006c051800704ae00bc002401b8012005400d80ab0215006e00c8089002a32cc004800b0002032c00d8c8f033a32bc085859b0b4e13a200dc01500120d4c2d08f11021500660448029002a002c000801b00320fec65880238b3a178c07d40198016000400c8029002a05f4016803b051215bc53f8007002e18e45f5803100a2008a018c0171af100b600d800b00020064014801502fa0074016825709ea149c01b83c104fa32bc4358a7f077635e41f0805108323cd4659402d800e006400a817d003600a400e8015001600042d984bb19620eb431c827d09b22faa00dc00b000200a400a814b003e00b45f5802f003601cc12b800711c623346b187771e3229fc0b08484803700a400580010296005400f802f006e006c08a8cb2803700a40a5802f0b5a00a400580010296007c00d8f16805f002c05d402d802a02e2011c7d11965006e0a58015007615bc53f80071e321ddc00d80b917d5006e00580bc803300a401180150016052c04480bb0002006c5a9802d026600dc0178a7f00620064367877700a2035465940318032166c77e83af195d00be016813306aa3a9c01d8077051e04a413b81af04f220642584023805200542d08031026600bc77a8361030a008c11b8f2c805f00a40188133006e006c00a800b000201040218b5301fe23cc0178b3280871684089402f806e002c000841f0c4a141c01790f8808300a42d0801b002a01040898b52808300a42d0801b06aa1964003817f1bae2d52017c4f104ba001a011c03106aa0114054800e8037022400a801b001600040118cb3005e00c40998037031a107c3be80510f920fd43368cb0805f005400d800b0002052c05d802f00e60104021818d0ec21b8465785a90f5900be005814b002a006c000802319661e0401b402381a20054005802f0296008c05d80e2805f168406a4029810200560148015018200bc00d801d169e159c61d402f80520054060802f0b4200c410d84a106de2d3c13e828b090602fc02c8be6805f002c0008029002a03042368101005e326c0b383fb00be2d3c1f98dbb02e22244278911507c608146be405f801600040608015005e326c1fd846d0202059c00482850e46017c39680070dde36441b5402f8052002401787410976149c2d680fc80bf088439e4029801600040608015077a322a00ac01501461adc00340158012)) (q (ReplayFast.packedGroup 6 0x5c00080ad0026002400a807d0016000400a81cb0002000c0238015001600843bf815d07ea02346a981d700a5005e00980010006159402340138012004c0008003002e17a42b2809e802f00c400080170edd00660008015001a0ca2009c00b00e6000400a800d00721d74194400d8066007c00c803900020054001800d0026002404f80350016000400180150026002404f85e9043235dc24f401380160004001804700e6018c0b0818f028e00740c1400d803200e40068009003616cc01d87ac801b0064006801300350036005801900020054006811e8037002c0008015023d0036005801900360004001808f001a0f9410c84d90bc609f41fc83ad0bb634b200dc00b0002005468983f90016000400a85db011e34d200cc0390002000c0148047004a002c01c8019007e002400080030052011c03d85ef07ba0d5c00a86590caa072c10c8c2100ba00b469980d10dfa14b200cc07b06ae006c6c48041001617bc10c803f001200a400080150396091c00c8bc90dfa34d2020c001000600a401e8046803700fc00080030052011c1ee805d003500fe03d8161006d00a603d83570051006632b807b06ae000400a800302aa00f40038d4502c2362400c8008807b0f7400081c700b900e60058001002a057201bc1c7003500d600580010006011c06d87cc806700c404a80008063002c0008015035100be32c805a8027127c239816c8013002c073800b001205bc04040098026000c00440138006195c0058013193100a6266800b01b6006a00ec4fd093d005612b81b480130024009c825055a14d401c803e801700bc0148013003a000400a834f00160304018813b06fa33a2018c02f0052004c00e800b01821954665837d19cd00be0148013000200541a7800b018211b4047831680530ef4005402789d60002009c0270caa0004056801d002a002c1ee800301820d64046818d03ae00a40158701002605240a683e51a02133c31c4029802a000400e808d03aa002c060846d15220df40478aaa804f009c00e8001002a0d3c0608029005e0a1404686c71ef6075c0198d03079e00c2019c029003a000400a834f00160d641be818d029a2ab40458012805f00740008015069e002c0608d4506fa342a014c01d0002005400580c108da3d1c275808f01e5009e00080ad005219540134029800202b4002801500160304236808f16d9009e0028001002a0d3c00580c108da023c5b7401d803a00560008003008e030412b8015016e027c2094015818200040018015008e095c22240158016000400183dd0fa2011c2f4807304a23dd4218825706b2005401384cd0d4e00a42c4802f02ee18ea017c2690c1208c2014c3591ba1009e00a800100061f442f4804700e609447ba843106b21cfc0138f3104d201fc11840278002002c00183dd008e095c0bb40158002000c023825700160f7400a83cd0d2100560008003008e095c05680730eba1bac2f4800b07ba1f44177825101ee15040bb85ad039e02ca005c00b00f600040018027006a04f419984f70029009e414800a80331bf45e740158002000c00d80350372030402a802880170004001800b0cf2011a005c001069e00dc1168027006600041a783f7001600f4013803300020d3c00c800301820d64056802b0e02004c0a483e5002a008437e8655005e348a00ac0410029002e00080c108da075c02180ad011a0084042800a808700040198027069e0fda020cb711e8e2d7201ec001069e0f3411e4027808200f4000801903b600dc019834f0caa08b40918027079e0bac68f4041800200640ed8033069e0a14246865502460f3c22a8d1e807b0004019834f0caa2dda01bc565000100ce0008019006634640eb81db19aa02b40258b7480670004001803304320b9426c8e2b21d209f414b884d153200dc0a4829500d60cf41e840378432178c68e84d904fa38ac03b82e5112200040018359015a05c40388d8919aa0794066852f03f603941d081268067000400c800301820d641f2803316ea02b466a80250eae2a640138701002600dc5e186fd005e348201bc359004e1c0427b40338002000c1f280210066158454c40338042000400c80c1005e0f341e78d211786347437e801300e61d740308cd48033006406080010006040c62c40198066006400d80c1005d006600080ad054e0b4c2f7807b09f613c410c80c1006e30346658025007a00645df87e7002500de00c801d002617bc2af80c1006e195407c40378caa01ba00cc5ef00f613ec2868219054e0a8c00c80d2806700042af8003049100c61108d06805f0174000402d810a006e00080030abe17bc0038047005e0cb2003c00700f6157c0908005000e006c0188021105200b2018c5ef08d500be06080b1128d00b603d85ef0002157c0ec832901ae077c02940298066012449b401b800206e42e680050042000c00d8cdf1f5e08cc170825306960a5413b82971d31006e00380010372173400d8179053e0874002802104ee09f408381a08037001c1128001000606e410484d2800f00040018007005a011c003802d0052006c00380c1000a00c401780371a6604c469640378abe00da018c005000e030400d80210002157c06f80310daa1cb432c8200805f30cc0988c2c805b2034017802c806f196467487511a81006e00d8007018217bc2af8219048d) (ReplayFast.packedGroup 4 0xb0032001c0028001002a00bc0038023000e0014004800f0002000c05686eb006e0e0400a800d0026051c0f9801104d6043a009c00f0002000c05686eb0cb2020c046400f80020d5401587010cb2026a004c001015a001c1aa85ad00c600241c28f89005600ec1dd883b001e0e6c0628013002e0bdc70c80e9025d005e0158001015a05d4390809900ce04940848016802700ac1aa803b001e20ec16a80630002000c0dc8241041e3da487481fe8013001c002800b0002000c0318047002a196402d816309d6014a002c007000202b401b8003000a0f9400485e906aa2244763400980160f7c4488385000202b400a8003031e1364715827d052e21340ae400580160004056801500fa00040018007000a018c023802109d6002c003800501aa3d1c000800300c6011c0108015001a1d346868d2b050a140c31c8f7b1b6e0fd426d8a9c800b002c0008003015a063c0028015001201cc3ae8012802f03ac13b40138042158400586e28013002c0008003015a063c00280210012026c5868027162a35e423d40098016000c056818f0126026c0c6877d0012343c23d84eb1a4d0026005818d0efa228c21f84331a1a0b5454a40078016000400a800d0652004c00480010006011c00d8001015a00f400340098016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28988 : (runProg 6 (evenMask 217) (s28988,get4 s28988 0) p28988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h70 h73 h85 h89 h122 h123 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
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
  have u59 := (R u123 Z2999 123)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s28988 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4751,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1038,Z6434,Z1038,Z1038⟩,⟨(R u6 Z1943 6),Z7449,(R u6 Z1943 6),(R u6 Z1943 6)⟩,Z2768⟩,⟨⟨(R u6 Z261 6),Z5015,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1322,Z6814,Z1322,Z1322⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7558 u122 122),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3078⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5230,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R Z7134 u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,(R Z7784 u122 122),Z2314,Z2314⟩,Z3399⟩,⟨⟨Z773,Z6010,Z773,Z773⟩,⟨Z1765,Z7282,Z1765,Z1765⟩,(R u112 Z2481 112),Z3684⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4778,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u6 Z1114 6),Z6606,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1996,(R Z7471 u122 122),Z1996,Z1996⟩,Z2785⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5075,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1394,(R Z6866 u122 122),Z1394,Z1394⟩,⟨Z2184,Z7604,Z2184,Z2184⟩,Z3166⟩,⟨⟨Z591,Z5277,Z591,Z591⟩,⟨(R u96 Z1603 96),(R Z7160 u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,(R Z7812 u122 122),Z2344,Z2344⟩,Z3460⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6170,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1818,Z7316,Z1818,Z1818⟩,(R u113 Z2558 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1178 85),Z6734,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2021,Z7495,Z2021,Z2021⟩,Z2864⟩,⟨⟨Z378,Z5110,Z378,Z378⟩,⟨(R u96 Z1444 96),(R Z7065 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,Z7626,Z2228,Z2228⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5380,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),Z7206,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z7845,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3515⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6262,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z7369,Z1854,Z1854⟩,(R (R Z2652 u50 50) u51 51),Z3854⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4926,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1235 96),Z6784,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),Z7535,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z483 u9 9),Z5148,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z7089,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2274 112),Z7758,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3339⟩,⟨⟨(R Z721 u70 70),Z5875,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1735 u33 33) u50 50),Z7251,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u127 (R u112 Z2435 112) 127),Z3641⟩,⟨⟨Z1015,(R Z6338 u122 122),Z1015,Z1015⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7408 u122 122),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u113 Z2713 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4757,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u85 Z1070 85),Z6538,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1956,Z7454,Z1956,Z1956⟩,Z2773⟩,⟨⟨(R u6 Z267 6),Z5060,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u89 Z1336 89),Z6841,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2146,(R Z7565 u122 122),Z2146,Z2146⟩,Z3105⟩,⟨⟨Z548,Z5253,Z548,Z548⟩,⟨(R u96 Z1558 96),(R Z7142 u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,Z7793,Z2328,Z2328⟩,Z3424⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6102,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7289,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2506 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1128 85),Z6626,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2006,(R Z7476 u122 122),Z2006,Z2006⟩,(R (R Z2810 u51 51) u53 53)⟩,⟨⟨Z341,Z5083,Z341,Z341⟩,⟨(R u123 (R u89 Z1399 89) 123),(R Z6875 u122 122),(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R Z2188 u122 122),Z7608,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3181⟩,⟨⟨Z605,Z5296,Z605,Z605⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z7167 u122 122),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2349 48),(R Z7820 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3491⟩,⟨⟨Z924,Z6194,Z924,Z924⟩,⟨Z1825,Z7325,Z1825,Z1825⟩,(R u113 Z2604 113),Z3816⟩⟩,⟨⟨⟨Z139,Z4876,Z139,Z139⟩,⟨(R u85 Z1186 85),Z6742,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2026,Z7522,Z2026,Z2026⟩,Z2873⟩,⟨⟨Z398,Z5127,Z398,Z398⟩,⟨(R u96 Z1451 96),Z7072,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u123 Z2232 123),Z7734,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3318⟩,⟨⟨Z660,Z5464,Z660,Z660⟩,⟨(R u96 Z1650 96),(R Z7212 u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2402 48),Z3613⟩,⟨⟨(R Z983 u81 81),Z6278,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1859,Z7382,Z1859,Z1859⟩,Z2670,Z3861⟩⟩,⟨⟨⟨Z190,Z4939,Z190,Z190⟩,⟨(R u96 Z1242 96),(R Z6790 u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z7540,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2965⟩,⟨⟨Z504,Z5173,Z504,Z504⟩,⟨(R u89 Z1511 89),Z7097,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2281 112),Z7765,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3359⟩,⟨⟨Z736,Z5951,Z736,Z736⟩,⟨Z1750,Z7259,Z1750,Z1750⟩,(R u48 Z2457 48),Z3647⟩,⟨⟨Z1019,Z6366,Z1019,Z1019⟩,⟨Z1906,Z7415,Z1906,Z1906⟩,(R u113 (R u85 Z2720 85) 113),Z4164⟩⟩⟩,⟨⟨⟨⟨Z35,Z4762,Z35,Z35⟩,⟨(R u85 Z1083 85),Z6554,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1971,Z7461,Z1971,Z1971⟩,Z2777⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z5064,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨Z1347,(R Z6853 u122 122),Z1347,Z1347⟩,⟨Z2164,Z7593,Z2164,Z2164⟩,(R u127 Z3145 127)⟩,⟨⟨(R Z561 u73 73),Z5261,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1574 32),(R Z7149 u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2334,(R Z7800 u122 122),Z2334,Z2334⟩,Z3434⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6118,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,(R Z7304 u122 122),Z1797,Z1797⟩,(R u113 Z2513 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4805,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u70 70),Z6651,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2013,Z7482,Z2013,Z2013⟩,(R u127 Z2821 127)⟩,⟨⟨Z349,Z5092,Z349,Z349⟩,⟨(R u123 Z1406 123),Z7039,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R Z2212 u59 59),Z7613,(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z616,Z5305,Z616,Z616⟩,⟨(R u32 Z1629 32),Z7187,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),Z7826,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3498⟩,⟨⟨(R Z931 u81 81),Z6210,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1843,Z7353,Z1843,Z1843⟩,(R u113 Z2614 113),Z3823⟩⟩,⟨⟨⟨Z156,Z4906,Z156,Z156⟩,⟨(R u85 Z1190 85),Z6751,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u48 Z2039 48),Z7526,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z2891 u128 128)⟩,⟨⟨Z459,Z5139,Z459,Z459⟩,⟨(R u96 Z1458 96),Z7077,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z7742,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3323⟩,⟨⟨(R Z669 u73 73),Z5666,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R u96 Z1658 96) u128 128),Z7219,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u48 Z2410 48),Z3617⟩,⟨⟨(R Z988 u81 81),Z6298,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1865,Z7398,Z1865,Z1865⟩,Z2674,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4946,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1281 89),Z6798,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u57 Z2086 57),Z7546,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R u123 Z3042 123) 127)⟩,⟨⟨(R Z508 u73 73),Z5185,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1522 32),Z7101,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z7771,Z2295,Z2295⟩,Z3380⟩,⟨⟨Z740,Z5970,Z740,Z740⟩,⟨Z1755,Z7266,Z1755,Z1755⟩,(R u48 Z2471 48),Z3658⟩,⟨⟨Z1027,(R Z6390 u122 122),Z1027,Z1027⟩,⟨Z1922,Z7419,Z1922,Z1922⟩,Z2734,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z6574,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z1977,Z7467,Z1977,Z1977⟩,Z2781⟩,⟨⟨Z310,Z5068,Z310,Z310⟩,⟨(R (R Z1383 u25 25) u59 59),(R Z6860 u122 122),(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2171,Z7598,Z2171,Z2171⟩,Z3158⟩,⟨⟨Z567,Z5265,Z567,Z567⟩,⟨(R u96 Z1599 96),(R Z7155 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,(R Z7805 u122 122),Z2340,Z2340⟩,Z3441⟩,⟨⟨Z894,Z6142,Z894,Z894⟩,⟨Z1813,Z7311,Z1813,Z1813⟩,(R u113 Z2551 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z6670,Z1167,Z1167⟩,⟨Z2017,Z7491,Z2017,Z2017⟩,(R u127 Z2833 127)⟩,⟨⟨Z353,Z5103,Z353,Z353⟩,⟨(R u32 Z1430 32),(R Z7050 u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 Z2223 123),(R Z7620 u122 122),(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u127 Z3252 127)⟩,⟨⟨Z622,Z5373,Z622,Z622⟩,⟨(R u32 Z1640 32),(R Z7199 u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),(R Z7834 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3506⟩,⟨⟨Z936,Z6238,Z936,Z936⟩,⟨Z1847,Z7363,Z1847,Z1847⟩,Z2628,Z3829⟩⟩,⟨⟨⟨Z161,Z4915,Z161,Z161⟩,⟨(R u32 Z1218 32),(R Z6761 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z7531,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 (R u49 Z2910 49) 57)⟩,⟨⟨Z475,Z5143,Z475,Z475⟩,⟨(R (R Z1488 u21 21) u25 25),Z7085,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2260 48),Z7750,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3328⟩,⟨⟨(R u6 Z679 6),Z5738,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7226,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2431 112),Z3632⟩,⟨⟨Z999,Z6322,Z999,Z999⟩,⟨Z1869,Z7404,Z1869,Z1869⟩,Z2679,Z3876⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4971,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6803 u122 122),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,Z7553,Z2110,Z2110⟩,(R u123 (R Z3049 u121 121) 123)⟩,⟨⟨Z518,Z5211,Z518,Z518⟩,⟨(R u32 Z1534 32),Z7106,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2310,(R Z7779 u122 122),Z2310,Z2310⟩,Z3388⟩,⟨⟨Z761,Z5994,Z761,Z761⟩,⟨Z1760,Z7274,Z1760,Z1760⟩,(R u112 Z2476 112),Z3666⟩,⟨⟨Z1031,Z6418,Z1031,Z1031⟩,⟨(R u6 Z1931 6),Z7445,(R u6 Z1931 6),(R u6 Z1931 6)⟩,(R (R Z2757 u50 50) u53 53),Z4743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1039,(R Z6438 u122 122),Z1039,Z1039⟩,⟨Z1951,(R Z7450 u122 122),Z1951,Z1951⟩,Z2769⟩,⟨⟨(R u6 Z262 6),Z5057,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1324,(R Z6815 u122 122),Z1324,Z1324⟩,⟨Z2136,Z7560,Z2136,Z2136⟩,(R u123 Z3086 123)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5236,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z7136,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,Z7786,Z2315,Z2315⟩,Z3412⟩,⟨⟨Z774,Z6014,Z774,Z774⟩,⟨Z1770,(R Z7284 u122 122),Z1770,Z1770⟩,(R u112 Z2483 112),Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4779,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1122 85),Z6610,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1999,Z7473,Z1999,Z1999⟩,Z2786⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5077,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u123 Z1395 123),Z6868,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2185 u122 122),Z7605,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3167⟩,⟨⟨Z593,Z5280,Z593,Z593⟩,⟨(R u96 Z1604 96),Z7162,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,Z7814,Z2345,Z2345⟩,Z3465⟩,⟨⟨Z920,Z6174,Z920,Z920⟩,⟨Z1820,(R Z7317 u122 122),Z1820,Z1820⟩,(R Z2574 u122 122),Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z6738,Z1181,Z1181⟩,⟨Z2022,Z7497,Z2022,Z2022⟩,Z2865⟩,⟨⟨Z385,Z5116,Z385,Z385⟩,⟨(R u96 Z1445 96),Z7067,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2229 123),(R Z7627 u122 122),(R u123 Z2229 123),(R u123 Z2229 123)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5385,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1646 96),Z7207,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),(R Z7847 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3542⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6266,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1856,(R Z7374 u122 122),Z1856,Z1856⟩,Z2661,Z3858⟩⟩,⟨⟨⟨Z180,Z4927,Z180,Z180⟩,⟨(R u96 Z1236 96),Z6785,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),(R Z7536 u122 122),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z484 u9 9),Z5152,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u89 Z1505 89),Z7091,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2275 112),(R Z7760 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3351⟩,⟨⟨(R Z723 u70 70),Z5883,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7254 u122 122),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u112 Z2436 112),Z3642⟩,⟨⟨Z1016,Z6346,Z1016,Z1016⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7410,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u113 (R u85 Z2714 85) 113),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4758,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1076 85),Z6542,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1958,Z7455,Z1958,Z1958⟩,Z2774⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z5061,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨(R u89 Z1338 89),Z6847,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2154,Z7588,Z2154,Z2154⟩,(R u57 Z3111 57)⟩,⟨⟨Z557,Z5258,Z557,Z557⟩,⟨(R u96 Z1559 96),Z7144,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,(R Z7795 u122 122),Z2330,Z2330⟩,Z3427⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6106,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7291 u122 122),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2507 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1130 85),Z6630,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z2007,Z7478,Z2007,Z2007⟩,(R (R (R Z2813 u51 51) u53 53) u63 63)⟩,⟨⟨Z345,Z5086,Z345,Z345⟩,⟨(R u89 Z1400 89),(R Z6878 u122 122),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2189,(R Z7609 u122 122),Z2189,Z2189⟩,Z3182⟩,⟨⟨Z612,Z5298,Z612,Z612⟩,⟨(R u127 (R u96 Z1608 96) 127),Z7169,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2350 48),Z7822,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3493⟩,⟨⟨Z926,Z6198,Z926,Z926⟩,⟨Z1828,Z7328,Z1828,Z1828⟩,(R u113 Z2605 113),Z3817⟩⟩,⟨⟨⟨Z141,Z4878,Z141,Z141⟩,⟨(R u85 Z1187 85),(R Z6745 u122 122),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2027,Z7523,Z2027,Z2027⟩,Z2876⟩,⟨⟨(R Z401 u70 70),Z5132,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1452 96),Z7074,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2233,(R Z7738 u122 122),Z2233,Z2233⟩,Z3319⟩,⟨⟨(R Z665 u73 73),Z5537,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1652 96),Z7214,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2403 48),Z3614⟩,⟨⟨(R Z984 u81 81),(R Z6282 u122 122),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1860,(R Z7385 u122 122),Z1860,Z1860⟩,Z2671,Z3862⟩⟩,⟨⟨⟨Z191,Z4941,Z191,Z191⟩,⟨(R u96 Z1244 96),Z6792,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z7542,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u127 (R u123 Z3030 123) 127)⟩,⟨⟨Z505,Z5178,Z505,Z505⟩,⟨(R u85 Z1512 85),Z7098,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2285 112),(R Z7767 u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3372⟩,⟨⟨Z737,Z5958,Z737,Z737⟩,⟨Z1751,Z7260,Z1751,Z1751⟩,(R u48 Z2458 48),Z3649⟩,⟨⟨Z1022,Z6370,Z1022,Z1022⟩,⟨Z1918,Z7416,Z1918,Z1918⟩,(R u113 Z2724 113),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4763,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u85 (R Z1089 u81 81) 85),(R Z6558 u122 122),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R Z1972 u70 70),Z7462,(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z2778⟩,⟨⟨Z300,Z5065,Z300,Z300⟩,⟨Z1350,Z6855,Z1350,Z1350⟩,⟨Z2166,(R Z7594 u122 122),Z2166,Z2166⟩,(R u127 Z3146 127)⟩,⟨⟨(R Z562 u73 73),Z5262,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1575 32),Z7151,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,Z7802,Z2336,Z2336⟩,Z3436⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6130,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1798,Z7306,Z1798,Z1798⟩,(R u113 Z2516 113),Z3760⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4806,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1148,Z6654,Z1148,Z1148⟩,⟨Z2014,(R Z7483 u122 122),Z2014,Z2014⟩,(R u127 Z2822 127)⟩,⟨⟨Z350,Z5095,Z350,Z350⟩,⟨(R u32 Z1419 32),Z7040,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,Z7614,Z2217,Z2217⟩,(R Z3208 u128 128)⟩,⟨⟨Z617,Z5317,Z617,Z617⟩,⟨(R u32 Z1631 32),Z7189,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2362 48),(R Z7827 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨(R Z932 u81 81),Z6214,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1844,Z7354,Z1844,Z1844⟩,(R u123 (R u113 Z2615 113) 123),Z3824⟩⟩,⟨⟨⟨Z158,Z4908,Z158,Z158⟩,⟨Z1199,Z6754,Z1199,Z1199⟩,⟨(R u48 Z2045 48),Z7527,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2892 u128 128)⟩,⟨⟨Z470,Z5140,Z470,Z470⟩,⟨Z1466,(R Z7079 u122 122),Z1466,Z1466⟩,⟨(R u48 Z2253 48),Z7744,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3325⟩,⟨⟨(R Z670 u73 73),Z5712,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7220,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2428 112),Z3618⟩,⟨⟨Z989,Z6310,Z989,Z989⟩,⟨Z1866,Z7401,Z1866,Z1866⟩,Z2675,Z3868⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z4947,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6799,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u57 Z2089 57),Z7548,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R u123 Z3043 123) 127)⟩,⟨⟨(R Z509 u73 73),Z5197,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1523 32),Z7102,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2304,(R Z7773 u122 122),Z2304,Z2304⟩,Z3382⟩,⟨⟨Z741,Z5974,Z741,Z741⟩,⟨Z1757,Z7267,Z1757,Z1757⟩,(R u112 Z2472 112),Z3661⟩,⟨⟨Z1028,Z6398,Z1028,Z1028⟩,⟨Z1923,(R Z7420 u122 122),Z1923,Z1923⟩,Z2748,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4774,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z6578,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z1989,Z7468,Z1989,Z1989⟩,Z2782⟩,⟨⟨Z320,Z5069,Z320,Z320⟩,⟨(R u89 Z1388 89),Z6862,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2177,Z7600,Z2177,Z2177⟩,Z3163⟩,⟨⟨Z586,Z5266,Z586,Z586⟩,⟨(R u96 Z1600 96),Z7157,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,Z7807,Z2341,Z2341⟩,Z3443⟩,⟨⟨(R Z904 u17 17),Z6146,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1814,Z7312,Z1814,Z1814⟩,(R u113 Z2552 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1173,(R Z6678 u122 122),Z1173,Z1173⟩,⟨Z2018,Z7492,Z2018,Z2018⟩,Z2836⟩,⟨⟨(R u6 Z354 6),Z5104,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u32 Z1431 32),Z7052,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,Z7622,Z2224,Z2224⟩,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨Z628,Z5376,Z628,Z628⟩,⟨(R u32 Z1642 32),Z7201,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z7836,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3510⟩,⟨⟨Z941,Z6242,Z941,Z941⟩,⟨Z1848,Z7364,Z1848,Z1848⟩,Z2645,Z3830⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4916,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1221 32),Z6763,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),Z7532,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z2947 57)⟩,⟨⟨Z478,Z5144,Z478,Z478⟩,⟨(R u89 (R u85 Z1497 85) 89),Z7086,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2261 48),(R Z7751 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3333⟩,⟨⟨(R u6 Z680 6),Z5743,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1712,Z7248,Z1712,Z1712⟩,(R u112 Z2432 112),Z3633⟩,⟨⟨Z1001,Z6326,Z1001,Z1001⟩,⟨Z1870,Z7405,Z1870,Z1870⟩,Z2680,Z3877⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z4989,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6805,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),(R Z7554 u122 122),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3052⟩,⟨⟨Z519,Z5213,Z519,Z519⟩,⟨(R u32 Z1535 32),Z7129,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,Z7781,Z2311,Z2311⟩,Z3394⟩,⟨⟨Z765,Z5998,Z765,Z765⟩,⟨Z1761,(R Z7275 u122 122),Z1761,Z1761⟩,(R u112 Z2477 112),Z3668⟩,⟨⟨Z1034,Z6422,Z1034,Z1034⟩,⟨(R u6 Z1934 6),Z7446,(R u6 Z1934 6),(R u6 Z1934 6)⟩,(R (R Z2759 u50 50) u53 53),Z4744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4754,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1040,Z6446,Z1040,Z1040⟩,⟨Z1953,Z7452,Z1953,Z1953⟩,Z2770⟩,⟨⟨(R u6 Z263 6),Z5058,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1327,Z6817,Z1327,Z1327⟩,⟨Z2144,(R Z7561 u122 122),Z2144,Z2144⟩,(R u123 Z3087 123)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5247,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z7138,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,(R Z7788 u122 122),Z2326,Z2326⟩,Z3417⟩,⟨⟨Z775,(R Z6018 u122 122),Z775,Z775⟩,⟨(R (R Z1786 u33 33) u51 51),Z7286,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u112 Z2485 112),Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4788,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1125 85),Z6614,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2002,Z7474,Z2002,Z2002⟩,Z2787⟩,⟨⟨Z329,Z5078,Z329,Z329⟩,⟨(R u89 Z1397 89),(R Z6871 u122 122),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2186 u122 122),Z7606,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3175⟩,⟨⟨Z599,Z5287,Z599,Z599⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z7164 u122 122),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2346,(R Z7816 u122 122),Z2346,Z2346⟩,Z3488⟩,⟨⟨Z922,Z6178,Z922,Z922⟩,⟨Z1821,Z7319,Z1821,Z1821⟩,(R u113 Z2602 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4869,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1184,Z6739,Z1184,Z1184⟩,⟨Z2024,(R Z7498 u122 122),Z2024,Z2024⟩,Z2866⟩,⟨⟨Z386,Z5120,Z386,Z386⟩,⟨(R u96 Z1446 96),Z7068,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,Z7629,Z2230,Z2230⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5422,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1648 96),Z7209,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R Z7850 u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3572⟩,⟨⟨Z967,Z6270,Z967,Z967⟩,⟨Z1857,Z7376,Z1857,Z1857⟩,Z2664,Z3859⟩⟩,⟨⟨⟨Z188,Z4929,Z188,Z188⟩,⟨(R u96 Z1238 96),Z6787,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z7538,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2958⟩,⟨⟨Z497,Z5160,Z497,Z497⟩,⟨(R u89 (R u85 Z1509 85) 89),(R Z7092 u122 122),(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2279 112),Z7762,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3352⟩,⟨⟨Z724,Z5891,Z724,Z724⟩,⟨(R (R Z1737 u33 33) u50 50),Z7256,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R u127 (R u112 Z2437 112) 127),Z3644⟩,⟨⟨Z1017,Z6350,Z1017,Z1017⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7413,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u113 Z2718 113),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u85 Z1077 85),Z6546,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1962,(R Z7458 u122 122),Z1962,Z1962⟩,Z2775⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z5062,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R u89 Z1339 89),Z6848,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2156,Z7589,Z2156,Z2156⟩,Z3115⟩,⟨⟨(R Z559 u73 73),Z5259,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1560 96),Z7145,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,Z7797,Z2332,Z2332⟩,Z3430⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6110,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7297,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2509 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1134,Z6649,Z1134,Z1134⟩,⟨Z2009,Z7479,Z2009,Z2009⟩,(R u127 Z2815 127)⟩,⟨⟨Z347,Z5089,Z347,Z347⟩,⟨(R u123 (R u89 Z1401 89) 123),Z6880,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2198,Z7611,Z2198,Z2198⟩,Z3184⟩,⟨⟨Z613,Z5303,Z613,Z613⟩,⟨(R u32 Z1627 32),(R Z7171 u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),Z7823,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3495⟩,⟨⟨Z927,Z6202,Z927,Z927⟩,⟨Z1833,(R Z7329 u122 122),Z1833,Z1833⟩,(R u123 (R u113 Z2612 113) 123),Z3820⟩⟩,⟨⟨⟨Z152,Z4904,Z152,Z152⟩,⟨(R u85 Z1188 85),Z6747,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2028,Z7524,Z2028,Z2028⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z403 u70 70),Z5133,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1456 96),Z7075,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2235 123),Z7740,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3320⟩,⟨⟨(R Z666 u73 73),Z5636,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1653 96),Z7217,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2405 48),Z3615⟩,⟨⟨(R Z985 u81 81),Z6290,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1863,(R Z7389 u122 122),Z1863,Z1863⟩,Z2672,Z3863⟩⟩,⟨⟨⟨Z192,Z4942,Z192,Z192⟩,⟨(R u96 Z1245 96),Z6793,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,(R Z7543 u122 122),Z2083,Z2083⟩,(R u127 (R u123 Z3031 123) 127)⟩,⟨⟨(R Z506 u73 73),Z5183,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1520 32),Z7099,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z7769,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3375⟩,⟨⟨Z738,Z5962,Z738,Z738⟩,⟨Z1752,(R Z7262 u122 122),Z1752,Z1752⟩,(R u48 Z2462 48),Z3651⟩,⟨⟨Z1024,Z6374,Z1024,Z1024⟩,⟨Z1919,Z7417,Z1919,Z1919⟩,(R u113 (R u85 Z2725 85) 113),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4768,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z6566,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R Z1974 u70 70),Z7464,(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z2779⟩,⟨⟨Z308,Z5066,Z308,Z308⟩,⟨(R Z1359 u122 122),Z6856,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2167,Z7596,Z2167,Z2167⟩,(R u127 Z3147 127)⟩,⟨⟨(R Z564 u73 73),Z5263,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1578 32),Z7152,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,Z7803,Z2338,Z2338⟩,Z3437⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6134,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1810,Z7307,Z1810,Z1810⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,Z6658,Z1155,Z1155⟩,⟨Z2015,Z7485,Z2015,Z2015⟩,(R u127 Z2827 127)⟩,⟨⟨Z351,Z5097,Z351,Z351⟩,⟨(R u32 Z1425 32),Z7043,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u123 Z2218 123),(R Z7615 u122 122),(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z618,Z5345,Z618,Z618⟩,⟨(R u32 Z1633 32),Z7193,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),Z7829,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3501⟩,⟨⟨(R Z933 u81 81),Z6218,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1845,(R Z7359 u122 122),Z1845,Z1845⟩,(R u123 (R u113 Z2616 113) 123),Z3825⟩⟩,⟨⟨⟨Z159,Z4910,Z159,Z159⟩,⟨(R u32 Z1209 32),Z6755,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2048 48),(R Z7528 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u57 (R u49 Z2898 49) 57)⟩,⟨⟨Z471,Z5141,Z471,Z471⟩,⟨Z1476,Z7081,Z1476,Z1476⟩,⟨(R u48 Z2254 48),(R Z7745 u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3326⟩,⟨⟨Z671,Z5720,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7223,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2429 112),Z3619⟩,⟨⟨Z992,Z6314,Z992,Z992⟩,⟨Z1867,Z7402,Z1867,Z1867⟩,Z2677,Z3874⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4953,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6800,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u57 Z2095 57),(R Z7549 u122 122),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u123 Z3044 123) 127)⟩,⟨⟨(R Z510 u73 73),Z5198,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1530 32),Z7103,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2305,Z7775,Z2305,Z2305⟩,Z3384⟩,⟨⟨Z742,Z5978,Z742,Z742⟩,⟨Z1758,(R Z7269 u122 122),Z1758,Z1758⟩,(R u112 Z2473 112),Z3663⟩,⟨⟨Z1029,Z6410,Z1029,Z1029⟩,⟨Z1924,Z7422,Z1924,Z1924⟩,Z2749,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4775,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1095,Z6598,Z1095,Z1095⟩,⟨Z1990,Z7469,Z1990,Z1990⟩,Z2783⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5070,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1389 89),Z6863,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2180,Z7601,Z2180,Z2180⟩,Z3164⟩,⟨⟨Z588,Z5271,Z588,Z588⟩,⟨(R u96 Z1601 96),Z7158,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,(R Z7809 u122 122),Z2342,Z2342⟩,Z3445⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6158 u122 122),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1815,Z7313,Z1815,Z1815⟩,(R u113 Z2554 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1175 85),Z6686,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2019,Z7493,Z2019,Z2019⟩,Z2840⟩,⟨⟨(R u6 Z365 6),Z5106,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R u32 Z1432 32),Z7054,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z7623,Z2226,Z2226⟩,(R u127 Z3257 127)⟩,⟨⟨Z634,Z5377,Z634,Z634⟩,⟨(R u96 Z1643 96),Z7202,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z7839,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3512⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6254,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1850,Z7366,Z1850,Z1850⟩,Z2646,Z3831⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4921,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1229 96),Z6779,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),Z7533,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z480 u9 9),Z5145,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u89 Z1498 89),Z7087,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2269 112),Z7753,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3335⟩,⟨⟨(R Z718 u70 70),Z5744,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1723,Z7249,Z1723,Z1723⟩,(R u127 (R u112 Z2433 112) 127),Z3635⟩,⟨⟨Z1005,Z6330,Z1005,Z1005⟩,⟨Z1871,Z7406,Z1871,Z1871⟩,(R u113 Z2708 113),Z3878⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4992,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1307,Z6810,Z1307,Z1307⟩,⟨(R (R Z2133 u73 73) u121 121),Z7556,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R Z3075 u59 59)⟩,⟨⟨Z522,Z5217,Z522,Z522⟩,⟨(R u96 Z1546 96),Z7130,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,Z7782,Z2312,Z2312⟩,Z3395⟩,⟨⟨Z768,Z6002,Z768,Z768⟩,⟨Z1762,Z7277,Z1762,Z1762⟩,(R u112 Z2478 112),Z3670⟩,⟨⟨Z1036,Z6426,Z1036,Z1036⟩,⟨(R u6 Z1937 6),Z7447,(R u6 Z1937 6),(R u6 Z1937 6)⟩,Z2763,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4755,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1041,Z6534,Z1041,Z1041⟩,⟨Z1955,Z7453,Z1955,Z1955⟩,Z2771⟩,⟨⟨(R u6 Z265 6),Z5059,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨(R u89 Z1335 89),Z6840,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2145,Z7563,Z2145,Z2145⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5248,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z7139,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z7790,Z2327,Z2327⟩,Z3420⟩,⟨⟨Z777,Z6026,Z777,Z777⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7287 u122 122),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R (R u112 Z2487 112) u128 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4789,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1126 85),(R Z6618 u122 122),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2004,Z7475,Z2004,Z2004⟩,Z2797⟩,⟨⟨Z332,Z5079,Z332,Z332⟩,⟨(R u89 Z1398 89),Z6873,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2187 u122 122),Z7607,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3180⟩,⟨⟨Z600,Z5293,Z600,Z600⟩,⟨(R u96 Z1606 96),Z7166,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2347,Z7819,Z2347,Z2347⟩,Z3489⟩,⟨⟨Z923,Z6182,Z923,Z923⟩,⟨Z1822,Z7324,Z1822,Z1822⟩,(R u123 (R u113 Z2603 113) 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1185 85),Z6741,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2025,Z7500,Z2025,Z2025⟩,Z2867⟩,⟨⟨Z389,Z5125,Z389,Z389⟩,⟨(R u96 Z1450 96),Z7069,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2231 123),(R Z7631 u122 122),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3317⟩,⟨⟨Z658,Z5459,Z658,Z658⟩,⟨(R u96 Z1649 96),Z7211,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2389 112),Z3589⟩,⟨⟨Z979,Z6274,Z979,Z979⟩,⟨Z1858,(R Z7380 u122 122),Z1858,Z1858⟩,Z2668,Z3860⟩⟩,⟨⟨⟨Z189,Z4932,Z189,Z189⟩,⟨(R u96 Z1241 96),Z6789,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),Z7539,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2959⟩,⟨⟨Z501,Z5167,Z501,Z501⟩,⟨(R u89 (R u85 Z1510 85) 89),Z7094,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2280 112),(R Z7763 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3357⟩,⟨⟨Z735,Z5895,Z735,Z735⟩,⟨Z1749,Z7257,Z1749,Z1749⟩,(R u48 Z2456 48),Z3645⟩,⟨⟨Z1018,Z6362,Z1018,Z1018⟩,⟨Z1899,Z7414,Z1899,Z1899⟩,(R u113 Z2719 113),Z4148⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4761,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u85 Z1082 85),Z6550,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1967,Z7460,Z1967,Z1967⟩,Z2776⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z5063,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R u89 Z1341 89),Z6849,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2159,Z7590,Z2159,Z2159⟩,Z3141⟩,⟨⟨(R Z560 u73 73),Z5260,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1573 32),Z7146,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,Z7799,Z2333,Z2333⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6114,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z7299,Z1796,Z1796⟩,(R u113 Z2511 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,Z6650,Z1139,Z1139⟩,⟨Z2010,(R Z7480 u122 122),Z2010,Z2010⟩,Z2820⟩,⟨⟨Z348,Z5091,Z348,Z348⟩,⟨(R u123 (R u89 Z1402 89) 123),(R Z6882 u122 122),(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2204,Z7612,Z2204,Z2204⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z614,Z5304,Z614,Z614⟩,⟨(R u32 Z1628 32),(R Z7185 u122 122),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),(R Z7824 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3496⟩,⟨⟨(R Z930 u81 81),Z6206,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1834,Z7331,Z1834,Z1834⟩,(R u113 Z2613 113),Z3821⟩⟩,⟨⟨⟨Z154,Z4905,Z154,Z154⟩,⟨(R u85 Z1189 85),Z6750,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2029,Z7525,Z2029,Z2029⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z405 u70 70),Z5138,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1457 96),Z7076,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,Z7741,Z2237,Z2237⟩,Z3321⟩,⟨⟨(R Z667 u73 73),Z5658,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1655 96),Z7218,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2408 48),Z3616⟩,⟨⟨(R Z986 u81 81),Z6294,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1864,(R Z7396 u122 122),Z1864,Z1864⟩,Z2673,Z3864⟩⟩,⟨⟨⟨Z193,Z4943,Z193,Z193⟩,⟨(R u96 Z1247 96),Z6796,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2084,Z7545,Z2084,Z2084⟩,(R u127 (R u123 Z3032 123) 127)⟩,⟨⟨(R Z507 u73 73),Z5184,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1521 32),Z7100,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z7770,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3378⟩,⟨⟨Z739,Z5966,Z739,Z739⟩,⟨Z1754,Z7264,Z1754,Z1754⟩,(R u48 Z2468 48),Z3654⟩,⟨⟨Z1025,Z6378,Z1025,Z1025⟩,⟨Z1920,Z7418,Z1920,Z1920⟩,(R u113 (R u85 Z2726 85) 113),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4769,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z6570,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R Z1976 u70 70),(R Z7465 u122 122),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2780⟩,⟨⟨Z309,Z5067,Z309,Z309⟩,⟨Z1360,Z6857,Z1360,Z1360⟩,⟨Z2169,Z7597,Z2169,Z2169⟩,(R Z3156 u121 121)⟩,⟨⟨Z565,Z5264,Z565,Z565⟩,⟨(R u32 Z1580 32),Z7154,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,Z7804,Z2339,Z2339⟩,Z3439⟩,⟨⟨Z883,Z6138,Z883,Z883⟩,⟨Z1812,Z7310,Z1812,Z1812⟩,(R u113 Z2549 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1166,(R Z6662 u122 122),Z1166,Z1166⟩,⟨Z2016,(R Z7487 u122 122),Z2016,Z2016⟩,(R u127 Z2831 127)⟩,⟨⟨Z352,Z5100,Z352,Z352⟩,⟨(R u32 Z1426 32),Z7047,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,Z7617,Z2219,Z2219⟩,(R u127 (R u123 Z3248 123) 127)⟩,⟨⟨Z621,Z5368,Z621,Z621⟩,⟨(R u32 Z1636 32),Z7194,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),(R Z7831 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3505⟩,⟨⟨(R Z934 u81 81),Z6234,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1846,Z7362,Z1846,Z1846⟩,(R u113 Z2617 113),Z3828⟩⟩,⟨⟨⟨Z160,Z4912,Z160,Z160⟩,⟨(R u32 Z1215 32),Z6758,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),Z7530,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u57 (R u49 Z2901 49) 57)⟩,⟨⟨Z472,Z5142,Z472,Z472⟩,⟨Z1482,Z7082,Z1482,Z1482⟩,⟨(R u48 Z2255 48),Z7747,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3327⟩,⟨⟨(R u6 Z676 6),Z5727,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7224 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 (R u112 Z2430 112) 127),Z3620⟩,⟨⟨Z993,Z6318,Z993,Z993⟩,⟨Z1868,Z7403,Z1868,Z1868⟩,Z2678,Z3875⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z4957,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6802,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7551,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u123 Z3045 123)⟩,⟨⟨Z512,Z5203,Z512,Z512⟩,⟨(R u32 Z1532 32),(R Z7104 u122 122),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,Z7778,Z2308,Z2308⟩,Z3385⟩,⟨⟨Z749,Z5990,Z749,Z749⟩,⟨Z1759,Z7271,Z1759,Z1759⟩,(R u112 Z2474 112),Z3665⟩,⟨⟨Z1030,Z6414,Z1030,Z1030⟩,⟨Z1930,Z7444,Z1930,Z1930⟩,(R (R Z2756 u50 50) u53 53),Z4742⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4776,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1107 6),Z6602,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1993,Z7470,Z1993,Z1993⟩,Z2784⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5071,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u123 (R u89 Z1390 89) 123),Z6865,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R Z2183 u122 122),(R Z7602 u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3165⟩,⟨⟨Z590,Z5272,Z590,Z590⟩,⟨(R u127 (R u96 Z1602 96) 127),Z7159,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2343,Z7811,Z2343,Z2343⟩,Z3446⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6166,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1817,Z7314,Z1817,Z1817⟩,(R u113 Z2555 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1177 85),Z6731,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2020,Z7494,Z2020,Z2020⟩,Z2841⟩,⟨⟨Z372,Z5107,Z372,Z372⟩,⟨(R u96 Z1440 96),Z7058,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2227 123),(R Z7624 u122 122),(R u123 Z2227 123),(R u123 Z2227 123)⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5378,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),Z7205,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),(R Z7841 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3514⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6258,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1852,(R Z7367 u122 122),Z1852,Z1852⟩,(R (R Z2651 u50 50) u51 51),Z3832⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4923,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1232 96),Z6783,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),Z7534,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z481 u9 9),Z5146,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u89 Z1499 89),Z7088,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2273 112),(R Z7756 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3337⟩,⟨⟨(R Z719 u70 70),Z5745,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1725,Z7250,Z1725,Z1725⟩,(R u112 Z2434 112),Z3639⟩,⟨⟨Z1014,Z6334,Z1014,Z1014⟩,⟨(R (R Z1893 u5 5) u33 33),Z7407,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u113 Z2712 113),Z3879⟩⟩,⟨⟨⟨(R u6 Z260 6),Z5007,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1321,Z6811,Z1321,Z1321⟩,⟨(R (R Z2134 u73 73) u121 121),Z7557,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R Z3077 u59 59)⟩,⟨⟨Z531,Z5224,Z531,Z531⟩,⟨(R u96 Z1547 96),Z7133,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z7783,Z2313,Z2313⟩,Z3397⟩,⟨⟨Z771,Z6006,Z771,Z771⟩,⟨Z1763,(R Z7280 u122 122),Z1763,Z1763⟩,(R u112 Z2480 112),Z3680⟩,⟨⟨Z1037,Z6430,Z1037,Z1037⟩,⟨(R u6 Z1942 6),Z7448,(R u6 Z1942 6),(R u6 Z1942 6)⟩,Z2764,Z4746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28988 ok28988)
