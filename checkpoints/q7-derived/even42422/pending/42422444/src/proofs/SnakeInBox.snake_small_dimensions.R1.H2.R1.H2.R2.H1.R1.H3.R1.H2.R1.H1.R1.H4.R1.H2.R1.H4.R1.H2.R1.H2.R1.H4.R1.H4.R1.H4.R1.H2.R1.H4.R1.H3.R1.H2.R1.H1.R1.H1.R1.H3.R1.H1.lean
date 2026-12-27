import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s41731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 738672804676976662) (lf 57349)) (node (lf 10773132750418941878276) (lf 963883580894396494) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1477229061658451976) (lf 8855256906177794457646) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 136355549610152) (lf 130852689133618) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 42333143965709) (lf 3539297) (lf 1107975676205760538) (lf 42333143965709)) (node (lf 1071961176731410574) (lf 7895981161854204739600) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717255) (lf 9298239979323086733370) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389566549) (lf 6051171642093026263048) (lf 8389566549) (lf 8389566549))) (node (node (lf 7674566190327676371080) (lf 756694357796782104) (lf 7453376408669798318116) (lf 7674566190327676371080)) (node (lf 135252279746710) (lf 9297870667660967264284) (lf 135252279746710) (lf 135252279746710)) (node (lf 47834326425623) (lf 88520081588236) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067163867) (lf 9224470989938833129480) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7969822190145161576584) (lf 927836092177694764) (lf 1126008766681628722) (lf 7969822190145161576584)) (node (lf 8523341883) (lf 8855256897381701435422) (lf 8523341883) (lf 8523341883)) (node (lf 16779010258) (lf 90170758299674) (lf 16779010258) (lf 16779010258)) (node (lf 3457285) (lf 675618012786769934) (lf 3457285) (lf 3457285)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 9002749780780306956310) (lf 1543577607)) (node (lf 10920724719606218129416) (lf 1117012565295038554) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1663051) (lf 9371873826633658515502) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 1098987169387544646) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 774704907479523466) (lf 3277175) (lf 134148203626522) (lf 774704907479523466)) (node (lf 11879702673) (lf 9371783738148436525072) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 9371909873022863589454) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 9224047651573859532808) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295441555) (lf 783715955829489692) (lf 9076743930354720194596) (lf 14295441555)) (node (lf 12416639129) (lf 7896026204447548293148) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 78073982828558) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419772) (lf 76969169600524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85232590957989897410068490) (lf 1116988376039227438) (lf 1099009158747635762) (lf 85232590957989897410068490)) (node (lf 17114325151) (lf 9371864810638310735902) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 134151224066074) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 1107963581577773070) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40134925950981) (lf 3293515) (lf 1071939182068645910) (lf 40134925950981)) (node (lf 7315267629) (lf 7600743184681767469072) (lf 7315267629) (lf 7315267629)) (node (lf 1053962173263995018) (lf 8043618185729653817398) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 140203773485231) (lf 1107996569813041226) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81605370723245044522893318) (lf 3416479) (lf 115455969345562) (lf 81605370723245044522893318)) (node (lf 33538661834789) (lf 6420178589958019465240) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618231379) (lf 9372081028500401651824) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968363734) (lf 9224110701968642834440) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47832447000599) (lf 810737553727979550) (lf 134148203626534) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 8855364982673246896156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 1071945231530573838) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186097745982) (lf 9224110704167666089996) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 34636696838159) (lf 927841589735833654) (lf 1126008766681940038) (lf 34636696838159)) (node (lf 1548473) (lf 9298275992726942973982) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 945846087204503585) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473693) (lf 1071934784022036494) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1812045835) (lf 3359063) (lf 1098960780235997206) (lf 1812045835)) (node (lf 1433647) (lf 6346391609265000529936) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 8043699252721969889338) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577380161132323012656) (lf 137449758998636) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 26939175854089) (lf 774708755769425936) (lf 891802890870767652) (lf 26939175854089)) (node (lf 31339772698647) (lf 9372026936926361485336) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531287651155116117) (lf 88519813251080) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 16712114393) (lf 1107960283043086344) (lf 16712114393) (lf 16712114393))) (node (node (lf 819742003801809042) (lf 819747502097350696) (lf 1126015363751493670) (lf 819742003801809042)) (node (lf 8389107757) (lf 9297933719155262193694) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 1157533965952270358) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105597) (lf 9002902897670079692812) (lf 2105597) (lf 2105597))) (node (node (lf 270353) (lf 1135009371618508858) (lf 9224471026222716846154) (lf 270353)) (node (lf 1630279) (lf 8855274919476792344620) (lf 1630279) (lf 1630279)) (node (lf 958501) (lf 115459526115366) (lf 958501) (lf 958501)) (node (lf 3457321) (lf 8781559984283183562766) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 945838390623027222) (lf 155655)) (node (lf 98967590576290) (lf 1135020366734786638) (lf 98967590576290) (lf 98967590576290)) (node (lf 13490512009) (lf 7600896323561772761134) (lf 13490512009) (lf 13490512009)) (node (lf 8389533805) (lf 135247849472033) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 111055640772634) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 6715398548333900709904) (lf 3288719405) (lf 3288719405)) (node (lf 1071971074416656582) (lf 9372080998813587701818) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104664576213) (lf 7453124191697502322696) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 819744752580083736) (lf 9002902910864219226148) (lf 1204243)) (node (lf 3825655861) (lf 6862963500321660567580) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 909815644810723340) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372081034555501134042) (lf 639588116256112652) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 32437539397651) (lf 1116987276527599660) (lf 1098989367538040882) (lf 32437539397651)) (node (lf 4228243487) (lf 7527109338470707314718) (lf 4228243487) (lf 4228243487)) (node (lf 6241869901) (lf 17247387674) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 8781325797102559870990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 891795194289373206) (lf 2617368583)) (node (lf 11879653513) (lf 1135039058432458864) (lf 11879653513) (lf 11879653513)) (node (lf 1486237360290619402) (lf 9298140893534214635566) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1648386740367253550) (lf 1107994368642302022) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 918828892453732493) (lf 3449251) (lf 945864778902454298) (lf 918828892453732493)) (node (lf 16174686381) (lf 9371864802941729341456) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 9372062995410194464846) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537923153974) (lf 909801896485797896) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14295670937) (lf 900809546141335580) (lf 1107975676206350372) (lf 14295670937)) (node (lf 16711622837) (lf 7527109337371195686940) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270019068054) (lf 1157515273717448718) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139105067245757) (lf 1098955282677186572) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164998020239958042) (lf 837768497676632116) (lf 7748542346939895201862) (lf 10478164998020239958042)) (node (lf 516129) (lf 9150512888952648220702) (lf 516129) (lf 516129)) (node (lf 8523604047) (lf 137447141023770) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 7305649321597894688782) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 9002902903167637831702) (lf 40134926082057)) (node (lf 7315365933) (lf 6346382602065745772560) (lf 7315365933) (lf 7315365933)) (node (lf 59929625469003) (lf 9371864823832450269238) (lf 59929625469003) (lf 59929625469003)) (node (lf 131407143362735) (lf 141301337915474) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 113810124955787) (lf 3539325) (lf 1126015363751493658) (lf 113810124955787)) (node (lf 11363716799950966136882) (lf 8043492068447412797464) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1522266157712302098) (lf 10805583910) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 9372063017957162926262) (lf 945830694041731080) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30238650327047) (lf 918823944785068062) (lf 1071965570347876390) (lf 30238650327047)) (node (lf 137451705696443) (lf 9150566931048665137180) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885015) (lf 1107974028549603342) (lf 16711885015) (lf 16711885015)) (node (lf 140204578824383) (lf 1071933684510408716) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 86441664369572614550798350) (lf 1080963977066709046) (lf 9224480031222948347974) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 9372026945722454507560) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 141298250907684) (lf 2105553) (lf 2105553)) (node (lf 3408159) (lf 945833992576712718) (lf 3408159) (lf 3408159)))) (node (node (node (lf 122891) (lf 3539287) (lf 9224443976037650251798) (lf 122891)) (node (lf 4228243495) (lf 7600770206279531741200) (lf 4228243495) (lf 4228243495)) (node (lf 52232104534031) (lf 8855364999165921312826) (lf 52232104534031) (lf 52232104534031)) (node (lf 1153054011731607728) (lf 1157562559160598638) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 82209907429036952849072140) (lf 837759150552727568) (lf 1071946878649942052) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 6420178592157042720796) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745107) (lf 141296371859464) (lf 1745107) (lf 1745107)) (node (lf 9445854497302812229816) (lf 9002902895471056437256) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419851410) (lf 927833893154439208) (lf 137447141638182) (lf 963870386419851410)) (node (lf 12685107357) (lf 7600842271570151194654) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 88520753250326) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 945832894810177548) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 981894680869027912) (lf 1108000964973789266) (lf 1319057)) (node (lf 12027664488512367419398) (lf 8043699245025388494892) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16577847527) (lf 130852689133606) (lf 16577847527) (lf 16577847527)) (node (lf 3195179) (lf 8781596013080202592270) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 1107967979624284182) (lf 1335435)) (node (lf 1324083581899038726) (lf 1117009266760155220) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 13490512009) (lf 9297996778346138517550) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930605) (lf 909835987185123398) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112709673787531) (lf 3408241) (lf 134148203528218) (lf 112709673787531)) (node (lf 3288703017) (lf 8855220860888101011472) (lf 3288703017) (lf 3288703017)) (node (lf 1071970524325265550) (lf 8855365009061525962828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905641074869) (lf 675614712641273864) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3422773267) (lf 954852741401444376) (lf 909817291930681380) (lf 3422773267)) (node (lf 3825639465) (lf 6862972507520915324956) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 141296640294924) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298289549712696230074) (lf 9002650696090946486284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 32437673615371) (lf 819750800632234030) (lf 1071972167417741362) (lf 32437673615371)) (node (lf 12819325103) (lf 8043618172535514284062) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 111061479538714) (lf 8389369941) (lf 8389369941)) (node (lf 3211535) (lf 78067875921934) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 1071939182068547606) (lf 4765048839)) (node (lf 3959808011) (lf 1144052854756982908) (lf 3959808011) (lf 3959808011)) (node (lf 129207314784459) (lf 9372062977818008420398) (lf 129207314784459) (lf 129207314784459)) (node (lf 1648386740299874350) (lf 945866983227408458) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 25840603766799) (lf 3187075) (lf 1107994367903711258) (lf 25840603766799)) (node (lf 32439284441139) (lf 8043744265628499492880) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 9371927891819419615318) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672183) (lf 738665108229881864) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 116560313385106) (lf 981874339434151964) (lf 9076897052742051069988) (lf 116560313385106)) (node (lf 1531963) (lf 8043618171436002656284) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 891801246435426318) (lf 5973401685) (lf 5973401685)) (node (lf 140754468896956) (lf 738667308058443788) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 103364831715468) (lf 963869287243235380) (lf 945864780647383110) (lf 103364831715468)) (node (lf 1056825) (lf 8043744273325080887326) (lf 1056825) (lf 1056825)) (node (lf 778329) (lf 90170758316068) (lf 778329) (lf 778329)) (node (lf 3522841) (lf 8781388847497343172622) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261243017) (lf 3195219) (lf 9002920917566147346454) (lf 110512261243017)) (node (lf 97318390243469) (lf 7526974222785304559632) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285802504204) (lf 8855401025763917086774) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8855513644349823500462) (lf 1157559258746617938) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 927828394321764490) (lf 3441023) (lf 137447141638170) (lf 927828394321764490)) (node (lf 16443187381) (lf 7600842268271616311320) (lf 16443187381) (lf 16443187381)) (node (lf 1089990970954121427) (lf 1157502079175065608) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440393785) (lf 1107960283042988040) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84023517546408279781031942) (lf 981874339568369694) (lf 111057922768934) (lf 84023517546408279781031942)) (node (lf 4094124085) (lf 6862945487022662680606) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 88520752578582) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118554302) (lf 909804095509250060) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 87971601760398) (lf 900822190994817082) (lf 9076743951245441122378) (lf 87971601760398)) (node (lf 2105521) (lf 8043564137036567134252) (lf 2105521) (lf 2105521)) (node (lf 1990887) (lf 1125990077601628196) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 1107963581577969678) (lf 3522847) (lf 3522847)))) (node (node (node (lf 614411) (lf 3539291) (lf 90162503909402) (lf 614411)) (node (lf 7449468943) (lf 9150296708473952649232) (lf 7449468943) (lf 7449468943)) (node (lf 100949364644900102929465358) (lf 8043744288718243676218) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846348531) (lf 1157562559697469558) (lf 16846348531) (lf 16846348531))) (node (node (lf 97316511015053) (lf 954852740864573456) (lf 891802890870865956) (lf 97316511015053)) (node (lf 65424633159703) (lf 7379409283991684235292) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449557) (lf 1157562552315494408) (lf 16443449557) (lf 16443449557)) (node (lf 68727731871803) (lf 9076707886164538376200) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210760) (lf 1116985077504344104) (lf 1108019656671526950) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 9297942726354516951070) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 1098966829831716886) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 1071933684510982156) (lf 3260675) (lf 3260675))) (node (node (lf 24741763391493) (lf 1144024267454660680) (lf 9076897078030818508882) (lf 24741763391493)) (node (lf 118211393167559) (lf 8855364991469339918380) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081609) (lf 141303753916454) (lf 16712081609) (lf 16712081609)) (node (lf 3326251) (lf 1071934784022609934) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 2483101701) (lf 3506491) (lf 7305649325995941199894) (lf 2483101701)) (node (lf 26940786663461) (lf 1117010366271782998) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270217) (lf 8043708253324154880046) (lf 14564270217) (lf 14564270217)) (node (lf 7315497005) (lf 141300532609094) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293082253) (lf 3506545) (lf 111055640870938) (lf 95118293082253)) (node (lf 7583703081) (lf 7527109330774125920272) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 9372026965513663807564) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004367540) (lf 7305586267904576503816) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1728659) (lf 1144003925751349272) (lf 9224281854147646013476) (lf 1728659)) (node (lf 8120639529) (lf 8855220867485170778140) (lf 8120639529) (lf 8120639529)) (node (lf 119311441649815) (lf 1157562552583929868) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019261) (lf 9002686724887965515788) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50031738707979) (lf 927837191689322542) (lf 130849266565170) (lf 50031738707979)) (node (lf 12819292319) (lf 9371783745845017919518) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 10805411866) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 945833992576516110) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271621) (lf 3539273) (lf 891795194289471510) (lf 13745036271621)) (node (lf 163831125213194) (lf 6420151563962208682000) (lf 163831125213194) (lf 163831125213194)) (node (lf 120410416439435) (lf 9371864822732938641460) (lf 120410416439435) (lf 120410416439435)) (node (lf 140203907735759) (lf 1071967772794011722) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43433863536651) (lf 3309947) (lf 1071967769371164698) (lf 43433863536651)) (node (lf 1378133375302656018) (lf 9372080975723843518480) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 14027399313) (lf 9298239996915272777818) (lf 14027399313) (lf 14027399313)) (node (lf 140204310323415) (lf 738665112927502344) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 17044108140563) (lf 1144003926019784732) (lf 111055640870950) (lf 17044108140563)) (node (lf 3959840795) (lf 9371783744745506291740) (lf 3959840795) (lf 3959840795)) (node (lf 5973385289) (lf 945844441963970574) (lf 5973385289) (lf 5973385289)) (node (lf 69826975227999) (lf 738667311950757900) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 52228882915351) (lf 1144013272338382900) (lf 9224317901636362715206) (lf 52228882915351)) (node (lf 1564857) (lf 9371927861033094037534) (lf 1564857) (lf 1564857)) (node (lf 761945) (lf 891802890870751265) (lf 761945) (lf 761945)) (node (lf 3326235) (lf 78068681326606) (lf 3326235) (lf 3326235)))) (node (node (node (lf 109962438312073) (lf 3342675) (lf 8781596017478249103382) (lf 109962438312073)) (node (lf 96768634421388) (lf 8043483056850111528976) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027432077) (lf 9298276005921082507318) (lf 14027432077) (lf 14027432077)) (node (lf 1974385) (lf 141303216980076) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 734170311808974864) (lf 1108019656671526938) (lf 1187857)) (node (lf 16443154597) (lf 8043618169236979400728) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970954113170) (lf 141296371187720) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130805) (lf 945830694041829384) (lf 16712130805) (lf 16712130805))) (node (node (lf 100615985504407) (lf 1144003926154002462) (lf 115455969345574) (lf 100615985504407)) (node (lf 4094074925) (lf 7527046288075924013086) (lf 4094074925) (lf 4094074925)) (node (lf 9150562459341049888920) (lf 141297310810134) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056893) (lf 1107962482066341900) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 963872585778118714) (lf 1126010965705195594) (lf 1318945)) (node (lf 14228750536) (lf 9371765739143089799212) (lf 14228750536) (lf 14228750536)) (node (lf 1990819) (lf 108862456250406) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 9002902898769591320590) (lf 3260711) (lf 3260711)))) (node (node (node (lf 111060205011083) (lf 3440993) (lf 945846087204503578) (lf 111060205011083)) (node (lf 131404458745999) (lf 6420241635954756255760) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 9150566947541339553850) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389599349) (lf 7748263089678137262088) (lf 8389599349) (lf 8389599349))) (node (node (lf 114910844559503) (lf 1116982327450206224) (lf 1071946878650040356) (lf 114910844559503)) (node (lf 135802505322647) (lf 7895918118056491204636) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254343) (lf 1157507577001721868) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204713140467) (lf 9076743914961557405704) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 14563877015) (lf 819749701120606252) (lf 108858899480626) (lf 14563877015)) (node (lf 1564735) (lf 8043591150937750011934) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 1107967980363235350) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 9076870017950147264524) (lf 3326211) (lf 3326211))) (node (node (lf 2751766533) (lf 1080976071694614604) (lf 1126034055449444460) (lf 2751766533)) (node (lf 126458200178887) (lf 6862999539014284247086) (lf 126458200178887) (lf 126458200178887)) (node (lf 136355549855944) (lf 111061479538738) (lf 136355549855944) (lf 136355549855944)) (node (lf 3359023) (lf 9076870019049658892302) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 82465922433046) (lf 90117)) (node (lf 99517413531813) (lf 981897979403911246) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 9150404811357684154414) (lf 14027399367) (lf 14027399367)) (node (lf 16846282987) (lf 141303216980018) (lf 16846282987) (lf 16846282987))) (node (node (lf 42334217707533) (lf 3178861) (lf 1125990074983677978) (lf 42334217707533)) (node (lf 1071961176731410574) (lf 8043555114444149587984) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 113813078204559) (lf 9372026955618059157562) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566517) (lf 639585916427550728) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252850316) (lf 774708756306296856) (lf 7748524313849688014884) (lf 7674638256168252850316)) (node (lf 1107989974287310998) (lf 9371657643955939688476) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003799) (lf 141296639721484) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067163835) (lf 639588114645499916) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 17044376608787) (lf 963864889196724268) (lf 945866977925742642) (lf 17044376608787)) (node (lf 4228309039) (lf 9297978755151535980574) (lf 4228309039) (lf 4228309039)) (node (lf 16779010250) (lf 10804838426) (lf 16779010250) (lf 16779010250)) (node (lf 3482023) (lf 7305586271203111387150) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 9076536757075279380502) (lf 2617319431)) (node (lf 11879653541) (lf 1135026963804553306) (lf 11879653541) (lf 11879653541)) (node (lf 50033081294923) (lf 9150548926545760272430) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 1157559257941311558) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918820095555379338) (lf 3375481) (lf 135247849472026) (lf 918820095555379338)) (node (lf 16174686383) (lf 7600977371862391160848) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 9298140911126400680014) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 738665108095582216) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295670931) (lf 810737553593761820) (lf 9224317882944665042980) (lf 14295670931)) (node (lf 16711622839) (lf 8043600157037493141532) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 141296773840910) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658288700) (lf 891789696731136012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 1108016358136594482) (lf 1286173)) (node (lf 9371806279240076607646) (lf 7896134291938117009438) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054863) (lf 141303619682330) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 1125977980355690510) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 1098960780235522070) (lf 22541666230281)) (node (lf 4094009381) (lf 7895891089861657165840) (lf 4094009381) (lf 4094009381)) (node (lf 1053962173398212746) (lf 8855274924974350483510) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407411798191) (lf 1157560357721391178) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 96217938927759) (lf 3441021) (lf 1071972167417741338) (lf 96217938927759)) (node (lf 64325524299827) (lf 6862900447727854010392) (lf 64325524299827) (lf 64325524299827)) (node (lf 1522266157846528083) (lf 9372081032898448162936) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372063017957968363702) (lf 74770146443272) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 30238650327059) (lf 819744752982736926) (lf 135247849472038) (lf 30238650327059)) (node (lf 12752224443) (lf 8043744272225569259548) (lf 12752224443) (lf 12752224443)) (node (lf 8120901657) (lf 1157555955648282638) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711701987074490430) (lf 76969169698828) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52231030431767) (lf 954863187500105782) (lf 9003083073541012045894) (lf 52231030431767)) (node (lf 1548465) (lf 9372080983420424912926) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 945846092506480676) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 1098956382188912654) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106507) (lf 3408215) (lf 1107967979624955926) (lf 106507)) (node (lf 3288719399) (lf 6420178585559972954128) (lf 3288719399) (lf 3288719399)) (node (lf 52232104534087) (lf 8855355991966666555450) (lf 52232104534087) (lf 52232104534087)) (node (lf 13577380161132188794928) (lf 141304022384748) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 44531361898505) (lf 783715955024183312) (lf 909817289648685092) (lf 44531361898505)) (node (lf 65424767508519) (lf 9372080980121890029592) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368595) (lf 891801246032773128) (lf 14564368595) (lf 14564368595)) (node (lf 16712114361) (lf 7453376393276635529224) (lf 16712114361) (lf 16712114361))) (node (node (lf 963857191877664914) (lf 837761900606865448) (lf 130849266565158) (lf 963857191877664914)) (node (lf 8389107741) (lf 9371720695450234617886) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 909815645481811990) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105593) (lf 7748542315054057996300) (lf 2105593) (lf 2105593))) (node (node (lf 1319071) (lf 1144016570873266234) (lf 9224480033421971603530) (lf 1319071)) (node (lf 47834058006599) (lf 9297996777246626889772) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958119) (lf 141301337702438) (lf 1958119) (lf 1958119)) (node (lf 3506473) (lf 9002920913168100835342) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 82470620053526) (lf 155659)) (node (lf 30239724216359) (lf 1144027565989544014) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 8043618181331607306286) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 135250735710258) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017453136196747268) (lf 3309935) (lf 115454224154650) (lf 81000834017453136196747268)) (node (lf 3288719401) (lf 6862972500923845558288) (lf 3288719401) (lf 3288719401)) (node (lf 936862535504150670) (lf 9371864833728054919240) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139104664576181) (lf 639585921125171208) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1812127763) (lf 837759151089598488) (lf 9076689887159191650340) (lf 1812127763)) (node (lf 3825655849) (lf 8043555121041219354652) (lf 3825655849) (lf 3825655849)) (node (lf 103366625961301253300994070) (lf 1157536164304470028) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372081034555501134010) (lf 7305550241306580729868) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 50031738724379) (lf 1135001675037114412) (lf 1107996566926999602) (lf 50031738724379)) (node (lf 8523341871) (lf 7600896314765679738910) (lf 8523341871) (lf 8523341871)) (node (lf 8389369947) (lf 108862456250394) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 9076473702282449567758) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 909809593067290646) (lf 4764852231)) (node (lf 12416524425) (lf 1144046257687216240) (lf 12416524425) (lf 12416524425)) (node (lf 120410416455883) (lf 9371927869829187059758) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648379043718479918) (lf 1157560357452955718) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1171471) (lf 3473785) (lf 108858899480602) (lf 1171471)) (node (lf 11879653521) (lf 8043708236831480463376) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 9372081009808703979598) (lf 14027448521) (lf 14027448521)) (node (lf 1684412239320891446) (lf 74774038659080) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14295670941) (lf 918823944650850332) (lf 1125990074984267812) (lf 14295670941)) (node (lf 12416524441) (lf 7600896313666168111132) (lf 12416524441) (lf 12416524441)) (node (lf 1108004270018969750) (lf 88520215805966) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140754468946164) (lf 1107962482066145292) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 85837127663781805736280076) (lf 900818892459933748) (lf 909835983628353606) (lf 85837127663781805736280076)) (node (lf 499769) (lf 9298086841542593069086) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 137449758998554) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 7453223274187839537166) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001391241) (lf 3359055) (lf 9076689879462610255894) (lf 92919001391241)) (node (lf 7315234829) (lf 6420169578360718196752) (lf 7315234829) (lf 7315234829)) (node (lf 51132458688525) (lf 7896134305132256542774) (lf 51132458688525) (lf 51132458688525)) (node (lf 140203773255855) (lf 1071972170840522834) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198697611) (lf 3359103) (lf 130849266565146) (lf 113811198697611)) (node (lf 11363716799950966136868) (lf 8855148807692109463576) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522266157846519826) (lf 141303619682337) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 9372058511608756486326) (lf 74774038757384) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447049751) (lf 927831144039825438) (lf 1098987168514752550) (lf 47832447049751)) (node (lf 16778756283) (lf 9298140883638609985564) (lf 16778756283) (lf 16778756283)) (node (lf 14564384921) (lf 1157560353694859278) (lf 14564384921) (lf 14564384921)) (node (lf 140204310388927) (lf 1098955282677284876) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 86441664369572614550765582) (lf 1116992774085738550) (lf 945866979670638666) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 6862972516317008347180) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 1157555957124677668) (lf 1712289) (lf 1712289)) (node (lf 3440927) (lf 78072573739022) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033287691) (lf 3359067) (lf 9076897045045469675542) (lf 5033287691)) (node (lf 3154436111) (lf 7895918111459421437968) (lf 3154436111) (lf 3154436111)) (node (lf 61028197556239) (lf 9298086856935755857978) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577896691) (lf 1157560360539963508) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072136) (lf 900809545336029200) (lf 1098968476816818212) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 6641539521041959993372) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416787) (lf 1157559253780561928) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 7748542312855034740744) (lf 2056315) (lf 2056315))) (node (node (lf 1253401) (lf 963862690173468712) (lf 1099009158747635750) (lf 1253401)) (node (lf 16980091067) (lf 8043564129339985739806) (lf 16980091067) (lf 16980091067)) (node (lf 52232909840411) (lf 141297311383574) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 8781596011980690964492) (lf 3219847) (lf 3219847))) (node (node (lf 1351843) (lf 1080973872671359048) (lf 1126015363751706706) (lf 1351843)) (node (lf 1468216364308684806) (lf 8855355984270085161004) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16040911047) (lf 141303216980006) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 9002956941965119864846) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 1125982378402201622) (lf 1335443)) (node (lf 1324087979945549830) (lf 1144030864524427348) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1712329) (lf 9371783754641110941742) (lf 1712329) (lf 1712329)) (node (lf 62129722466349) (lf 1157536168196784198) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049483) (lf 3441009) (lf 135247849373722) (lf 95118293049483)) (node (lf 3288702993) (lf 6863008529720864587792) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 9298086866831360507980) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 6051207670890045292552) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5570256915) (lf 963859940656201752) (lf 8781559996377811468324) (lf 5570256915)) (node (lf 3825639449) (lf 7527055294175667142684) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 1157555955514064908) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372076526007534436538) (lf 9076437672385918910476) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 50029859659787) (lf 837765199141748782) (lf 1098993765584617522) (lf 50029859659787)) (node (lf 12819325087) (lf 8855274911780210950174) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 141300800765978) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 78068681228302) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3342663) (lf 1098960780235423766) (lf 1122313)) (node (lf 1342104577880981514) (lf 5756068777307456864272) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 120410282221707) (lf 9372080992216517935150) (lf 120410282221707) (lf 120410282221707)) (node (lf 140203907735787) (lf 1157540566511796298) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43432789811215) (lf 3219847) (lf 1126008766681628698) (lf 43432789811215)) (node (lf 30240126951443) (lf 8855419019271705673744) (lf 30240126951443) (lf 30240126951443)) (node (lf 16174948557) (lf 9150666042126304673878) (lf 16174948557) (lf 16174948557)) (node (lf 136905775308983) (lf 738665109035188232) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 116560313417874) (lf 1080953531236483100) (lf 9224471005331995918372) (lf 116560313417874)) (node (lf 4094124083) (lf 8855274910680699322396) (lf 4094124083) (lf 4094124083)) (node (lf 5973401673) (lf 1157533965415399438) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 7305649320498383061004) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 981883685752750132) (lf 8781596043866528170054) (lf 1302559)) (node (lf 401441) (lf 8855419026968287068190) (lf 401441) (lf 401441)) (node (lf 778321) (lf 141298250334244) (lf 778321) (lf 778321)) (node (lf 3244315) (lf 9002749776382260445198) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92369178460297) (lf 3227987) (lf 9076707893861119770646) (lf 92369178460297)) (node (lf 103915460010125) (lf 7600761199080276983824) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432139) (lf 9298122883533751631926) (lf 14027432139) (lf 14027432139)) (node (lf 9372026984762365821102) (lf 1108000967859552338) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 927837190414786698) (lf 3473791) (lf 1099009158747635738) (lf 927837190414786698)) (node (lf 12685058213) (lf 6863008534118911098904) (lf 12685058213) (lf 12685058213)) (node (lf 981902380739747986) (lf 725162012505718792) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 113643749955258445950812216) (lf 1125974681820905480) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87421443301523) (lf 1080953531370700830) (lf 1071967769371164710) (lf 87421443301523)) (node (lf 4094124077) (lf 8043537107742221467678) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 738678859641421846) (lf 16711885001) (lf 16711885001)) (node (lf 1153061708850118846) (lf 945832893065084940) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 104464343359638) (lf 918836589504331834) (lf 1071967769371443274) (lf 104464343359638)) (node (lf 2105505) (lf 8855220876281263800364) (lf 2105505) (lf 2105505)) (node (lf 1892515) (lf 1157562554194542628) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 7748524301755060109326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 90163309215770) (lf 9597722763)) (node (lf 61026049777679) (lf 9297870661063897497616) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 9298122885732774887482) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 630578716367486984) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059469) (lf 963859940119330832) (lf 909817289648783396) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 7526983236581629083676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2007253) (lf 725157614727577612) (lf 2007253) (lf 2007253)) (node (lf 69827243499579) (lf 945830695786921992) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10330573028833030774792) (lf 1144006675268616232) (lf 1126034055449444390) (lf 10330573028833030774792)) (node (lf 12684992669) (lf 9371729702649489375262) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 1157559254720086038) (lf 67626072694811) (lf 67626072694811)) (node (lf 3285391) (lf 1098955282677858316) (lf 3285391) (lf 3285391))) (node (node (lf 3020234789) (lf 927853684363739212) (lf 9224471030620763357266) (lf 3020234789)) (node (lf 117661570236615) (lf 9298140892434703007788) (lf 117661570236615) (lf 117661570236615)) (node (lf 16712081577) (lf 137449758998566) (lf 16712081577) (lf 16712081577)) (node (lf 3391789) (lf 1098956382189486094) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 2483134469) (lf 3350935) (lf 7748371183765775745046) (lf 2483134469)) (node (lf 22542605918217) (lf 1135024764781297750) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646729) (lf 8855364992568851546158) (lf 1646729) (lf 1646729)) (node (lf 68726792233005) (lf 1071965573770756166) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479126669) (lf 3539313) (lf 115454224252954) (lf 112710479126669)) (node (lf 7583703057) (lf 7600896307069098344464) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 9372062994310682837068) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513849524) (lf 7453160220494521352200) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14161207443) (lf 734173611149213724) (lf 945846088949710884) (lf 14161207443)) (node (lf 8120639513) (lf 9371729701549977747484) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415255) (lf 725162012908371982) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329366109) (lf 9076473701182937939980) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85231410240267290920763402) (lf 963865988708352046) (lf 134148204101682) (lf 85231410240267290920763402)) (node (lf 17114325175) (lf 8043681222930297585694) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 17247862810) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 78072573542414) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541129293829) (lf 3195211) (lf 909809593067388950) (lf 22541129293829)) (node (lf 163831125229578) (lf 6715299469142098378768) (lf 163831125229578) (lf 163831125229578)) (node (lf 129206509461643) (lf 9372026952319524274228) (lf 129206509461643) (lf 129206509461643)) (node (lf 140203907735727) (lf 1157555959674814538) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 25840603750407) (lf 3342715) (lf 1098989367538040858) (lf 25840603750407)) (node (lf 1378133375436873746) (lf 5829873772398985314328) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16174948497) (lf 9372026973210245202010) (lf 16174948497) (lf 16174948497)) (node (lf 140204310323383) (lf 8781388844198808289288) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 17044108140551) (lf 756694358199435294) (lf 115454224252966) (lf 17044108140551)) (node (lf 8254873651) (lf 8043681221830785957916) (lf 8254873651) (lf 8254873651)) (node (lf 8120901717) (lf 88520216379406) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634747998) (lf 8781388846397831544844) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 34636696870927) (lf 837769597188259894) (lf 1071965570348187718) (lf 34636696870927)) (node (lf 1564849) (lf 9150666011339979096094) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 891802896977936420) (lf 1056857) (lf 1056857)) (node (lf 3375389) (lf 891790796242862094) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294652559497) (lf 3375445) (lf 9002956946363166375958) (lf 900812294652559497)) (node (lf 103365905588364) (lf 8855139796094808195088) (lf 103365905588364) (lf 103365905588364)) (node (lf 114362968260748) (lf 9372062982216054931510) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856946257) (lf 141303619682412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9346855575561) (lf 734172510832263184) (lf 1126034055449444378) (lf 9346855575561)) (node (lf 1098981675520925860) (lf 9371864807339775852568) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1744981) (lf 738678858701897736) (lf 1744981) (lf 1744981)) (node (lf 136905775554777) (lf 74774038855688) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118208171548823) (lf 774711505823563816) (lf 1071972167417741350) (lf 118208171548823)) (node (lf 4094074909) (lf 7895981169550786134046) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 88520752775190) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 1125976880844259340) (lf 1056889) (lf 1056889))) (node (node (lf 270367) (lf 981886984287633466) (lf 9003083075740035301450) (lf 270367)) (node (lf 1671368) (lf 7527109346167288709164) (lf 1671368) (lf 1671368)) (node (lf 133056612319394) (lf 141300532297766) (lf 133056612319394) (lf 133056612319394)) (node (lf 3309863) (lf 9076689875064563744782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155085) (lf 3473761) (lf 90167201529882) (lf 1155085)) (node (lf 104465417232526) (lf 6862963493724590800912) (lf 104465417232526) (lf 104465417232526)) (node (lf 131405666967751) (lf 9298140900131284402234) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867093) (lf 630578721870413832) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697043081) (lf 1134996725959720976) (lf 1098968476816916516) (lf 114908697043081)) (node (lf 104465954168982) (lf 8043492070646436053020) (lf 104465954168982) (lf 104465954168982)) (node (lf 48934106488855) (lf 88520081489932) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204713140459) (lf 1098953083654602760) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 119307280507017) (lf 837764099630121004) (lf 1071965570347876402) (lf 119307280507017)) (node (lf 4228341815) (lf 6863008537417445982238) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 1157560354231730198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 675618011176157198) (lf 3350935) (lf 3350935))) (node (node (lf 3557138469) (lf 1117004868713644108) (lf 9076897093423981297774) (lf 3557138469)) (node (lf 1646665) (lf 6863008546213539004462) (lf 1646665) (lf 1646665)) (node (lf 136355549855912) (lf 141300800766002) (lf 136355549855912) (lf 136355549855912)) (node (lf 3457327) (lf 9224443971639603740686) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 82466727739414) (lf 155653)) (node (lf 94569275629730) (lf 1080977171206242382) (lf 94569275629730) (lf 94569275629730)) (node (lf 14564270279) (lf 9371765740242601426990) (lf 14564270279) (lf 14564270279)) (node (lf 16040943819) (lf 134151224066098) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143932933) (lf 3211631) (lf 3355754522) (lf 42333143932933)) (node (lf 130854635823246) (lf 9297933711458680799248) (lf 130854635823246) (lf 130854635823246)) (node (lf 131405532717199) (lf 9298276008120105762874) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329169461) (lf 639585917232857096) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252850312) (lf 783715955561054232) (lf 891802893421166628) (lf 7674638256168252850312)) (node (lf 135252682399894) (lf 6862945485923151052828) (lf 135252682399894) (lf 135252682399894)) (node (lf 65427317907527) (lf 88520081686540) (lf 65427317907527) (lf 65427317907527)) (node (lf 139105067032763) (lf 6051171644292049518604) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 32437673631771) (lf 981879287706239020) (lf 111057922768946) (lf 32437673631771)) (node (lf 4228309023) (lf 9371765731446508404766) (lf 4228309023) (lf 4228309023)) (node (lf 137453652033738) (lf 17247289370) (lf 137453652033738) (lf 137453652033738)) (node (lf 3514795) (lf 7453160223793056235534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 9224110709665224228886) (lf 4764803079)) (node (lf 12416524453) (lf 1144034163059310682) (lf 12416524453) (lf 12416524453)) (node (lf 1486230763086635018) (lf 9371909855430677545006) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 62129856700463) (lf 1107994367903711265) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828891648401546) (lf 3408249) (lf 137447141163034) (lf 918828891648401546)) (node (lf 11879686313) (lf 8043699229632225706000) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 9371927887421373104206) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 74769341038600) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147990681) (lf 819744752848519196) (lf 1071946878650515492) (lf 12147990681)) (node (lf 12416622761) (lf 9371765730346996776988) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 738678859104550926) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852675792889672121417788) (lf 945832893064888332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025421) (lf 1144009973803499566) (lf 1108019656671526962) (lf 33537051025421)) (node (lf 516153) (lf 8043708244528061857822) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 135250735710234) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 738668406764765198) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40133852274697) (lf 3391821) (lf 1107967979624480790) (lf 40133852274697)) (node (lf 3020201997) (lf 8043465042451602014224) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 9297996782744185028662) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 1157562556744679498) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113810124972175) (lf 3473789) (lf 1098993765584617498) (lf 113810124972175)) (node (lf 64324987412517) (lf 7600770210677578252312) (lf 64324987412517) (lf 64324987412517)) (node (lf 12470404365078758055954) (lf 88520216551438) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 9372063017957968232630) (lf 891787497707978760) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47830836371475) (lf 837759151492251678) (lf 945864778902454310) (lf 47830836371475)) (node (lf 137451705696443) (lf 9298122869240100470812) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384981) (lf 1098966829294845966) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889967) (lf 891789696731234316) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 52231030431759) (lf 963870386754863158) (lf 9076870049835984470086) (lf 52231030431759)) (node (lf 1548449) (lf 9371765736944066543656) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 945846090358997028) (lf 2105561) (lf 2105561)) (node (lf 3522845) (lf 891790796242960398) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033271307) (lf 3424599) (lf 9003083047152732979222) (lf 5033271307)) (node (lf 3288719375) (lf 6862900443329807499280) (lf 3288719375) (lf 3288719375)) (node (lf 61028197556295) (lf 9298077849736501100602) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194321) (lf 1157559260625666158) (lf 16175194321) (lf 16175194321))) (node (node (lf 44533509398537) (lf 810737552788455440) (lf 945846087204519972) (lf 44533509398537)) (node (lf 65424767508503) (lf 6198817663272125448220) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368595) (lf 909815644542287880) (lf 14564368595) (lf 14564368595)) (node (lf 136905641107641) (lf 7748524298456525225992) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 963870386017198226) (lf 900812295390167080) (lf 134148204101670) (lf 963870386017198226)) (node (lf 12685107381) (lf 6715398556030482104350) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 1157536164975558678) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105585) (lf 909804097791148044) (lf 2105585) (lf 2105585))) (node (node (lf 1319069) (lf 927851485340483656) (lf 1071972167417954386) (lf 1319069)) (node (lf 47834057990151) (lf 9371783753541599313964) (lf 47834057990151) (lf 47834057990151)) (node (lf 2023655) (lf 17247862822) (lf 2023655) (lf 2023655)) (node (lf 3522857) (lf 9224281842053018107918) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1161938600137375748) (lf 3359031) (lf 1071939182068449302) (lf 1161938600137375748)) (node (lf 10846928735012546469894) (lf 963886879429279828) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912455614601) (lf 8855274920576303972398) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194605) (lf 141303753916466) (lf 7584194605) (lf 7584194605))) (node (node (lf 86321394720907) (lf 3342703) (lf 7248068634) (lf 86321394720907)) (node (lf 3288719377) (lf 7527055287578597376016) (lf 3288719377) (lf 3288719377)) (node (lf 1071971074416656526) (lf 9372026963314640552008) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104933028053) (lf 9002650693891923230728) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422740499) (lf 900809545872900120) (lf 9224263839749136498724) (lf 3422740499)) (node (lf 3825655833) (lf 9297933718055750565916) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 945844441829752844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372081034555501002938) (lf 639588120148426764) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 32437673615379) (lf 1144008874291871788) (lf 1126010965704917042) (lf 32437673615379)) (node (lf 8523341855) (lf 7822257243650597011486) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 108860308766746) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 9224047654872394416142) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3227975) (lf 945838390623125526) (lf 2617434119)) (node (lf 828759099802157192) (lf 1135043456478969976) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 129206509478091) (lf 9298239972726016966702) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503584177088541343790) (lf 1126008769299300422) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 17043571204103) (lf 3506553) (lf 1071965570347876378) (lf 17043571204103)) (node (lf 16174686377) (lf 8855364976076177129488) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 9372026969911710318676) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537855774774) (lf 1107960283042889736) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 98966516727954) (lf 927831143905607708) (lf 9003083054849314373668) (lf 98966516727954)) (node (lf 16711622825) (lf 7822257242551085383708) (lf 16711622825) (lf 16711622825)) (node (lf 1108003719927611542) (lf 141296773939214) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606975676) (lf 1125976880844062732) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10478164998020239958028) (lf 927840490224205876) (lf 9002920943954426413126) (lf 10478164998020239958028)) (node (lf 499761) (lf 9371873817837565493278) (lf 499761) (lf 499761)) (node (lf 8523603999) (lf 137447611514906) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 7748371179367729233934) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187435657) (lf 3457359) (lf 7748542320551616135190) (lf 110511187435657)) (node (lf 59926403915789) (lf 6715317483540607893520) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 9150512902146787754038) (lf 59928551710733) (lf 59928551710733)) (node (lf 9372026984762366017742) (lf 1157555960211685458) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113811198828687) (lf 3383707) (lf 134148204101658) (lf 113811198828687)) (node (lf 12416622757) (lf 9297870665461944008728) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 137449759055994) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 1071931485487153160) (lf 2039929) (lf 2039929))) (node (node (lf 84023517438318590189256710) (lf 954852741804097566) (lf 1107994367903711270) (lf 84023517438318590189256710)) (node (lf 16778772667) (lf 9371927859933582409756) (lf 16778772667) (lf 16778772667)) (node (lf 14564368585) (lf 1125988427059118094) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118619886) (lf 1107962482066243596) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 105014031999119) (lf 1135007172595253302) (lf 8781596046065551425610) (lf 105014031999119)) (node (lf 2105529) (lf 7527055302971760164908) (lf 2105529) (lf 2105529)) (node (lf 140751985574048) (lf 1098968479837356068) (lf 140751985574048) (lf 140751985574048)) (node (lf 3473695) (lf 1071934784022134798) (lf 3473695) (lf 3473695)))) (node (node (node (lf 221195) (lf 3391835) (lf 9224470997635414523926) (lf 221195)) (node (lf 7449468967) (lf 8043492064049366286352) (lf 7449468967) (lf 7449468967)) (node (lf 61028197523471) (lf 9371873833230728282170) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846332147) (lf 1157562559563251828) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849055752) (lf 918823943845543952) (lf 1107975676205776932) (lf 82209907429036952849055752)) (node (lf 65424633258007) (lf 6715326497336932417564) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443449557) (lf 1107974028146950152) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979483) (lf 909801898767892488) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 48929945346057) (lf 981877088682983464) (lf 1108016358136594470) (lf 48929945346057)) (node (lf 12685058221) (lf 8855220868584682405918) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195803) (lf 1071945232067444758) (lf 67626341195803) (lf 67626341195803)) (node (lf 3227907) (lf 9002956940865608237068) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 1117002669690388552) (lf 9003083080138081812562) (lf 1351717)) (node (lf 1468220762355195910) (lf 9298077842039919706156) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577781959) (lf 141303619682342) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 9076743918260092289038) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 10872832138) (lf 3359035) (lf 738672804811276310) (lf 10872832138)) (node (lf 1324087980348203014) (lf 981902377450422358) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14027399305) (lf 9298077843139431333934) (lf 14027399305) (lf 14027399305)) (node (lf 8389501005) (lf 945864784204152902) (lf 8389501005) (lf 8389501005))) (node (node (lf 112710479093899) (lf 3457393) (lf 137447141064730) (lf 112710479093899)) (node (lf 7583703085) (lf 7896026197850478526480) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 9371900864724097204300) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982863572) (lf 675614713446580232) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5570453523) (lf 981874339165716504) (lf 9002920925262728740900) (lf 5570453523)) (node (lf 8120639541) (lf 7600842270470639566876) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 1157559254048997388) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 6051207673089068548108) (lf 2072701) (lf 2072701))) (node (node (lf 50031738740763) (lf 900815593925050414) (lf 1108000964973576242) (lf 50031738740763)) (node (lf 17114325179) (lf 9150422816960100646942) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 115459526115354) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 891790796242763790) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 1107967979624382486) (lf 13745036271623)) (node (lf 163831125229612) (lf 5829855753602429288464) (lf 163831125229612) (lf 163831125229612)) (node (lf 129206375243915) (lf 9371765743541136310324) (lf 129206375243915) (lf 129206375243915)) (node (lf 132507192090799) (lf 141300801044554) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43433863553039) (lf 3244411) (lf 945866977925742618) (lf 43433863553039)) (node (lf 1378133375436881971) (lf 9371927853336512643088) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432081) (lf 9372026971011221946454) (lf 14027432081) (lf 14027432081)) (node (lf 140204310421719) (lf 7305649318299359805448) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 116560313417880) (lf 1116982328255512604) (lf 9224480012531250675748) (lf 116560313417880)) (node (lf 4228341811) (lf 9150422815860589019164) (lf 4228341811) (lf 4228341811)) (node (lf 8120901719) (lf 909815644944941070) (lf 8120901719) (lf 8120901719)) (node (lf 69827243729007) (lf 7453223273088327909388) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 17044242358287) (lf 1080962877555081268) (lf 9002956972751445442630) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 9150566932148176764958) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056863) (lf 90170758414372) (lf 1056863) (lf 1056863)) (node (lf 3277083) (lf 9076536752677232869390) (lf 3277083) (lf 3277083)))) (node (node (node (lf 109961364504713) (lf 3277139) (lf 9224281846451064619030) (lf 109961364504713)) (node (lf 846773498580074636) (lf 7822122127965194256400) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082829) (lf 9371909859828724056118) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762097385646) (lf 1157560358258262098) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 927837191354318991) (lf 3506559) (lf 1108016358136594458) (lf 927837191354318991)) (node (lf 134702859460773) (lf 7896026202248525037592) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089988771796639890) (lf 1157507576733286408) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13872528070710259286072) (lf 891787497708077064) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 100615582834835) (lf 1116982328389730334) (lf 1098989367538040870) (lf 100615582834835)) (node (lf 4094124061) (lf 6420241643651337650206) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 88520752676886) (lf 14564270233) (lf 14564270233)) (node (lf 2105473) (lf 76973062111244) (lf 2105473) (lf 2105473))) (node (node (lf 104464343359630) (lf 927843788759089210) (lf 1098989367538319434) (lf 104464343359630)) (node (lf 9445588753034933305504) (lf 9297942734051098345516) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990891) (lf 10804936742) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 891790798793261070) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 891802890870751258) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 9371657637358869921808) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 9371909862027747311674) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 630578717172793352) (lf 16846315731) (lf 16846315731))) (node (node (lf 97316511015049) (lf 981874338628845584) (lf 945846087204618276) (lf 97316511015049)) (node (lf 93696104730989123407757334) (lf 7600770212876601507868) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1157503178955145228) (lf 1761367) (lf 1761367)) (node (lf 1702428837122097210) (lf 8781596009781667708936) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10268893321) (lf 783720904101576748) (lf 909835981346619442) (lf 10268893321)) (node (lf 16980091053) (lf 6862999530218191224862) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 1107967979624341526) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293443) (lf 1107962482066817036) (lf 3293443) (lf 3293443))) (node (node (lf 29139809902597) (lf 963882481382768716) (lf 9224480037820018114642) (lf 29139809902597)) (node (lf 126457663258823) (lf 9372026947921477763116) (lf 126457663258823) (lf 126457663258823)) (node (lf 16174882985) (lf 141304022384678) (lf 16174882985) (lf 16174882985)) (node (lf 3506477) (lf 1107963581578444814) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1170955695131000837) (lf 3375425) (lf 738672809508896790) (lf 1170955695131000837)) (node (lf 10920724719606218145828) (lf 1144031964036055126) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399305) (lf 9150512897748741242926) (lf 14027399305) (lf 14027399305)) (node (lf 13429788193594314162220) (lf 1157555959406379078) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 112711552868493) (lf 3211639) (lf 7248166938) (lf 112711552868493)) (node (lf 11879702701) (lf 8043618164838932889616) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9372081008709192351820) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982617780) (lf 8781325793804024987656) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10537345171) (lf 756694358065217564) (lf 8781596025174830497828) (lf 10537345171)) (node (lf 12416639157) (lf 8043591149838238384156) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 1157507577135939598) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 738667307118837772) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85232590831888008332066826) (lf 981880387217866798) (lf 135247849947186) (lf 85232590831888008332066826)) (node (lf 12819226783) (lf 7600977379558972555294) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 130852689133594) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 1071934784021938190) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666164741) (lf 3244363) (lf 945838390623223830) (lf 22541666164741)) (node (lf 1417261) (lf 6862873421732043227152) (lf 1417261) (lf 1417261)) (node (lf 1053962173398221003) (lf 7600896327959819272246) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507191861423) (lf 1098989370558283850) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43433863667727) (lf 3375485) (lf 1107996566926999578) (lf 43433863667727)) (node (lf 1482805) (lf 6862891440528599253016) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 9298276025712291807322) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310192311) (lf 9002749773083725561864) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650343447) (lf 774708756708950046) (lf 7248166950) (lf 30238650343447)) (node (lf 67623924949019) (lf 9371864809538799108124) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 141296774512654) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634747966) (lf 9002749775282748817420) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52228882915343) (lf 900819991971561526) (lf 1098987168515063878) (lf 52228882915343)) (node (lf 1564833) (lf 9298239963929923944478) (lf 1564833) (lf 1564833)) (node (lf 729121) (lf 891802894830452772) (lf 729121) (lf 729121)) (node (lf 3391773) (lf 909805195020779534) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1138699) (lf 3391829) (lf 9076743922658138800150) (lf 1138699)) (node (lf 103365704188044) (lf 9297861653864642740240) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 62129856946225) (lf 135250735710316) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175854093) (lf 734173610343907344) (lf 1126035154961088538) (lf 26939175854093)) (node (lf 1499191) (lf 7896134288639582126104) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230546) (lf 88519813152776) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16712130777) (lf 1071931485487251464) (lf 16712130777) (lf 16712130777))) (node (node (lf 118209782161559) (lf 783718705078321192) (lf 1098993765584617510) (lf 118209782161559)) (node (lf 8389107765) (lf 8043555122140730982430) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278219) (lf 141297310908438) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056881) (lf 891789699281633292) (lf 1056881) (lf 1056881))) (node (node (lf 270365) (lf 1080966176089964602) (lf 9076870052035007725642) (lf 270365)) (node (lf 1736904) (lf 7600896322462261133356) (lf 1736904) (lf 1736904)) (node (lf 958573) (lf 111061479538726) (lf 958573) (lf 958573)) (node (lf 3326247) (lf 7748542316153569624078) (lf 3326247) (lf 3326247)))) (node (node (node (lf 15944059559941) (lf 3490145) (lf 1071946878649925658) (lf 15944059559941)) (node (lf 130854635831471) (lf 7527046280379342618640) (lf 130854635831471) (lf 130854635831471)) (node (lf 114912858267791) (lf 9371927876426256826426) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 9076428662987640897544) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114910844559497) (lf 1144003925214478352) (lf 1107975676205875236) (lf 114910844559497)) (node (lf 135252682408119) (lf 8855148809891132719132) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254295) (lf 141296639623180) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204713140443) (lf 1107960283043561480) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119309428007063) (lf 900814494413422636) (lf 1098987168514752562) (lf 119309428007063)) (node (lf 4228341807) (lf 7600878300367170224158) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 1125988427595989014) (lf 138003407855819) (lf 138003407855819)) (node (lf 3416479) (lf 6051207674188580175886) (lf 3416479) (lf 3416479))) (node (node (lf 3020201989) (lf 1135019267223158860) (lf 9224480053213180903534) (lf 3020201989)) (node (lf 12101460473106039095304) (lf 7600878309163263246382) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 131956832010408) (lf 115459526115378) (lf 131956832010408) (lf 131956832010408)) (node (lf 3522863) (lf 9076897040647423164430) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90119) (lf 3326259) (lf 909809593067192342) (lf 90119)) (node (lf 98967322140834) (lf 1117005968225271886) (lf 98967322140834) (lf 98967322140834)) (node (lf 1646791) (lf 7527109347266800336942) (lf 1646791) (lf 1646791)) (node (lf 16846250187) (lf 141303619682354) (lf 16846250187) (lf 16846250187))) (node (node (lf 42334217805837) (lf 3244399) (lf 108856349081626) (lf 42334217805837)) (node (lf 1450033) (lf 9371720687753653223440) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 9372062984415078187066) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852433461) (lf 7305550239107557474312) (lf 7852433461) (lf 7852433461))) (node (node (lf 7674638256168252833928) (lf 810737553325326360) (lf 8781541981979301953572) (lf 7674638256168252833928)) (node (lf 1515577) (lf 8043537106642709839900) (lf 1515577) (lf 1515577)) (node (lf 65427317907479) (lf 891801246301208588) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204578660539) (lf 639588115450806284) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 50029859676187) (lf 1080958479508570156) (lf 1071967769371164722) (lf 50029859676187)) (node (lf 8523341879) (lf 7379535385880762466334) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 10804936730) (lf 6241869909) (lf 6241869909)) (node (lf 3522821) (lf 7748308128972945932302) (lf 3522821) (lf 3522821)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 82466727837718) (lf 1543626759)) (node (lf 11342749833) (lf 1117024659922944112) (lf 11342749833) (lf 11342749833)) (node (lf 1486237360156401674) (lf 8855419035764380090414) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 69826438094895) (lf 1107994370789785670) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 918828892453707914) (lf 3424633) (lf 909835981346619418) (lf 918828892453707914)) (node (lf 11879686289) (lf 9298077826646756917264) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 9298239990318203011150) (lf 7583965201) (lf 7583965201)) (node (lf 69826975031351) (lf 74770146344968) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295474329) (lf 837759151358033948) (lf 1098968476817391652) (lf 14295474329)) (node (lf 12416622745) (lf 7379535384781250838556) (lf 12416622745) (lf 12416622745)) (node (lf 972895731106496662) (lf 738668412871671822) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852675792886373586534460) (lf 76973061914636) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237069837) (lf 819754099167117364) (lf 1126034055449444402) (lf 51129237069837)) (node (lf 516145) (lf 8855364983772758523934) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 141303753916442) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 738668407570071566) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3457357) (lf 7748524306153106620438) (lf 40134926016521)) (node (lf 7315234853) (lf 5829873768000938803216) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162635) (lf 9371846809433940754486) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203773452463) (lf 115459526328402) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113811198713999) (lf 3506557) (lf 1108000964973576218) (lf 113811198713999)) (node (lf 93091568025198314593337380) (lf 7895918115857467949080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1522263958689046546) (lf 10805583898) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 9150697582724241866934) (lf 909801896485896200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 47832446984211) (lf 900809546275553310) (lf 108858899480614) (lf 47832446984211)) (node (lf 137451705696443) (lf 8855419025868775440412) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 1157559254183215118) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889919) (lf 76973062012940) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 86441664369572614550798358) (lf 981884785264377910) (lf 9224471024023693590598) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 8043618178033072422952) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 1157540563961659428) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 909805195020877838) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1812062219) (lf 3473751) (lf 9076870023447705403414) (lf 1812062219)) (node (lf 7449485359) (lf 7526983229984559317008) (lf 7449485359) (lf 7449485359)) (node (lf 43435743043599) (lf 8043708259921224646714) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194289) (lf 1157560360137310318) (lf 16175194289) (lf 16175194289))) (node (node (lf 82208726765350394861289480) (lf 819744752043212816) (lf 90167201546276) (lf 82208726765350394861289480)) (node (lf 34638307680295) (lf 6346391615862070296604) (lf 34638307680295) (lf 34638307680295)) (node (lf 16443416787) (lf 945844441561317384) (lf 16443416787) (lf 16443416787)) (node (lf 16711884985) (lf 891787500258377736) (lf 16711884985) (lf 16711884985))) (node (node (lf 963870386419859607) (lf 918826693899681832) (lf 135247849947174) (lf 963870386419859607)) (node (lf 12685107373) (lf 6862972508620426952734) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 945844442500841494) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162371) (lf 9002920912068589207564) (lf 3162371) (lf 3162371))) (node (node (lf 1319065) (lf 963880282359513160) (lf 1098993765584830546) (lf 1319065)) (node (lf 1468220762757857351) (lf 7600977387255553949740) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892551) (lf 130849265991713) (lf 1892551) (lf 1892551)) (node (lf 3162411) (lf 945833994321805326) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1098960780235325462) (lf 1204363)) (node (lf 1324087980348211239) (lf 981901277938794580) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14564270279) (lf 9150422825756193669166) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930637) (lf 141304022384690) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95117487743115) (lf 3375473) (lf 130849265991706) (lf 95117487743115)) (node (lf 7583703087) (lf 7600842263873569800208) (lf 7583703087) (lf 7583703087)) (node (lf 1071971074416623758) (lf 8043708269816829296716) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104933028021) (lf 9076437670186895654920) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570224147) (lf 927831143637172248) (lf 7748542328248197529636) (lf 5570224147)) (node (lf 8120639543) (lf 9371720694350722990108) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 1157540562351046668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372081034554964132026) (lf 8781289767206029213708) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50029859659795) (lf 810743601377476654) (lf 115455969345586) (lf 50029859659795)) (node (lf 12819325111) (lf 7896044219945569435678) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 141300532297754) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 738668406630465550) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 82470620151830) (lf 4764917767)) (node (lf 3959808045) (lf 1144050655733727352) (lf 3959808045) (lf 3959808045)) (node (lf 113813212455051) (lf 9372026949020989390894) (lf 113813212455051) (lf 113813212455051)) (node (lf 13503584177088541343790) (lf 1157562556476244038) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 25839664226311) (lf 3539321) (lf 1098987168514752538) (lf 25839664226311)) (node (lf 16174686353) (lf 9298086833846011674640) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 9298140915524447191126) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 1125974681820807176) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 116558702772370) (lf 963859940924637212) (lf 9076870031144286797860) (lf 116558702772370)) (node (lf 16711622809) (lf 7896044218846057807900) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 88520215904270) (lf 1777753) (lf 1777753)) (node (lf 140754468946108) (lf 738667307253137420) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12684861581) (lf 954862087988478004) (lf 9224281872839343685702) (lf 12684861581)) (node (lf 466993) (lf 8043735266125826129950) (lf 466993) (lf 466993)) (node (lf 778333) (lf 141304022384666) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 738668411462385678) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261177481) (lf 3539279) (lf 909809595349286934) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 6862891436130552741904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249052440094493458444) (lf 9371900852629469298742) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9372026984762366017710) (lf 1098993768604794962) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 783713206245908618) (lf 3408255) (lf 135247849947162) (lf 783713206245908618)) (node (lf 134702591025317) (lf 6715371531134182948888) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211795902611) (lf 725156514947497992) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528440393817) (lf 1098953083654029320) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84023517546404981246148614) (lf 963859941058854942) (lf 945866977925742630) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 9372026939125384740892) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 1157562552718147598) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118619838) (lf 891789696731332620) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 855771900802154638) (lf 1144014371850010678) (lf 9002956974950468698186) (lf 855771900802154638)) (node (lf 1450145) (lf 7600842279266732589100) (lf 1450145) (lf 1450145)) (node (lf 1925351) (lf 1107975676205760545) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1098956382189010958) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033385995) (lf 3490139) (lf 9224480004834669281302) (lf 5033385995)) (node (lf 4228243471) (lf 8855148803294062952464) (lf 4228243471) (lf 4228243471)) (node (lf 100948774286038799349235726) (lf 8043735281518988918842) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662547) (lf 1126035157578367094) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724190736521) (lf 927831143100301328) (lf 1125990074983694372) (lf 79724190736521)) (node (lf 65425170161703) (lf 6862900449926877265948) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777877) (lf 1125988426656464904) (lf 1777877) (lf 1777877)) (node (lf 69827377979451) (lf 9002920909869565952008) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10330573028833030774806) (lf 1080956280485314600) (lf 1126030756914511910) (lf 10330573028833030774806)) (node (lf 12685058205) (lf 9150368773764572102686) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 1157555956185153558) (lf 67626072694859) (lf 67626072694859)) (node (lf 3252619) (lf 9076743917160580661260) (lf 3252619) (lf 3252619))) (node (node (lf 29140078370853) (lf 1135017068199903304) (lf 9076870056433054236754) (lf 29140078370853)) (node (lf 1468220762757849094) (lf 9371864818334892130348) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16175128777) (lf 135250735710246) (lf 16175128777) (lf 16175128777)) (node (lf 3309867) (lf 9224317870850037137422) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 872488965) (lf 3391803) (lf 738672805616582678) (lf 872488965)) (node (lf 1384489) (lf 1080981569252753494) (lf 1384489) (lf 1384489)) (node (lf 1777865) (lf 7896134300734210031662) (lf 1777865) (lf 1777865)) (node (lf 8389500973) (lf 108862456561734) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552835723) (lf 3482023) (lf 108856349179930) (lf 112711552835723)) (node (lf 3288670225) (lf 9371765723749927010320) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 8855419052257054507084) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863540) (lf 675614714251886600) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1237139) (lf 1080953530968047640) (lf 9076707901557701165092) (lf 1237139)) (node (lf 3825541145) (lf 8043564128240474112028) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 1107974028415385612) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084845) (lf 675616912469835788) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50031738707987) (lf 918829992434565166) (lf 1126015363751493682) (lf 50031738707987)) (node (lf 12819292335) (lf 9297996769550045495326) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 141301337702426) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 909805195020681230) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666164743) (lf 3457353) (lf 1125982378402299926) (lf 22541666164743)) (node (lf 163830319906826) (lf 6346364587667236257808) (lf 163830319906826) (lf 163830319906826)) (node (lf 129207314800843) (lf 8043618184630142189620) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735783) (lf 1071967769371164705) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43432789794827) (lf 3277179) (lf 111057922768922) (lf 43432789794827)) (node (lf 1378131176279400466) (lf 9372026932528314974224) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16174948553) (lf 9372081014206750490710) (lf 16174948553) (lf 16174948553)) (node (lf 135805995245751) (lf 7748371176069194350600) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 108856349179942) (lf 1237015)) (node (lf 8254906427) (lf 9297996768450533867548) (lf 8254906427) (lf 8254906427)) (node (lf 5973401625) (lf 1157536164438687758) (lf 5973401625) (lf 5973401625)) (node (lf 69827243728991) (lf 7748371178268217606156) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 34636696870935) (lf 1116991674574110772) (lf 9076743949046417866822) (lf 34636696870935)) (node (lf 1564861) (lf 9298140884738121613342) (lf 1564861) (lf 1564861)) (node (lf 778273) (lf 141298250432548) (lf 778273) (lf 778273)) (node (lf 3293467) (lf 9224110705267177717774) (lf 3293467) (lf 3293467)))) (node (node (node (lf 109962438246537) (lf 3293523) (lf 945838392368316438) (lf 109962438246537)) (node (lf 103365905588388) (lf 7895909104260166680592) (lf 103365905588388) (lf 103365905588388)) (node (lf 13758980237) (lf 9372026953419035902006) (lf 13758980237) (lf 13758980237)) (node (lf 9372022478413690945710) (lf 1157562557281550418) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 927837191354310794) (lf 3539327) (lf 1126030756914511898) (lf 927837191354310794)) (node (lf 16443220149) (lf 9371765728147973521432) (lf 16443220149) (lf 16443220149)) (node (lf 1089990970819895442) (lf 88519813054472) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13872528070710125068344) (lf 909801896485994504) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 118207768879251) (lf 1134996726899245086) (lf 1126010965704917030) (lf 118207768879251)) (node (lf 8389107771) (lf 6862963501421172195358) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 82472029437974) (lf 16711884953) (lf 16711884953)) (node (lf 1056895) (lf 1098955282677383180) (lf 1056895) (lf 1056895))) (node (node (lf 855771900802154638) (lf 954865386523361338) (lf 1107996566927278154) (lf 855771900802154638)) (node (lf 14295867593) (lf 9371729710346070769708) (lf 14295867593) (lf 14295867593)) (node (lf 1925283) (lf 17247387686) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 8781541969884674048014) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13624270987) (lf 3408225) (lf 909817289648668698) (lf 13624270987)) (node (lf 131403519221903) (lf 6715371526736136437776) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967755) (lf 8855419042361449857082) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 630578717978099720) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 1080953530431176720) (lf 90167201644580) (lf 114908697059465)) (node (lf 135802102669463) (lf 7822131141761518780444) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 725162012774154252) (lf 48934106587207) (lf 48934106587207)) (node (lf 1702429936633724986) (lf 9002956938666584981512) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 12416393367) (lf 810742501865848876) (lf 945864778902454322) (lf 12416393367)) (node (lf 16980091037) (lf 7600869293167915466782) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961290) (lf 1107974029086474262) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 9003083041655174840332) (lf 3318163) (lf 3318163))) (node (node (lf 3557105701) (lf 981896879892283468) (lf 1108019656671527020) (lf 3557105701)) (node (lf 126458200129735) (lf 9372080991117006307372) (lf 126458200129735) (lf 126458200129735)) (node (lf 16711753897) (lf 108862456250418) (lf 16711753897) (lf 16711753897)) (node (lf 3522861) (lf 9003083042754686468110) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1006706695) (lf 3408193) (lf 8781388851895389683734) (lf 1006706695)) (node (lf 10920724719606218145800) (lf 1080983768276009050) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270217) (lf 9298086850338686091310) (lf 14564270217) (lf 14564270217)) (node (lf 1957999) (lf 1098987168514752545) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 3252619) (lf 130849266090010) (lf 112711552966797)) (node (lf 11879702697) (lf 9297996761853464100880) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 9150548944137946316878) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 9002686722688942260232) (lf 2023543) (lf 2023543))) (node (node (lf 12147957907) (lf 774708756574732316) (lf 9002956954059747770404) (lf 12147957907)) (node (lf 12416639145) (lf 6863008536317934354460) (lf 12416639145) (lf 12416639145)) (node (lf 118211661586583) (lf 88520215707662) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419804) (lf 76968364294156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85232590957988797898440714) (lf 1080959579020197934) (lf 137447141638194) (lf 85232590957988797898440714)) (node (lf 17114325167) (lf 8855355976573503766558) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 141303216979994) (lf 8523604059) (lf 8523604059)) (node (lf 3522833) (lf 1098956382188814350) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852209157) (lf 3260747) (lf 82470620250134) (lf 40133852209157)) (node (lf 3288703013) (lf 7526956208386795044880) (lf 3288703013) (lf 3288703013)) (node (lf 1053955576194228362) (lf 7896044233139708969014) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 140203773485263) (lf 1157559258209747018) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 1126010965704917018) (lf 81605370723237347941498886)) (node (lf 31339638579237) (lf 8043483061248158040088) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 9372063014101892137072) (lf 1728595) (lf 1728595)) (node (lf 135805189939383) (lf 9076536749378697986056) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47830836387863) (lf 783715955963707422) (lf 130849266090022) (lf 47830836387863)) (node (lf 8254873627) (lf 8043708243428550230044) (lf 8254873627) (lf 8254873627)) (node (lf 8120901705) (lf 1071934784021995534) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634616894) (lf 9076536751577721241612) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431771) (lf 918834390481076278) (lf 1107994367904022598) (lf 52231030431771)) (node (lf 2105535) (lf 9372026940224896368670) (lf 2105535) (lf 2105535)) (node (lf 663585) (lf 1157533966891794468) (lf 663585) (lf 663585)) (node (lf 3440925) (lf 78072573640718) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006739467) (lf 3424597) (lf 9224317875248083648534) (lf 1006739467)) (node (lf 846773498580074636) (lf 9371648630159615164432) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 8043681238323460374586) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991998988336) (lf 141303753916524) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 44531361898509) (lf 756694357259911184) (lf 90163309232164) (lf 44531361898509)) (node (lf 31339772796967) (lf 8043744270026546003992) (lf 31339772796967) (lf 31339772796967)) (node (lf 1531287650886656082) (lf 141296371286024) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 16712130745) (lf 1098953083654127624) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782210711) (lf 810740302842593320) (lf 1108000964973576230) (lf 118209782210711)) (node (lf 4094009373) (lf 8855211861385427648542) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978131) (lf 891801246972297238) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105599) (lf 8781541968785162420236) (lf 2105599) (lf 2105599))) (node (node (lf 270361) (lf 1116994973108994106) (lf 9076897073632771997770) (lf 270361)) (node (lf 1736908) (lf 8043618180232095678508) (lf 1736908) (lf 1736908)) (node (lf 892965) (lf 141300800765990) (lf 892965) (lf 892965)) (node (lf 3424553) (lf 909805197302775822) (lf 3424553) (lf 3424553)))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 1098968476816801818) (lf 24740957921293)) (node (lf 130853696299150) (lf 7600833256674315042832) (lf 130853696299150) (lf 130853696299150)) (node (lf 131405666967695) (lf 9150666026733141884986) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528305913909) (lf 5534662808028219293704) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6493974569610265067656) (lf 734173610880778264) (lf 1125990074983792676) (lf 6493974569610265067656)) (node (lf 1107989974287310998) (lf 9150296715071022415900) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003847) (lf 738678858970333196) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140411) (lf 9003083039456151584776) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14563877001) (lf 918828892922937388) (lf 1107994367903711282) (lf 14563877001)) (node (lf 4228341791) (lf 8043600158137004769310) (lf 4228341791) (lf 4228341791)) (node (lf 14698561738) (lf 1157562553255018518) (lf 14698561738) (lf 14698561738)) (node (lf 3449251) (lf 675618011981463566) (lf 3449251) (lf 3449251))) (node (node (lf 3557072901) (lf 1144026466477916236) (lf 3557072901) (lf 3557072901)) (node (lf 12101460473106039095304) (lf 7896026214343152943150) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136354878521512) (lf 17247862834) (lf 136354878521512) (lf 136354878521512)) (node (lf 3195187) (lf 9224470993237368012814) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p41731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c1768ad4a62f19ac36141d183c6074298ac40509151b26245848f0c0a193a362c6c50ba21b22989c6710d814c463c48880a61f1b54986c77f114d4c2e2e087bd118221da984c1e5013e06c2983c877260b230442e487d8f0a21f42e047f586c2165430d824f08a21fd4424c87f10914c0e40e88cb919a232a980c42b0afd1e8645987a0a5ff448c2b89118a5fb230440452fb83d600523d9c1a110a6227c3d952f98a7613826e9c20304a937466e88dd307a94bde0f392d10b8a0f5297ac20304ad4bce0d682cb0f7e4bc6454880aa5df19c42ed52ed84060db416d52e58aa24b92975c4f305b54ba61db83bb04ad4b9e1528256839f078c0e752e58aaa0f72971d1850bba4622970c38f06854b7e89992dd8bba44aa918d2310f414b6e44487eca5b3445496bc5dd22214b562228424a5a7109491782388303079c2aa8180a5a3079c0c052cf98b2214a45cc87311714b3606092c910594b2e93c84caa593227c3c947438eae16943a152c78bd2176a962c82b0ed620ec2124815919a2052961c5e30e8a1b2a960c7930ede1f5c10852bf8eae16a43a152bd8eae1d0a95dc8c10f794ae63ae8661256f0ed444a889710454ad627484d68ee7001400181a10f6a1dcc41f8428a567230444852b190a622d644f88b490c3233443048b1911e212e466884a910722c444152afa45e48da956c7e9046d4aae11b92a9a4861fa2953c2d904114a962f486c6a5471f643d1c8890f454a863b287610ebe32ac3118ca6a53f0f441df860504f94a762b9927aa4af19cc92b529ba42a0faa418c87310614a662149297a45e08ea94ac06904d608ea949c1750a551dee3bd87f0a51f1fbc3bbc00d0eeb1ddc3ba528b885248bc9155239a4720faa941c77b0fb949f63ee83ef24071dec4194c019802180c3b0875f078e0efc901867124c91e464598790a4ab495410a52039802180c3b2875f24fa0efc60086030ec21d7c1e3920306861c3a939c0310eca1d8c2fc85fb07f6085c1f58211242b20c443987daa40711749398c010eca1d8c2ad92830afa1214240842b24064a2c01892151caa4a3c3b5882b07d60fec948c5e30bf14a3e42884c9251b136c1ef52158062180c3b287630ec21d7c175928d0ed61ffc15d83310e1617443278261042a1f6c3bb8831242a0faa946c0310eca1d8c3ea882b04260fac10b83fb0c014a2e9018c010eca1d8c7158d8f1a660bac014833924ee1ffc3b585e30bf61f5410b8212a5070efc60086030ec21d7c1e392830afd4a261f5882b0ed620ec21452739802180c939528789964a1693c83eea50719d493252818bc6176a93fc7650ebe49f62f1864ca4f713fc1f7920524f320ac918c8b310a1316644f883c98031d843af8c0118b248c4387527785d60aea62ccc59180249ce933866d24e549d622b83dea4e7381c2ee8dfe98b330043b0875f18b2174492d526b85d613fc93152698cfa19ec92ec2b924c2132290fc87310ad4866444885498b34974934866d0ce2316490c4e23880e17e262cd26b18b2396c1df83cd05fa39ac3b287630ec217142fc84070a4a388c27f8c510c12314a62cd20324d60efc1e682fd0ab61d943b18c590ee61f642fc85fb080e085c90f52718062084a937c26d046d31663b187611006215415b8c59099149ae175926b1cd549b608b8014a4d7177472f52699802499e3b0875f24b549961a1870aa4070454901526389960aec930c85710e6201292fc02904e6085292ecc010ec21d7c33a925ba4621c2a92cce6708ca38aa92bc7630ebe0f341df86c10d86148417d4c598cfe1a1462c52558faa1dac3ff82baa43f084c018921ea4a70ba46bd52518bce1222926c1192499493e16282b88f1b22c43c6524d89d204ca919c7630ec248ca925c889100549262139247801a20f4922c89f0ed9490e9068210a48317947334c318d4e30c291bc071084d32a63528ca8a46b38fc2144bd58eca1d8491a8bd4a45f1fbc71fc87310813356037842898031d843af85d50c0e48c43868e3f0afe156c1df83d104fa17542e78cd51b363964037826d180210a442087770fde48bc19c8dfe98031d943af83cd077e11742328e19246e0fe472f851f1ad60c0c1788c010c42301291fc465247b10a491dc3ef2473489441d4cd59c7e15fc1df83d104fa17543b1876119aa17749198e64a46f1d8c3af851d0d81489e19c82ba99ab15fc2ad85d70baa173c3b1876104da48dc3b587d5247233549139233243d489e3b287630062489a66ac57f24761d8c2ad826d246e1dac3ea8765247a17ec20882170422008c0168cd4a47b1d943b185f8a44f489c108523b8b92046c28f83f902d212340648014a47309b491b876b0faa173c3b2876305ba489c107523780e21fa441d8237084e48d63b287610c26186c6164e3f8afe175471a87630ec2177471f923389ce1a525eacbd50c1e2f4a918c3bf078e0d0a90dd21b1cc9487e90f8e229b97091c6e5522fa40e3962916c073002948ae036823aa4531fbc11d5227842e17ea912c8b31055488e44f87eaa44300c4908521f8bba386290ec24b089a2fa290dc5dd1cb1486672885dd1c91485e01680311ac148561fd85f8a42709b49039211842a483e3f4920d91661f52905c46507dd48261368d6ea40f01b4136823aa40b044c26552038222365a900c031042947fe726826d1bc5) (ReplayFast.packedGroup 6 0x3254101812b0b920f4c1e880a9014e01cc0824809964a01ec0f687630ebe326c3b08c9d0b920f4c1e88809155204140398ba1167a029c2cc8363040630e418a81dd25e52e86592875f13fe1d8464e8765193202645f78611254e396a404c75f0ec232743b28c991012080c5f7861105b2396a404c7650ebe3264253829b03c22c9403d81ed0ec6326c3b08c9d0eaa30e41ae831503822b6c165880910161df43bf8797103e1efc07483b517424da459e4ba181561d8c3b0875f07a6049c9a3869d174206ec6d148a7876a20843bf88a70dad2f663aa88a50dad07063b1875f1936150c18a8761193a0d743b28c99094e0a6c0f08b2500f607b43aa83d3077e0b2c404877d0f2e1ea440f80e902de0ed405581370382075c5d04bc58b920f4c1e8804f020d2c963b1875f19361d8464e876519322c9461c8bd9186a080c5e28bef167a184472d812b0cf6325261ac75f15af1d8c64d8761193a19e43b287630bf62f6456b8e0697b31d7c59282d918712f163af8b2518721d8464e8765193217241e983d10406089c5f7810708022aa2592c7630ebe326c3b08c9d079a0efc15e867d164a396c34b8dff0cd6397c54bca971bc92c963af8761193a1d943048c9895af0f341df85e51bda39ac54bc2fd05d606f244ac7bd11821ea2449c783112920de1e883c704ad10060d1823d0c2201fc0548d10875b22ac44b8836838720d44548892837b1d7c3b28c57075a311c251876318b61d8462e840117b218443aa82950cc622543c1887b1046224c3bf87ab189e396c33e8c35037a2b5c18d81df178a14fc095816f03862c92200c75f0ec6316c1d6876118ba0f441e384010cfa30d412b87650ec6080c30047e58f121f92200c75f0ec6316c0de8ad70636313c3b28c57075a311c29f84a30ec231743aa8e5b0dae183c4558c490f0620dc200875f037a2b5c1d68c47006601149b98a96837b2f143af876318b60eb4623853f0ec231743aa83d1078e33ac62a8129024e30d4592835d062a1b5c0de88a504be1df40f6933c98ab2f143af876318b61d8462a8c5c99d7313c5e2875f0eca315c3b18c5b0ec231745ec86111cb6315633e81291869313e5e2875f0eca315c3b183ad188e128c3b08c5d0eaa19dc2fc85d10d2e313c5ec82950c220d8433188910efa22fc393859902562c92627c7630ec21d941d685f90ba21a5c3008677178a1d7c1e883cd078e4d34101803304be4dd403d875f0eca315c3b18c5b075a311c29f84a30eaa0c6c36b88a70efe06f40ef8799164a026454b829b01d906f603d875f0eca315c3b18c5b075a311c29f876118ba1d549bd81bd0c1e2a5c04e8c48978b0f741d6cbc5075a0f7a423c6251cb10eb62e48ceb00661d7c3b28c57178a312424f876118ba183c2ca876318b6273c3aa83d307a2313c03d8451108a211c3be87831122231433183ad05361c9c54b867d020a30d4091922c989f1d7c5e28c4919d600cc2e483d307a2041c9c08a96978b2f146278e5b07ae1d7c3b187610b8a1a54335866f1cbe39242038e190a4a13fc62a4c4f8ebe1d8c62d876118ba19ec1eb8c4ea70701d400a4b85824600520dec7610ebe31741b185990eca315c253829b03c21d8c62d875507a61b5c45288a70efa1dfc3de879910f206ac07485c1037a02ac9a38b84978b1d7c3b08c5d178a1d8c62d875507ae313c33d853b0b221b5c452877d10ba13829c0c75f0eca315c3b08c5d0c1e0f441e38d110106096c5ec41c3826e1d843af8c5d0eaa0f4c1df859906c617041da81c303a62e12675d381178a4e0c6754bc58ebe1d9462b876118ba183c624861117b21d8c62d89cf0b8a0f441e683c706320c6c18a9385178a2b5c61a820325a2097c08b937f812e0052675c75f0ec6316c627853b0ec2317433d876518ae4e043078c490c222f643aa83d1078e1b5c453877f0f32106c9b98ceb152e0a6c34e869526fe17449b6825ea6ff01ec04e8a9703c24dfa9c3c53b0dad4e1618c831b178a014456b53838ebe1d9462b876118ba0f5c624860f2703106c674537f894e03b29bec29b094e198a9bdc3630b321b5c3939379914a4dde46088bea6eb04a456b53738b920f4c1e8809d020d48ce3379232a6e3202c45488c2a6df1e243d8536d840617ea9b5c18b0de236ba9b4c59903593726736833b1c0d195668882451b91194e32a85cf0ca54d9e1e383bf18020d1a9b2c06b08494d8e72c826d1bc920f671784651cd11fae03887eb107a08dc30d9236a6c30cec9afc11524c54d76265935b801a21544448770a6b317a432653578bd60fe298fc7650ec61d7c2f4931f0c99480e91188528fbb1f7490183eca6ab147c1fc53538ade13229a8c75f0b994d3e1c981d4a69b0a94101822ca6974d2c1ab835316194d2e5848361166d4d2698688208d931d7c3645347877e0752987c5c1261e21e2983c5c1260e13829a1c5c126861cfa9a2c5c1257a4d0e4658874a68307942e6533f8efa4cf640482caa6770e5c99b5339876a4c3c4105337853e09ea99ac39705f54cce269857ea6630f24997c3b904f54cb605a80b315814cae33685daa6530d941a1532790560fb298ac4ab262a1734215854d07bd4c96215848aa6472b140588ad0a643207c1da531f8baa1b0298ac4ab262a1732269c4d309aa19d42c1531d8856116a981d30307694c6e0f5822ca633)) (q (ReplayFast.packedGroup 6 0x1d7c3b280dd187622943b18cbf0ec20f341df80df02a604a46b98cad0a76038418781bd05fe19ac34a40e1879a054c6b983bf0ebe1d8c3b28cbf0eaa1b4c34f82ff037a48cc61a40df823a1d7c3b187650b920f4c1e880df156e041c025804d0c01037e3af87630eca32fc0708cb50a6a21dc3e48761198216640ee811d0eaa207c1d2830f037a05640ba8bbf0b4e17040e580e301be334240fc8a50ebe1d943b18cbf01c232d429a8bd9103e1d84660836303ba1d541e383bf076a054c36986a5037a05645df837f18712f661d7875f0ec61d9465f875502a61b5a070c75f0eca037461d88a50ec632fc3aa815d037a0c3c0a98129270e32b206ec81f0f921ea43b0875f0eca33041b181dd023a1d8c65f87550b920f4c1e8867d062a48245708bd90b6214d429d853f196a32b46468cf902b605745df81bd070a0ed40e580ab02062adc06e80e099f313cc6b940dd8eca1d7c2e283cd074e0a5c06e8bc9039601445df815b25a103863af87650ec632fc5ec853f191a14d465a85b10f5248245708315103e1f243b08cc106c6077408e875519f2056c0ae8bbf037a0e141da81cb052e03845e4805119a12f663af87650ec632fc18a8761198219f45ec5209862a07742a1816e8fc3225c3f04d1d8ec61d7c98b4c358ebe1d8c3b28cbf0b8a35ec2948c3499970ed40b888210f5722a43d548a790420ed23b7c3d300e64d1a3b5c347190504763af8765023a28ac93687650ebe0f4c1e883bf00e6332c13d9347185e2efc0588ab70122023c0e08ad70ede379208ec75f0eca0474570876b0eca1d7c1e983cd077e074c4534ccb8ec21d7c3b28cc1078e0efc03980751a5a30041a485831a9e320c3788cba914f2efc09e82fb03791dae3b58d590eca1d7c3b78d1d114e30bc90484870ca5229e6ac876f1a3a0f441df827d1027121c2f587eb880e0fd23b7c7650ebe0f441df80ab04d64dc23b5c813077e0f4413e82611ab2358490b87650ebe1d8466087630bc617ec939821708ba084432687d50fae4a7c301876b0ede35ac6b28d7f0fd21fac03886f10475204e6ac875f0ec61d9465f811d15c20c6c2a181df0ec233043aa8c2f241209a413185e30c9e180c6b58d7f0e2e1c6445347c7a6920ed2364c7650ebe17243648652838b178c2fd415783be05cc07681558f5622a43cc411f8aea32ea08ec07b023e047409b87650ebe28ac3b08cc10ec632fc1e9801500e601d40e29347169e2efc0ee8599267a1efc3bf885f02a61f1c9ba81bd02ba32d4279853509c232b20a9c7610ebe1d946608763197e19ec33e8cad025230ea08ec1370eca1d7c3b08cc10ec632fc3aa810902a604740ab815502362efc5a78cb5037a1b1429a86a5061e0e146d38e551c1a061c0c2926919061b4c9b388af05ea1e2440947c78ec21d7c3b28cc106c616640ee8755070a332c0d587bb0f861e2c3c287c7118e071c39185a10dd6160c65d4ccb8ebe1d941e383bf19952036466880ca6eb1d7c3b283d3268e2efc1e383bf1b46332e0c28c398686320a08fc3d1079a0f1c1df811f25ed07163b0875f0eca33043b18c39197d047e03d87650ebe28ac0e2801507a61d843af876519821d8c65f8755077e0464090811f023a074c6568c3b0d3a2d3c5df85910cf60d74665933d1b461f0c0c387851976231c9b9c5810dd61c8a0e2c3d30ec21d7c3b28cc10ec632fc1df807303ae2efc0e28b4f1873049c61c8095012632b40e08bf50cf6186c72d41c583b601ec3b0875f0eca33043b18cbf0eaa0f1c2cc8363267a1ef43be881f26e62fd40e28bc906320a441da838506fe06f49708c82838b1d7c3b18765197e01440258c8d156e0a4c0e253738ec21d7c3b28cc10b32076c03d933d0f7a1df43cb807300660f441df808f012e2adc0e084a101da0a349b8c27b185d07163b2875f0ec233042cc84a50eaa14fc0ee88770b82169c65a881f0f2e0d8c2e283cd01da03a40198045038a2b841da92d1061e05740de530b83ba061c2d0930b03554da645687af90fe1eba9a6cddb04da387299fc07700294cf61b181aca5e71704074878310f54ace64d88748f371eac45488788f071e0c3cd52538f1221c2675c88f193723343e34c998b8a046408b8526992b1ab43ff8c8b9166227262ec1150ec61d843af866b0d821b0c34b84f505ba0af462dc4c724c20ada62bd371059131563ec924b056d313e0ba811702c931261138206967b174c2fc4ad78eca1d843af8ad7167a3302623c56f26c12a5e6ff8e5f079a0efc54b420783d6081a61cc7630ec2049c092869c986b1a9465a4bef82561a525d0c5c10dae4c3443c4b3d8c262fda56bc7650ebe2b5a592ce0d24a637c256dc7650ec6180256bc60f0c362fd2554c4f307bd07063b2875f19321d8464e860907be07043b1875f19361d8464e8aa9187219f42798e5a95530f341e392ea9013106c1ed47f38f121e7a0e0c75f15ae2c9403d81ed0ebe1d8c64d8761193a1d9464c87550382322c29f84a30fe62fbc1018c390cfa0d7418a86d7267e22923f9c2950c220d84127866325661fca0e0cb2500f607b43af8761193a1d9464c88090066013c55481e10536129c07687970efa1fcc0e08c3904062fbc3088361049d07063af880900a22b6c0278aa90ec6326c3b08c9d0cfa0702404cb250ebe1d8c64d8761193a202433e867b1872) (q (ReplayFast.packedGroup 6 0x12c06748378ce21c2a0ebc1d7106e0f1c1e98073036217241e8807717ea041c641c5c907a20f1c12d845b0ca92fd620d845b07b520de3b0875f146220dc00a47dd8fba084a58dc5e524ad20de59c87610ebe0f4c1e383bf022e046464c81d317862c6c5fa8671068e207c64441d783ae20dc20381d6987719cc5fa4c338632088241bc7650ec6179c2fc41d78ebe1d842e483d107a6075c0828ab9077e20dc2f1827b0d912fde22b807501451e7e3cf8ae3905220e20ebc41b0ebe1d840eb8ae30ec61d94300804b15724a4441bc5c907a20efc61d41d783ae1d843af8a3102d601545fb926c83af1d7c3b088371462075c02a8bf70029075e3b0875f077e0f4c0eb8c8317852fde2e483d107a6040c3b287610ebe0efc048808f00ea3274245827b15ae30cc3299362906f1d843af83bf07a6075c5e187650ec61804113804b1572323469487610ebe20dc5fb82471a7932363b0875f07a20efc058827b1865320e3b1875f079a0efc08c8c9905f61b1458d4c3b891e0a0c3b0875f1956037461986250ec21d7c65587651866194c05a8d42987322643cec87f0f3930d614d84a701d12fd63b1875f0bca1b025ecc4f31793106c1ee4b4f89e60f725a6c66b0bca176a59cc7650ec6179c7114b1b8ec21d7c3b18cc30b8a0f341df852905fe32dc0de86a5029635ea570c51f02c52b6e20483da956f19ac62e84db0d292a1e0ef831b0a8605bc9b486d6912b231c3e1c87f0f85217e33585da8f7f1efc5a68b39032a2c0a3dfc7bf1732061c63e485d8bce176a40fc81f067e0ce47074845832a36ba3c4c7890fa1207e6d7833b1b1119560e08ad70ca9202e95b86628f7f062c0c28bb88f7b0f1c3c5c3d104b51df63af877d16351e1619f82388efb1d843af8c3318564dac609476b831636ba32ac75f07a20f1c688825b02a7054c52f8087150d054e0408083161d047620383dc81c3102402a40dd878e04741e9875f0eca03740d88b4e81bb04743b0875f0eca33043b18cbf0b920f4c1e883cd078e0efc06e813702a6041c97b8ab715c203840e0808119a2010c5e48aa91a2a19f461d865515ae344232ac3d1078e374a070c5c9023a038422d41538ebe1d94019876b195a054c5708761198216641b1877d0ec632fc2a186548eff364c2268cfc82a71df407087610ebe1d9466083630b32077408e8763197e1d542e483d1078e054c0948c3b03521efc3e1877f0f0a202c463881f0e4e07b412f88448efb038406e81370eca1d7c1e983bf03a62efc0c38cbb09d215fa3b5c0e101ba04dc3b0875f0eca33041b185990ec632fc3aa83d3077e19ec29d876b03a62efc0c38cbb0b0615fc37584bf0e46230c3bf885e8ed71d7c3b18765197e14ec3b08cc10cf60d8c2cc81dd035221743df46b78a7619560ee831b02e622540d4444f878e0efc1a2412383ba15ec435878b0f7606a2070c4210eca1d7c0708cbb0ebe1d941df80dd026e0f4c0e98bbf0b42061c3b08cc106c616640ee83c703521eec3c5886b0af61bac378876a81c31d843af876519820d8c2cc81dd0246113c57081530352368c3e18785118e0382227c1230ebe1d941df80dd026e0f4c0e98bbf0ec233043b18cbf0b8a04fc09e8cb5037a113c32a8cad099a160429486070d6e1c2a32ac31b0a860d8c2cc81dd0eaa0f341df867b03521ef43be82fe889f03743af8765077e04dc1e981d3177e04f409f81390ec632fc2a181230ab61d8466083630b3207741988655089e32b433d81a90f7e36243bf926310bf217c26e41238ebe1d941df80dd026e0f4c0e98bbf078e06146418123195a2b6c375834882471d7c3b283bf01ba04dc1e981d3177e06146418655089e2b840da8153024601dc2198aa91a8d048e091875f0eca28ac00a444f8ebe1d941df80dd026e0f4c0e98bbf1456171409f813d196a06f4266844f0a5122fe1b185990e464de436941238ebe1d941df80dd026e0f4c0e98bbf030a320c3b08cc106c616643b18cbf0eaa17141e383470dd615f456d8cad0246048461d8ae10cfa0c542a1813f0e4632d445f85290efb1df434f88a50da52b6e3b0875f0eca33041b185990ec632fc3aa867b0a761c8c461885d8efe217c2704655878e0efc3038348889f179435b85da81c30d8c2cc87550cee48cc9b940dd81ba1df43de844f0caa1d7c3b2811d078e0f44070825f04962fd232ac75f0eca04741e383d101c2097c32a8bf48f53021c68840e181c203743be885d0ec21d7c3b28cc10b321d8c65f8adb07ae1ea46564adb83822b6c06e877d0f7a113a56dc11d0eca1d7c1e883c7010e096c5fa484588b62b5c0e040e181c2089c56d481f8cfa0c5416540e181ba1df43de87610ebe1d94660859903ba04743b18cbf0b920f4c1e88107156e211433e8c3b267a01fc5fa820315b61d7c3b280dd0efa207c0708cac908b1d943af80dd0efa207c65688bf0f7a1d8466083630b321d5439186eb0ebe1d943b08cc106c616640ee81a909e613a42c08e510ae632ea40fc75f0eca21743b08cc10b321d8c65f87a98cf64be2227c75f0eca1d846608363023f166406f40e18ebe1d942e483d107a604740838ab701ba1df442287bd0ec233041b1859903ba0f5c0e08081094206ac681844f1802108468c8583023d037e0ee81ac81bb1d7c3b281dd0ec632fc3d480dd15c2150c18d816e81bb) (ReplayFast.packedGroup 6 0x1ef458c8271103e2a2a3b5c3c707a601d40d880ab07a2172408183bf06924d1c14087650ec22ab4219884704e21dac3be8845151e2c546048b4100fe3462423c3c707a606c46cf8aa3108e2c245ab818717bd2ab61e383d3036202ac1e885c902060efc1a4934705021d943b086550f7a100613888451522306c60f8a8f08022c52548c621152202cc5b6484597a618845e747bd878e0f4c0d88aa31a26211c5ed8b09010229ea3c5c093078e0efc1a483d10ede02ac5e88281011e364c3c58e3b1c8a01e471a82710f7a0cfc5ea8095180d024e3b780ab07a20f1c0498bd70f15024e5ee83c7077e0d241e9876f01564d1c1e88bd105021d84049807503622f943be8aad0ed62eb460f8c19108a3022556c7611cd22a8c556476b8efa1d943b58621184d2f965e88ad70edd024e1e383bf06920f443b780ab17a20a040478e3b00f2024c3de4bdd87a20f1c2c18bd780ea096a5e8c76f015617442e787650ec21d7c1e985c907a20f1c1df8da31b12192403a842f0872040c0d8870904b60d2432a8b19179609ac5e88a8b981a2c44608840115152f463b780ab1b461d842e78d8908721d7c2e88709103d2f2e681824b1bc92c661e980ab268e2c641358bcd17a22d545e58bd5032a366a58cc7611bea2c646c24b41845e1bbc60f4ad784e209ac6f5408f87a21dbc05583bf0842368c1408ad700ba17442e787610ebe01e45a08c010e161c24198855b17ae10a442088730fde08e411d82711cb218340474bd788d637aa5a0c3d101560efc1408421078e0d242c18b4117ae302463382711a952f5e210858307a602ac9a3846b1a962e4405e8c0a968310842c183d301564d1c3b0875f154609c42358bad1842307c60c88458dde21123b7c76f15ae2d0403b8ddf18022d0403b80730b920f1c3b78ad71b260f4c0d880c90ebe0efc1a485831c8a1efc2f18e3b09121cd42f68e4296831dbc56b85d10b9e1d843af83d30b920f441e383bf1a6e01d42178439020633d40d88d230e12096c69e8d4f069219541258b19867e2fcc3768be295af172421085e324a11ea6226824b242d1dfe21083c707a606c464185c908b61d943b083bf0692160c56b87a916321dfc54c8b2918c61004632477f88421dfc2ba924496331d943b092528f532b5c2e4842108b61d8411787a9182a1bbc90e4ad78842160c3b08ad70efe49142ba8bf295af10842c185c908b62fa490e47a988421dfc19f92448f1717246d1848c8edf1ea43b7807300ee342c71a824b0f162b5c6008dde95af01dc71d83c707a601cc0d883d1077e0d2413e87bd9b26391419f85830ec21ef46ef826d155b302c3768c108f7b1d7c06e877d0c4a31b23c5c7650ebe17a42f586531bbe390c7098261180200c47228d731bf51dbe3d485d10b9e1d943b0875f07a617241e883c7077e36241408d431a6e01d40818cf503621e2c69e824b0f7a2ab438484330caa1dbc5f54aad9a461d7c1e383bf1a9e0d2419f8bcb17ca189c5ee47bd8eca1d7c0a98bd50c4e188c5f8478b878e01d43c547a980ba17442e787650ec21d7c2e484210f7a324c039845b0bc62ab4600870b0e120cc42ad87a9038248dc42088730fde08e411d88470c4e188c64848479a26092c72c47a9878e0f4c0d8842107a20efc3bf827d0eca2f5c02e884715ae1ea49458bd50c4234440438b188f531d94313862325422d0430d87a895af2b5c6f248478eca08e43f78873108210a442386210c4e2f4a5ebcd13089a3962423c75f01ba2b5c4238bd6955b178c1e383d300e606c42e4842108b60f441df83490b06495c6478d4b155a09f43b54aad8ec21724210845b03822f9c5564c8f83821d9464b8c61191e188455152578842160c1e383d303621d943af92450efe0cfc2ba8c6718ee2cc463e8bdf0c42021c6894be997b61bcc5f4521d8842160c2e4845b1a3236bc731921d04962f6c0ca8b58a4a731dc5988c7b08022a723bfc77f1b352fce5ef86ef17e5491668c844d1cc5324e9298c928f7b1ef4039924524a7300469652458f7a01cc649cd230bc610841e383bf0692160c6a78c93067e15d46335217a55e08e2711c4210b0648dc2128d4b0ed71dac6e9c6270c4a03723b5c7650efa18846068b190de61daa6a5cd9f0aea39a2551cd9f067e39a2546ca8d154602f45334ca7816602d45b54c938ebe0f441df8d431a46353c23285751a6617b41418d4b0e6a03743128c2a955b34642e4845b1cc611345564bad8eca1d7c5d68ba70c462da25f3c6ed19252ab60e087650ec232443b7c62117ce1844649408f8ede1d943b08c1b174e329c0588aad0122023c648861b17e1368e2e48d890bd6122a3c9c0c1001a49143c94d898eca1d7c1e883bf04f6194a571c1dd062e05ca3d8cae30f6135ee022829300fe055a344c6890bb530c61538102984718ac2128e3f1115300e6018c31184535ce175833b042a351e90782349a5312ec15781049a2b12a49924cfd8962173267cc75d0cc1334625c810299871a4c3964cc18ec20ca434786e8997f0a9c12d4cbb86c61c9265bc5470956173265ac5f10be6015a656c1db092a02f4655c5c12566072a1fec53907f932760ee8355031606a23e8c1c70af2494c3e84c8d8a6e04fc0b741ad83ba0d7c03f81ac8e4f1d642c886850e4d3226337811909d6135a3cdc31b0a8617043cd816e97eb)))) (q (q (ReplayFast.packedGroup 6 0x723b3c787003900363b3800c8ef31de400647698ed200320e3c1db038d07260ed81c881d7078407541cb83b6072a654c761198530c60f48c30994b07a4668472786ba1c9a61ac1e1186932762c68c9c99471d749be46c9811e1b22650c32525d9041e0f48106820307a408040ff83d203fa082c1e90209040e0f48102836307940d841d383c6074a334c7650cd11cc63b087308ea71d7c3a946e98ec61ba2102c1eb040908260f5820883ab078c0ea47518ebe1d423a7c75f0e9d1d363af874c8e5f1d84397472d8ec21cb2395c7610e55327e0f48d28992f023c68e48b386e64c22410c21f076a20843efc8a90fbd227615d88030471209e1da85c12622209a42bc5df2395207640e83b490ab0454265885110aa215c459888910e6227441f88050d5a1aac21482b70b521d0418a930299270ed4414882699230aec11d8803a5b6200a643c5eb190d323e9ab9074990f121c1fc4c83a46e132463ec445251931b607780ce800f13fc2b78c6d000e002463ac42918e74b3c2654c6d89fe15bc636800b250d31b627f856f24790a1608a926a84ff09fc1dd8284837b06f46e98aac97a731b46f547f9919a1fe23eec0310fb922e608a84c69083390c27f8e32837b06f43b1875f17a520de015923c8def1bdc45c88408ee31dc4006476f8ec21d7c41b476b8ede10cc3b0875f0ed531b670182eb1ccd31a691287fe98a3023c9394c4d8ae61322607c57309952a2e16e84f5108d1f5628483ee87a715cc90241bd8ec61d7c1e98ca903790f4e35086a71899023e54585e7078e0efc1a2808f0bc62b5c2e480ab091e0f4413d87650ec61d7c40f8c09181a303c60983d30c421a8c63443d3811e2b5c6288029042a1f5445987e907a638bc2368e6887a70f1c1df834907a602ac9a38c6d15460cfc2368d8e98db2b5c1e883bf015609ec5b380b704751db63b6800c90cf213444b886698d3178c9204c618ec21d7c2be87089143222445048b7911222da5e9cbd31941305e60b8e66983338bc60c8e7098a3376c2368dea984f1cdc6ed4c15984e305470e4c4b8eca1d8461ecc1b0c22307a616c3ef185748943f44c2788d611b47094c259bb60bc46b04c1d88ce211a60cc4ff1cad305e70e84ff1c9930562338e3a980f15cc63e4c038eca1d8406e8cb90dde31da5ffc0312536480241ec7610ebe20f42198c750dda31ca5fdd24708512fc639a8be983ae2f9e30480dc907b1d843af883d18e12f962ee8e5097bb37ac70182e91add2f6e10a8775801a1dd43ed48478062211a443c735113e221c3184bd79cce14246b74bd5848a08e25e9cc4b0d46327a5e7c7650ec632cc3518c50975b01c49454b258d464d7a047c08f1517173c3af85d10ec2496a45dc45d04c2194a3f8cbcf1ab22c941768dd68eab1bdc95884ca8e6f35642808de28cc321cc42b84ca8cab374c3b2875f18d2188c636442f8fe21bdc40d88ba811f17941e883bf0bc609f41e38349085e108404785d30ec61d7c2e283cd05fa207c2f386550cc21d5454587371bd6375c39a8c87037a1a941768c751ab2149408d801490570fbc3bec00d105622cc3b44755877e0f3417e87650ec21d7c6098c11181a2fec3768c0b0856301c307877c8e6f0efc1e682fd0eca1d84545826d1c060bac6228c430c123962330c3bf079a0bf43af8737151619846f587351ba631b239bc7650ec61d7c6048c13181e30345fd86a30c42399a330c3bf079a0bf43b28755151609b41318e0305d606f46218c3d0e6e126433088b108e119566fa8e2f0caa00c45d64bd191664c9a5e7cb2505d60bc46ae4bad9b5e39c4707811105d649525a0c5d300292c6660686ef18592c2639a8630955b1d8c3af8c03155a1a8c3508bfe955b1d7c3b18c03037a1a94612488591662212545ce6704da37c2423d27d0429211673592331ca920f665786ef19611ef627a83ee8efb379472f82eb1bfd10ce37986f103ad10be219842e8ed71dbc65286ef194510be2c183c7077e0d242f1876b1c8a38ec1e883bf0bca09f42178e428ed7179c3b585e30b060f1c1df83490ebe17241e884890efa1dbc2f2827d24b2302c60987351a951e2e72c84651c311df61e383bf06920f44551833f0bca09f46d3842f8e6a10ba3b5ce630bc601c41e383bf06921dac11d87ef10e621042f387650ec21724244883d18d631a430784248ed7178c6d785830bce1d8c3af85c90b8a0f441df8489107a179413e8e71183a308460c86a10d46065460b8bfd16d2057c29544338bc610cc71d826d1bbd10ce2f18583078e0efc1a485c908661dac3be878b1ba649443b7478b8eca1d8472c8d4b17be31dc3088c7a8edf1d843af8c6718da1bb4635443380e2178c1308583078e0efc1a4823d0ed61df411c87ef10e621043b78e23261210ca3b7c0710f1610a46a585750edd1e2e3b287610ebe108c63e8c7718f6189c3078e588efb2a8c19f876f84da36123b5c5e30cab39a41368df488671d840e08c650dda3182200c07125a5024e19f8e44811f17442e787650ec21d7c1e985c907a20f1c1df876f01562f4414080930e161c249a7808f00ea10e421981030362096c32a8401012630045e88dea811f024c600808f1bbd10be3af81d718561bc4609409387a21dbc05583bf17a20a043b2876107a617241e3834901261e2c03a810303621dac21784390caa) (q (ReplayFast.packedGroup 6 0xf7a9bcc67509b14dd607880a085a30b4434c4d379a6e132a9b9c24b1e614dc623292c524154dae2598668a69f04548395349895a19a29a3c429267b4b3c26453358bba3eca996c3ed07f60f7298bc02507d94bde301932aa5a71774884526b86ee1c426a7c5711a9d18a69ad84c68b6b01c499644c3805a0542004c5b500e24bdc2ef9317098600243148d3d25a61fbc71f926b08494b4e69e826d00e208dc3068c2324d7119483a4e4585e200b410a462984da01c422286190c1608dc3f487ef110a487c722862a8013130c03884ff24d600243f78e3f25a6109a004c26d09fe49ac03882370c1a4b4c91b883b107e18a490c80090046132475a84db179149ae27f844507be17742799108898709b4038926b09861e3c996c4251846210c30693278ef608da3c7c4070bce1e3a992c3dd09e63eca991c40907b91fae20183f4898701c422286190c1608dc3f487ef110a487c31584230986136c20383d88e1f179c3f5470d8e1e17543864629a41a221410a86a70c514c5e2ef9317220e177427f912d261234f483e53178bbe17748969311880e2d3a985c271046d4bde2da80710bbe43a497b90e108ca13fc2ee90eb2612109441d883f244a48641f7929b001249042635309888a2aa297bc5df1b6236cc2f3840724c60fd494592b789520f6a935c4f524c7179c9314dbd804a3a526dbc46507cd33463d08150991f0bac64848558f9e0ed22dad26b19a2092c2da8c8f0bbe187c37588550bba18646db8db91a7a41ca6dcc071022a0bac6489201066a1f6c692921f1b4f0fec6d34db78c06178c130822f1b7236d46db90fb1e6236f491292b307f60f741ed84ed08b217326dec851150e41ca6dcc031022a0bac15d8d6f0ffd215612482410c3e01c437590f1022a0bac42a92b7192121561758db91b7a01c4134885525a715c483a4cd1a4d616d464785df0bba180c2f192d30fd21fbc912920d1916487c5438cd100620fbc22e930904c24bdc90053098cae1ccc35692f785d641ca668c7ed24961fbc90f87e9191643c4884811505d63342969c071047208dc130826925a64bdc97cc571150e2144429922518b24acc6599236a5ef41cc01885e30c06187c375811505d634941fd83dd09b6131c4288d6fa44a322c6b783ee9a4b0bac08a92b30fba20bc925921911420adc45c84cb0d5a1aac18885670e8214ec40cc6d7261a23422dac5df0bc601c437584071672498c1fa8d5908ba11ec2438d2504d600a497b823b046e09041248619084a20ec3c8920d017e030410a81e1070a0bac17882e30682206440a87cf103a16d40e352f78fde38fc976ccb108493496692928a9b4f369c1ee52db84d600a410a52d3a56e43c2647c5e309ea498c27f85df00e243c408a82eb25a6186495b9277100a38fc212923708ba15c464752d3913a4ade19c9074a423484411b52b380620fb2950c84d10e94a6e1fd841b07da0094758526ba53649ac2ef90e125424abe2ee8b4f21d54a861fd841b1d6200941f6882f24322a1c838529b8bc6177c6d98db12523101c1fa83f708f64a2a946c5dd21d54a2e1ee85450b9949ce2a486e8a4d713fc93585df21c149ae27a85e324c7101c1fb525b82ea016292cc2571319495e17e832102c5494e263925187f6490626d83dca47b488c11b523b84d608da90ec4451c8b108c1ef84db098538d61b887309907487c71f85710226320a711c217040938760158467247610926e9c3db07be0fec26d83ed24f222e26e6c777100a0ada6d3c4db1171368e4498cf89b3f19b430187130e221d2439483d49b13155c09848a5914a4ddc3914d7b805e0fb26b9c4ff0a0640626b7c45d1ac31ab439986569abb37342e64d598ae20fd41fb845d09ea353e21492cf150d34f62b88a871a6f4b3c91b4d2986ea1cc23c7c45d07e9022600f80db002e1db43c7808895c704540388ae29a470ce444e4d1d8672346615c82391a270af411e82089a23180c2f58c8c995b0e246564d0b82ea04ba67ac87d11a9334633682bb066222fa661cc6907d932ee2128cb387f632c622283da97a32f443b448cd80562332657c84f08e532360f5932a979f08f49534ae38ae20ce421482bb1523201c4214a878ae24812466c46707dd23060268104917f1ab426587330ab61c4a3e8c1db0fa122a62528d7a913f189c54848978eb222fa3cdc1df0f3522262c6930a91030c7c99a47d5805e1f5235bc5930d6d21fe996932290f714f45714879979e037243bc75b150d0ff624e83fc90e7077c646486f8eb232ea414c1dd26791b5e3ad86d68dab1d6c36a41ab83ba06aa0d4c1dd03511cfe3ab873e8e831d5c3a0473b8eae1cea39ec7570e79039e0f080e68da71d6c36947218eb21c82076c1e101d903a60f080e88cc71d74331417383be05ca0b7c1df02dd05c60ef81708e471d64391471f8eb21c7a392c7590e49197e3ae865e8ecf20a43b347fd90521ff23fbc8290fed1f1641487c4903721fc43747cf90fe1f3a3bcc81b0ef1201e40d88068f73206c3dc47a590361e923dbc8730f6d007644b801c909b225c42647fb912e1fea432c8a910c920d64548834901f22a4407486d918221b240bc8c1102d21ae466886a8f6b22243da478f913e1e3a2e0c8810b8121d643d85c0904b21e42e0482390ee17023c3c8750b810ed641283b48f03208c1da401d8f02) (ReplayFast.packedGroup 6 0x178c004860303d601c4995939b1ade00c49d64d118bd60fd2687c603059a369c0044d0d9a1e34341ea4bcf9b2e36541ea46ad88e60bbe4588cf8859b322c16682ee8d57008c10887d724462f3a177cd11001201c46e18db92292085c10782110fae1f6491188a1047645ec27f86ab05de0e043565149801234440388dc31b72081411e82370fd2483410a82ef05d61aac8bd4db980624e52688cd1100112f3e5e782369a2301c46e1931722910b3664582cd1a22178c00484ff0c0607ac37592f9265617746dc90a0a76b19b49d4c6930e214a9e0f592a69a23178c004860303d64cac2ee93a8859b322c68882cc9c0b4a3c11b4d118bc6002430181eb00e24cac70285dd22fa0454175820f042e34429d9c2eb056d083e08a82eb041e1f5c3ec9223249608dc68982b6a7630bac68853a78bba3682166c5e30c0600240f58071265638141664d11840e081415e823d056e200c11b42cd859a421a645cc8b1a224e9c004915b2366464401880712756430a9d7c2a90cd14e9e6b793a70062178c301800903d601c499593ad8bba464c86293ab85d64e1408883390ffe2274906823d1c46084a9d3c0090c06369e2f181eb265617748ae4d6f8bc6180c00481eb265634962ee91b4991734446b79395262e09a4355c4ff0dd6177435592f9213d1aae08a8da710a24834645803109fe0bac6928dd30d5611142b38d36a62f13fc8478a871a7a21442228cb1244a20241fd93171d994e5600490ad1a3a45ea6b7c0090bba4e9c27f85e30c0607ac375932b275209a40188d6f21422a1c69e8851088a48949ca83da9adf13fc1758da71ade21426d3c4ff1b4e34929d4d1411a3a42429d3c5dd0bc6180c688800903d64cac8be8d1d215d4e9638e858b104d36c60158db0a73f00b410944c3821e140c17884c2a72313fc9594d11a72234447258e4d22b609ac7f4870f24c6101c23e928a9a230024688939b8bce371c59c9263080e0f742a285dd1c9e17329c8c00900e24e446e1c5e703d6108438792631b86101c27a883f07ba0f6c90c84db0952131c22d848d021248b29c8c00900e23444702c5e71b8e2ce49318dc3080e13d441f83dd2432136c2a285dd117238142e65303a6061d029bdc4db09914a6e32882af01a50b3668e9136844b08941668206859f089416782069b7f12d46184d1d822a01c464187ef100a34726ddcde10b993586421877b107e492c1f3c1111a3900262ee93910012177c1f3929b0b6a11946dd8dbf1ac14c9e9938842a537002408c83e70bbe00249c8826d26f6177433a807121c243ac23284e7084a135441d84f5244a4a6c1ee537b8bba11149bd90eaa723177400485df07ce4e6c9c890ea8013177c1f38009273e440c23285b504da43929d1d309084a20ec91283eb27430fec5a745b580e216d430586190c5608dc3bd888ca73f177c00490e507ce4e6e038826d273608dc30c878f0b694e6e03887ef1c7e179c6e1451f8a3e4d541fb84ab27354e76130823aa7370fdc20785cca733492c3b8539782161de29cac3fb07d94e4e389938b8e120dac398538186461ba2976cdb30145371e23d87ea9b87101c97683f49b63119c65d4d5da44608e240cc2390d53200c15c43e780e2177c6ae8db10bba1aa433a83e7220e44b42738dc30ab641f440c84271b8b11141ef4819903220fa6e1cdc1105e41f440cc81921f10f9e2f183e69033492c9c246ab8062480410982690d5a1aac29f8741063220626e0c4d109ea0f741fd92b287cf30042ee83e705d636d49c590fa87cf17743018c011b82371433a85db00e20f9c416882f1066488c92588a12506370c90084f504c21ab4399865708ba109421486190ab64e0411c43e78cea180c2ed801300e20f9c213855b1b8d0f9e33a86030bb6004c222844d07be0f6c27383e71e79371e33a92b49b8b19d430185db107620fc912924b1b8613d49598d6f07f60bac94890fa9b87004c33a84d509ce43ec9c2907e9b8336ec6b0d38b22111aa62ee8db11aba177c00480710dd644748818dc71b86447c30185e321ea0bac9cb8dc1105a20bc419922311424a0c900826127321094213845d0d5235826e0c0090bbe36c487a8dc1272a1fb26e0c0090bbe357488180711b6200c42ee911f223a178c3019397197643d41758dc31b8e1bac9cc84270d5235bc3ff9392860b2714180c30507720c02354c46308be0bac0188dc11b8a01c427c907906724e142b1823904761ffc43e8241049209a49068c8b11aa0ed4109874106321aa29ccc44507be0f6c27684130b9932ee65d83eaa72f43d441f9395a4964e4e83c938582220ce493b4d6f806248346b7920087cf180c600867507f60f9c959845d09ea135427183d7270a176c2e68011096e12e432880a501460a746d9c37304ad35be1308d6e9b63177c00490e51b6236cc2ee90eb2717139c1ee83df082e33f29c0c3310e250f9e1fd83e7085213d49c04d5da716177c6ae529189ce0f726aed2910bba179c6ae912d2723139c08e4d5d9802101c1fa83f707ba11ec28884e71ab94e3e2d087d0a703156c9c0538d8bba447a948c009223a17ac6e18dc725214e2e2ef90e9001243946d88db30bd6101c1ee83f509c611ec2e653898bfa17e419686e8a70f0fec1ed5385879e0f140f281e904ae02a29c0c67526f24df600985daa5db1174976537b89ce))) (q (ReplayFast.packedGroup 6 0x17241f48489002618346fa8583089e326408b8119184e20f2306c0931bca187c04786030bb619c41668df087d3024c04787650ec617ec2fc821707f622ec0f583e917961b2491681190f16376c2e285270e6e18323c5c093023636146f18d1d1bad1b266ed8de507a20efc13d8d2d0d92119c56b8c4a87d3376c6f283bf07a2024c1f4827b1a5a1b242338ad717ad0fa60498de517ba11346818ddb0ec61d9404785fb1176089c66f80250bf207ac03883fb245a1e2c11b87e90fde489490f811702321cdc6f1921d07d11e2e0498de517ba11346818765011e1d8c2fd88bb044e07ac9168ddb19be00943af82610ca6045c3c54bdd9bb61d8c3b2808f0bf6024c45d822719be00942fc83fb0ebe2f7413086531bd6119491c93d697bb024c0388237264e1fbc2328e3f1bd648dc93f86031bea15d46c248bb8eca023c3b185f90bf60f441e6841b0459210628482f10fb91e2e45d80930f1601c404787650ec61d843af85c909122f5c9a685fb0bf2085c1fd884107d620b49118c59047210a4198855b08661c346fa484184da21025ebc7650ec221e460f48bb812601c404787650ec61d7c22e86530bf617e410b83fb1176376c9a692aa917711945eb478b8eca1d7c70c88bb08ba194c3c548bb8eca023c3b185f907f63794038875f18a20fac9b1882d0c9e180c9118c591176398a43cd3270c1e306a362d3d327e118361e683bf0d8a0c0c5ee8879184a30ec3068de4984b0f341df86c5060621e43b08e19184a18446294c3b8fba0bc43068d6a97bb37c471587f10fb92f5e6f5884190822f743ee484189ea1b145eb40939672024c1308ddf011e1d943b183d1077e384c13e80310bf617e4628821707f61174108927f0fb61754301883125664fd427a8c3b1082359408d8d938b061362049cddf011e1d943b1875f01262ce4709803104da17ec2fc8e3b042e0fec32786530baa11741f588332506084c16e86c31c860bac6fd46c58ec61d7c1e683bf05f61b12049cddf011e1d943b18b391c2600c42fd821704221f5c9118d931802024c9154c3b89ea14042848e331876390a5e2d22d1789504e29182fca82331ec0c28b4aa81f0b7436152b582324ad25d6c575067e2eb23cfc79f07fd503603480bea81748941f554098366098406b540781ba183c0eb54058e6a1d52a01cb8f16f6050456154018dda2e62604c65518114ffe03a8457087d4ff6309861118c94fee0228156a7ef0fec9fb53f98e3a209a9fbc467005648e49b24c178b8a149460b883d1cd14fd604787630ebe1b0427a92b31bbd4fce30d82369ab301bc6ac53f195ae350a9f7c07304b54fb639a8e64a7d7071c3c485c099731bac3b28761078e0efc2c18347197210cc64053d98eca1d7c03893d7246e1174219939d0ca522ee9ec87650ebe01c411b88bb08514fa61758846a7cf01c494bd29727ad4a660389298a4bb045492e532780e24c9c2124cbd8ec61d8465e86ef18f121064208e12a7cb023c3b2875f07a20efc13e827b090a19323b7c3c7077e0d0c3b74c618cea3182217c42f04754f8e45b87eca7c32694310899ea7bf38fc2134b198eca1d8458c4c298ec2300c3118c2918154f769bb8822a7b7328c61c8c349853188c6145235a46a1fba9ecc43304714f5e038842498531bbc6144c0d9bea39c41758e0e981330243b2875f181a304a044c05f0111395672a87351cad30363108c0ca7ab018c44e4d3388d6119469953d384e209b469653d19126234a9e7c84d11a54f360318236a7970cec44e53c98c961d4a1d7c1e110ea20943c187ab01d60ebc0b94101820604041558058a78f06c41b78130a78b0da40d853c386e6096a9e0c2a30cd14efe1ce81d4a77b1df41f553bb87f617f2647c111191d4ece1cb8ec986420bf26ddc2a1020d3586011802d1d313576232842499770b34004820f1b764eec65d913b04da16d42329176997701c46b0833902224ecc1138cbb04da323a65dc071228a3b242328025084a32ec30c8d5d10594eee84593b121514ece19c811127794ec613692d588ca16d26ddcb390e1e498c203845d07ba0f6c2da8545095209b46dd4dc383c607a403980d0841f002416685dd041e01c430f8dc32762085c11392d504da16d423290971daa320c01193baa5ab0b3403892d4a76301c4102823d25aa09b42da823708ca1fbc6419096a5ab44dc27f84651a9e4212107c0710c3e370c68e93b1042e089c10793b31d4a421c416802509fe119462c92d51ba54ec603881151a3a081c9d882d921214ef61028207047a0af440c4c8f8672323a9ddc7db0421083e136820ea76309b49d853b988d64ede13885b4a767421c75284ff004a482a9d5c11527654e6e1ab93958e46388e9bb9320899f4a3c11c42cd899e388c16680090bba19d49ca91a0899f177471182cd0cea00240388421099e4e6c6b093b7084e156c64491c32756419408d92b4a75700bc9d5916aa76f11149d6c4e907bd4e6e2ee90d30cea4e56273931787ba0b6410385f70d31133e0f5870f24c6101c1ee83db099e12a422d922d091945261c983429c470b3433a800903d636e630192809b4f07ac2ed4d9785da043415d4d0f85e23e02645c23d1c4506763b887b503391aae0e980d6859b002464582cd1a1e456c0f580710bba47b46b78217044e1aac77a4d6f85b2081a687c2cd1a1e) (q (ReplayFast.packedGroup 6 0x10ca0dec09301ba181c93340dd812606f42ea87650ebe023c21980dc838300ac1f540dd878e0efc1a281c103ae03743c584bf0c1209046ff43d18ab6117422141c1889e1d943b083d1078e0efc1a286550c2a37fc19d88450c2a113c0de81c11bfe0cec3c581150cd6396c1e383bf068a12fc37692690b0232f230ac3c7077e0d14227881f0ec61bbc049876507a20f1c30b861517c2318c22b825a903f18243b1c1bd03821d8c33585dd1b911d8e54b8655837a0704335921a8383195473381c10d461a8456b878b097e113c1e383bf068a207c9af855b1672305a0e0cad70382195472c87630ec20f1c1df83450c12321256bc44f0caa2b5a0e0c655089e070456bc33b1c05070632a8e670f16113c3b28763078e0efc0e086ed068a207c63f86a1164907063b28761078e0efc0e04655889e024c3b283c7077e1cd472f8345103e0cec56b86ed0c12300c58c8655085618546314b1987a20efc22787351cbe2b5c30483c7068a09f458c4ad7889e207c19d8a97878e0efc1a287650ec20f44422cc810c4609f4608478b837a113c54b878b0cde19cc56b88451cb21cd472f4ad7a7da39aa422ca97037a1e2c339844f103e0cec38b8844903f207c7014845878e0efc0de878b068a19cc54b87650ec20f441e68c8104fa0bf46088c450c462f4a3c5ca97037a3924422878a952f06f422781d7152e19ac3398e510e2e392254bcbe9152d21163358be4903f1cd4706478b9caa39323b5d411176d10de0c38b368483113c6cd833d048106f6049808f0eca1d7c0de860508674f9432742419b36113c3af8e490b02301a11acc8b046906f612081bd1cb2113c1e883c7077e37fc1a2833b04fa3022120c1bd089e0f1c1df8dff068a0cec12044319822304c3768c0a84833964049808f0ec21d7c1e883bf04fa4d8c609899318221bb42ed8437185106f60de844f011e1d843af83d1078e0efc1a282410862176c0f5825712f62634377898a8863113c0de83c7077e0d141208093011e1d943b1876107a21814701833b08621c5c732869708662f84305d36d04ad10ce3048431837a024c302844f1c060cec1e383bf068a09043b083d117c6096c3b0844f06761d94640860b08ae024a177d3d119f1090604987650ec210cc3028e03067609043c58c8127fa10b4218876b18f616743b0876519021264049860508424a7c6088ad705de11c23c5c0930eca184430d80dd18c61bb42188c028867024c04787650ebe176c0f593e50c9e372a0dec44f011e1d943b083d1078e0efc0de84330f16176c0f58257068a25ec4ee861113c11e2e22781bd0f161bb45f3478b83ae113c0de843301261d943b083c7077e0d14640862118d610b4305c60b18c907061a28c80837b1774227808f0ec61d843af878b0d82207c34a869709b60af40de8e0d0676497442241bd811e1d7c3b186c10c3e024c1e883cd077e1cd40e082fd04fa06f4216842b144a176a3c5c78b17d2113c2e28735108a12fc59c8524903f113c5f88e6a8f1713d4227808f0ec61d7c36182dd0f16381c9b08b1b1ca11e2e3b183c7077e0d1430f876107a21a5426d827d16361e2c2c0881f18152c6658c80dc8f172c6c30f808f04da47fc62e8dd6889f398c3c58b391c5e398c04787650ec60f441e683c7077e17e41fd85df1ba2106c9198bd719e2395c70787db004a113c4188c1907d92f7622b880897af1d8c3b2808f0bf6085c1138df519e2008c10982dd192e3032420c84117d92f2e12593cc978b16b41c6934296bb0e343a04b0f8c42188c9934ab791961d02551cae716ba062c5ab48bb899a15fa43cc5d70bb24992420c60917d520f605980b1264d1fc607780548f171774736477f8f8606a239bcb0f013a297a364c1ab186a194e3c187c08383501c0e046198636150c36a85c999f2224c45540939672024a227c08f0ec61d8455b43e985d200b492a40c9916a1bd2049c3e90192024c04787650ec61d7c1e883bf0bf617e410b83fb26ce160c227826104fa172422e864d0baa194c01882110fb61f5c4188e3f24464acc27a931f0c3239c460c884109b2046c6bf46198c32366c03886c5867e08ea30cc071046e18649ec46538ec238647178d8f00e20cfc2ba8c7b0476300c3f7860f27bd1726227826107d203246288e190d8a38ba227c3e901924d9c2e4844f0c3e122440f8c08889f0fa42c180c926ce1d9404987610ebe113c22e86531a9639647348aa30e6d113e3b2808f0ec617e41fd88bb0bf6089c064809300e2113c3628ce91c32366c01185752511113e04980c907d2113c45d8765011e1d8c2fc83fb00e217ec10b81eb0ebe39a47178daf0c9e00c42ea83eb105a20cc62c928327ae10a410992450ae20b749168e570d86046c3f846c5812603241f488bb0eca023c3b185f907f6160c2fd82270d8a20b49b387610d920cfc2ba873798f6182460146c999b2363c01183ea8d8b024c064807126ce1d849118c5927ae10a4222940708661bb411c93fd1971113e06480930eca1d7c2e483d1077e122c13d8653089d183667c8c3901d5113e22783d1077e09ec3b287610d8a314460d8c1f1c32184443c444f812634cc60a8d4287d33004064c5c907d2122406488bb03d61832064c44f0eca023c3b185f90bf617241f4848b01260f441e388bb03d62f14916801504b60324065877e889f) (ReplayFast.packedGroup 6 0x7a40f380548863016c0218cee875f1c542e383cb077a0ebc3a9874f0dd2180c3368710875f0d5c3ac81e303ca2bec1bf81e914b21dac07281d90b960f3c0f3869f0d621abc5918167027a0c346be87450cd22d1c14d8339103a203417940e5877a1bac1d7874f08621ac435780e5067e078c0f38167078a1bac3978b9118f631c4620814b1ad21c5c36c8d7081cb1bac1de874f0d3e1d441e2872f03c607640f385650ae615b47218abd086e1d6407281871586500c5c785370e332094432850c81cb1d640f181e702ce07a40ec81e515de293c58f8b2f027a0c341c285370a1a35a443488610e324dbc40e878701ca05c2721c1e303ca3942218c3af078a1bac39781e303ca10c47218e51832a062c3788b009c871bac1de874f0d3e1d440f481e5166a390c5618187149e129c24d8b330c722caa721ce431579393e0f481e314ca0a6c5c94b3583c607945ca8187166910de0f181e5086d2b0e0f481e314ca129c24d8b930c722e2a55ec1e303ca079c55e81871585390e2b6856517e7076433c44318dd60ef41d7874f0d3e1d441e2872f067e10c2564c61f03d2079452c8c5309362d1c31c8b3e957f06142cc8bb68ed7078c0f281e71592061455f46798eb60c6c2a1930e8863187c0f481e303b207940f38b91153a31ec5988ad918f21d642cc831b0a861b5445588ad1126314c63b863918ce16ac24d887c875f0f14375872f03d2078c0f285cb03ce1efc3ab876b1c862e4454e8c7b16622b642d685991c9e19e4149829b052e0a345f98c77178e10c49d785f30bea18f463c8c5f18ce150c02284a501660eba33cc1e516620f14375872f18f616641b181e3172216b41c681e715b207a454e875703b2394464988af1caa31dc33c8c790be2317c2528541104d19e61e286eb0e5e31ec0f38ad90a8619e436b4e5583b2324c44d81e918a62a72728c1e3172216b40f38ad903d22a743ab81d9062e0c6c5e38c790be631dc25385f719f2317c44c854110f9393e1e286eb0e5e078c0f287bf0ed6390c2e583cf0c3e19a463b8623086239361e783bd04f9392607587830f010bd640e880d05e9391e09e830d10aa072a3b5c1e303ca1bcc377876a9c87078c0f286ed086f10dc5cb4e3b9b2233ec2268d989c6709b46474db788ca0f741ef83fb088a4b146db4e2f84a606f2715c39f0c8e0a0a70cc0692475384e085814c9b9f38241628dce9c1f1d3c3b087529c1b057c0e94e0780b20412701c2a7020d37fe27681bc9bf704549ae4df5a6ae2c6c6884df180da1de26f6c0310ef1353e0378d4e981f0fdc25583f88f67303c2b987b29bd7110425484428f53018c3d44de588120fda6f1c01f08d62fea6efc8430851376e12c897e9baf181c9c94dd1880a0f726e5c4a90cea4de440f84d69b93138c1ee4daf8c0a110a6cfc4c925621bd26cdd38707d531fe1fd8c7e9b1f140ca024d8583d207940514d7f8796078c1de81e702c2504c0b14d6b8e8a4d626b2c06319ed352e281935e9747078c0f38ac502822e8a6a1c4ff0a0235da699c50105d24d7a696c5dd1ad1340e72785dd1c8d33f60f481e301a133c60f481e309060342674ccd903d20794036806317ee33ea66fc07100d234d2570c1e303ce046c5704cd980e201b46c84cbd8db21a5a65cc2e91bb132de0d481c719361eea654c7ab114d32662d6838d0391325e1b18722990b1b642ff4c81a7320aea63fc1e903ce085c021805b199d31ae22e80d098cb136c15e8134882310441fa4c6380a6016425c8c30948729ac09e8a4284bb37741788d6284b309641e1825c98c300ac233882a98bb01640298547097206f2629c29b094e33e2628c39d0c761d4a0aac31b0a8605c40aa80ea989b02c41c481ca98970c6c3694c458052007c7624c3b82263132614c45707b5094e2a6854507ed0946128825301b9309e1cd86bd0ea530961b88ca8983f01dc241843e98331814242843e982f14042634c15897217f2609c4b90209301e6038c1308d611b48ba4c13a30e119c8bd4c0d87420752604c67d2085301e7e68fc508ca3f1a601c39f2791300638687130cda1cc25f8c39b0e9d2fb61ef83db0a9a12ac0de4beb87ea2c6c1fc4be98ade4d1a5f3d3dd0e452f962f586508f731ee44214be3840a0db41034be18ade132a5ebc4a909192f4e2b78c74967315f49bc4b25855e19a258dc54706952c6620281bc95bb0e640af81ce95af0a941b380dc955b01a43bc4a9783d2078c0f38add148602cc563484582a20fbc3d28832903f15140de478b8bd21d14360476f8afa11023b2c6b32701185e30886168ec7151426685288ec3180c2f1932a8b7b16e42dd85bd0dde0e049ca475f8236148433984d4843b1f9464982e704391a2e1bd8309264119562cc80870c3606ac44a87248c6b0c5433e86d28c2f0a5432f461587361af43a745ef86ea1cba2e6c5470aaa05922e2c6350cd1147e334872f0bde180c227d32b0e6110ce34583710bb6180c39743d58ba617ea1e6c671258d0f1e05380a3054e0412047c08f0a3d0efe0478d9e869b023c945434b811e33f21a2c08f196d0906047931483af023c9a041bd811e173206ec08f07a9024e1a583b70699023e06e81bd0cda023c6008dec811f177404780dd0126181c3b78c610b8a0f341df8e5f16724d8c9f282fd0a4a2ab2047c09301ba181c3b2875f011e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7449385a1157a076430f86410c8e192c59580b3074a06ec59a8b070e722c7c597813d0a6e32aa0ddc54303750e960f28927078a162c2c38b37165a08363448730837707a40f28a4f094e0a6c3ae81d9036f21f444c8cf8806b07a40f28157030e293c493818f03262af407281e3074e0e340dd81b707120e143df8b11163e213c5838b33166a129c0aa8035008600e43bb87db041a39346f987451639055e0f181e5074a2e440ab8c77075e0e341c487bf109e302a1d7c1e5074a2cc40f18b9113b6172c1e7815718ee19a40d2941106c6166430f81e715b20ebc63c85430636113c0f48a9d01ca07642d887bf0b5a1d0446a88d710fa324c24d828d18ce18f460545b18b960f3c33481e9153a078c5c881d9109e18e46058c67051a16ac24d8826837f16b45ae41a7914a1b5a0d2c3c50e5e1d84398415783ce0e9456c83af18f2150c18d844f03ca2cc40f48a9d03c62e440ec83c5079e0a6c25385b128221cbc39881bf034e0d6c1af81a5186e2f7c0ab804325ea2f1a0dfc9db03c62e440f2838d0ada1efa0d3c1bf094e0a6c41383b5034e1e743d78c35036a05ba0dfc29b037d16c614d854306360d8c2d881bf837e06e42e2c3b50f5e05ba2d8c3630b32129c14d85430636209c0db879a875f113c1d289db03ce2b640f28b3103d22a740f18b9101ca171c1e581d9078a1dac1d78317061a0c4c5e38c41186e17cc5838c770f7e129c2d685b10e621ba42fb94110d3e317c2cc8541178916c60f38ad903ca2cc40f18b9103b219dc348868f18de50442c9853d17cd113e1d289db03c62e4407281e5078a172c1e7875d0eae1d646668c770f7e504437d86690c6e113a1d7c3a50fc21dac1d781e715b2079459881e9153a078c5c880e503b20f141e783b52642229c3ce87af0b764ddc3ef8c5f0b8a2f1c021887b18de16c439894110be21664437822118ee07b4253861101da2f7c03d825e8b8b0e943f0876b075e17123f0c9db03c62e440f2838d070a1efc5838c408ed707941d28b3103c62e441e2835b06c630dc58b94108b8b079c56c81e9153a07641da85bb0bee317a2ddc7af0a8220322d8c6770d1a50442cc8722875f07a454e829705362f1c2f98c76874b03940f481e303b207943b583af030a0d545368951074a16c42dd85b90a7a14dc2a08543175e2ec45cd8bb50b8a1ce43df87e1157e324c14b829b16a617d45d94abf83c60c5c2fb8b528fc3171c1e581e311ae232439f869f0dd219dc3468ac28e73171c1e583bd0d5e182e70786e88b8b078c4a881e506f60e045bf8b070f7d0e960f183af030a25440f48a6d06aa1dac0ec81e5074a2d4c0218297062e17143df860b17661d74253871b06f62dfc5838bb502ae0c5c14b804303c607941e283cf00f601fc551817304be1eb40f687e118651c6e18b871a8c1707a40f18a6d03b2172c1e786690c72213c5d280d516d6126c653837d198a39222e2c76b062e07a40f1818514da0d540ec875707021c6a1d2c1e3075e06144a881e914da1dac07281d903ca0f1430585c5074a0c3418d831316fe2ed45bc85f31766129c58387bf0e721a7c3598bb10b4a1cfc46a887d157e2c5e34787308e73078c0f2818512a22c1c3df81e914da129c1aa85c703b233049c08abf176e1c3433b8e6f0e462314463889310fa1ce46294b078b8e0ef43588e0f270117161d7818503c6254407281e50b8a0df41bd838116d62dfc3df884f17662c1c5db8e4d162e2c761e583bd05f92c5e3a286098c123982583c3c50e5e2b262b68730909f172c1e7863b0cd117161d781850c1607a40f18a6d01ca07640f283c50b960f3c427828d05362dac5d985c50cd217d430f863d0c762e6c5d287bf180212942d4872f0e822afc67a484f875e061430581e903c629b41aa876b03b2229c3d5880d1736213c2fb8bb495871c8c5db484f875e06140f1876b03d229b40ec860b06aa229c3d5880d173617d45d98c93119222bc1e2884f0e6219dc36b484f875e0d540c280e503c607941e283cf157e2edc43787230cfa18445bc92f51545203602281728c17078c3ae875b176617cc5da43af83ca0f140f383af16961cc430587f98d1e1a3409a471b80860a5c65481728c1707941d78b4b0ed62d2418d854303ca2d243ad83c50e5e1cc4336867703c62bec1bf81e914b224c40ec85cb079e1d8436b8669115e2d1c14d8c9306a60d445858b1d0ada1c4c2e7860a8adb0ef437d8b4d1c1d0ebe0f181e515f60dfc0f48a590ed6172c38a8357075e2d2418d85430ada1c3438d8293051a0a6c5858b17168e18ec9d7471b8e2a1c342a1831b0eb207940f48a5903c62bec0ec83bd192620741da88af109e226c3fc87af0daa1a7c3a9861f0c062b2495c8711168e19d431c863b167e035458b85ab016611cc69c827510e64be4238456d83ca078c07283bd1cc215b43a787bf03c6079457d85ad0eb207a452c81d9101a2d1c14d84a71926209c457871b0dad20360f181e515f616b43ac81e914b207642e583cf0cd2187c3a088d111aa235c9868c930dae0a3438d8b1710fa18f424d8b3e8adb1d640f281e914b203940f181d90b961a7c36a88a3115e232c6498293051a0a6c5858b17168e4ebc31d861f0e7a1efa1d7c7150ed60ebc38680e503ca07a452c856519de01140218b3b0bee2c1a2b2c1e903ce15942fb80528acb) (q (ReplayFast.packedGroup 6 0x15ac2b4859d15f21efc57a83f103ca055c01a818b032a078c2ce8af50b3e1efc48d83c50c8a08841ab835116022bac2198730844300d40ab81950316078c0f2859f0f7e167457a864b15d20df430f81e71576246c2cd8af90e722bfc18d81e9148e047c57e81b7894e0a6c0ec92b882e737b4419411f82ae00d40c5819503c607942e583cf0cd2047c2cf859d0f7e18e457a411f82ae00d40ca818b036e047c0f181e51236172c1e78669034a2c041ab858b0eb207a452381e7157603942e383cb03b221f42e088c726de1c8c33b822115e201140b98aff0be61ba402d8cef0e8a1c320b9c1e303ce079455d831b02e508860db81e303ca07a452381e7157617c42fa8aff15ca0c6c0218172836f078c0f381e5157615042a18af10be22bfa08fc03503c6055c0ca818b03ca246c2e583cf0cd2069458083570eb2187c0f48a4703ce2aec07281d90b66126c2528af515e206ec31e85f10f7e2ba457f8381051a0c6c981403582ae03940f481e303b207941e285cb079e2af401a8aef14ca25141d781b7166a0c6c08f85b3094e126c2528b9317162e1c33481bb0c7a147c30f87bf16ce10dc1c5828d06c64c0a08fc157157a06dc59a854306360ebc0f181e5006a2bbc2c681e914ca076408f87bf0b3e17049b78221101a10c45c380430bea2d42110c157157a06dc59a854303b2078c0f2803515de16341d7811f0f7e167c43e8899115a0c6c0f48a6517261b5c2ee8ca2823f055c55e81b7166a078c0f2803515de16340ec83bd023e08843a9869f0cf108861d78157157a06dc59a854303c6079401a8aef0b1a076408f85c126de1fcc43e88ad063625140f48a650aca2e2c227884f034a2d9c36b8437051a02d433d880d01d22e341108b86889f078c01a861f075e055c55e81b7166a150c0f28aef0b1a076408f887d1132113a2b2c61f075e055c55e81b7166a150c0f181e5006a2bbc2c681d9023e21f444c81bb089f2e4c7278cf888634dbc0b9420d8e8a171c1e285250a5619d408d8711041a135a1f8c7530ea21ae435a83f10c0e176a1f8c5cb09121474718411f806a078c0ab859d171606ec2cd8b8f157a06dc59a8543063625140f48a65078a172c1de811f0ea61d4434f86b50daa22b42dd8b8707e21224303825f969a069e3988710823f00d40f18b9302ae2af40db8b350a860c6c0f28aef0b1a25140f48a6501ca187c2f181a518a610dc44c889106c61f0c9bb81a710de19ec33e860f0c222e345ba8b89023e2a8a0ddc5cb079e18e433441b7875e078c01a894502ae07940dd825f036e166c2cf8b8f0e721efa1d7c1e3006a251407281e5078a1d5c3ac8ccd0f7e2b245cb425f83c600d44a281e502ae2af429e85370a822e345c78b870e721efc11085f11c9e078c5c981bb03d229941e783bd0bee2d4402180ed0f3a226467c861f0c4609f45b3422183c607a453281e515de02041eb8b888377078c0f48a65094e12945c985f1170d06de0ab81e303ca00d4577858d03d2299455e81d910fa208c2e088c70fc64aec9b781b7172617cc2f88b51170e0c5c40641b782ae078c0f2803515de16340f48a65157a03942e383cb078a196414d81b70cee1cc437484370bca21bc307861117122a8c0dd8b8d023e2dd4189880d07ae2e1a08fc1e303ca2bbc1b1822100f6047a110c3c5079e097c10183d70bf906ee0f181e914ca079457783c5079e1a144148b7500f6097c0f6820316a2010c18b8220836f078c0f28aef078a079c64b8b970ff21cc201ac15703ca0f140f380350e6206dc3fc8b34836f07940ab8187037616840f181b70f7e1d5c1e280350e6219dc3978c01157a0c6c2a185cf0d9a07a40f28a4f1666129c0ec85f90dae22b443e85890b0e2ca41eb8b2c806b07a40f28157030e293c0dd8b33094e0a6c0f181b70f7e1d5c01a85a1157a03940ec84370e1a162c73083af166a0c6c2a1882710fa1c7445686d6875f07a40f28a4f0aca33bc0228043164e17dc58242ef85de1d021d2c3c50c0630020ddc1e303ca06dc3df8757006a07a40ab8187149e249c2d08abd01ca172c1e781e70cd2187c0d28741086e1c3446888d511ae162c730930d03762cd42f985f108622c120ddc1e903ca293c0ec831b0a861b5c43e871d0936324c595828d0c7a2c420dbc03503d207940ab8187149e249c2d080e50b8e0f2c0f181d90b960f3c0db8b330cd2213c31b86390c6606945888b2b01aa0e9421b828d0162126c69d8d4d0eb21d143b08d490dd2351459a86cf0da24fe20dbc1e502ae061c4938abd01ca171c1e581e3077a079c0dd81b7166a2c1c39c8b1f02ce04f46be87450c1506de30f81e903ca061c52784a705361d742d08abd03b2150c0db81e5124e162c0d28b368377055c0c381e503762c4401a81e9149e168455e83c5077a1d4c3a883af0d3e2cd42a1844f0b162cdc39886fb0cee0e9462586b90d76228c5978b1f1936052c62641bb806a055c2d08187157a07941e283cf077a06ec3a987510d3e0ebc59a8543089e162c59b87310df619dc1d28c4b0d7238ac35d88a3165e02ac58f8c9b0296072a227c157157a07a40f28187149e129c2d08bf2875f0ef43a981e903ca061c52784a705361d7449385a1157a078c0ec83c503ce2c1c39c8b1f02ce2cbc09e830d1ad214dc36c87311ae24e9421b41bb83d207940c38a4f094e) (ReplayFast.packedGroup 6 0x2f0c3a8861f03760cdc0f181e9036e29ca0ddc1e703c62b344ab830d06362e0c5838bc082af09840f481e308ba0c5a065c03503c607a41e285cb079e032c3978dab02ae19a40dd8bb7172e29cc3798bc3109e18e4227831716e106ee1e785cb03c60f14065872f006a36ac0ab86691b320ef438b8da104422e444a286ed03762e62110c1e3077a1bc43778951177206ee3a786331699055e5c98bb30de22ef2065c1e3006a36641de822101961ccc0ab8261109e2e9c32593c91b3a10c433887150c5a1c44445888d0c0e38fc3bd8cd91b224fcc2124157819608840f1815716d206ec5b641578196088408f803503c607941e281e7075e180c21b844f12a62e9c5de864502ae1cc2227c1e30c72252c0d28baa886f180c3a281e3198e171c1e581e903b2079c38a859906c61c4433686e9089e18e45c58ac514d210dc5d4444f86c616640f481e303b2079c5658b9314de2eec21bc37d051a0c6c219c77f07690ebe065822103c607a41e285cb079e0ef4334875317262e9c33884310e2a1c4430383af091910c60f185cb079e19a421840cb844200d40f181e9078a172c1e783a5180219a46ce860717262e9c66c848d01962db41d7c0cf045e01cc12d8b5e819736440f481e504c2032c6118445014638ea110c03503c60f142e583cf077a11741108433074a30043348d9d0c0e2ecc5df86271b222db42118281075e2e7a219c45d03d2078c2e583cf086619a442780d51a3e10dc53980b516e110de0f481e3078a1cc421b80b511ba069221bc93f0ec110ce0f18431878a254c5648bbc862f035418b422188ba00d40f185cb079e0ef438a870d044219a46ce8753176619c438886071b22108c2358b9f1a3e0ebe6e1845a84431c54386845d006a078c2e383cb03d21d143018da50e2219b46c386e90442347c06a884f1b062c741758b808443078c01a811f198e07a41d7822114ca2e4c05a884f16cd0ebe0f481e314da2ecc4278ca684430d8c2cc81e303b2079c2ce8221075e126c219884f158210c45b7443386c616640f181d903ce2b2c5dd84318a86208c95d81a8875f07a40f18a63109e29ba110c36303d2078c0ec81e706fa02d45388a35063632743e182650769047e01a81e303ca07a42e583cf12362bbc57d8a47023e2bf433481a516021bc46d5870d109e18e41d7411f83c6079457d8aef006a36642e583bd023e36741108b010de2183c3088dab15e62b9c38687530ce21c443038d9108b6025c218845d08d633f468f443183d2078c0f285cb15ea4c9c24683f184c2033a110c1e303ca00d46cc811f1b3a246c1e2872f0e6215b45818c010c46188430385b51b21047e0f281e903c6291c01a83c5023e2c0439783a50442191c32283af95d2035457a8317816a347a110c3c50e5e180c39881e503c6079c48d815788661a2409a411f8cb2078c0f28afb15de00d46cc85c707961c5437886111b562b9c38687450c061c442e8866d0dd2368457f867d15d6039665085fa806b07a40f181e501ca055c01a81950316291c08f8afd0536129c11083170c3e0ebc3df838105dd0ebe18b861f044207940ab8035032a07a40f1818b148e047c57e84a70eba246c0ec83c50862178c629889910fa162c2c38b0115ee1cbc39886fb0d110c5e0f181e502ae00d40ca818b12360ef41d785cf07e20c5c5a68752862f0fc433b83af0b9e08840f28157006a06540f481e30316291c08f8afd094e0a6c3ae81e7157603940ec83c50f7e30041c0872f1602162c1ab8723118e23242f3887d192637cc71685370a820c5c18687dc87e30ebc11081e502ae00d40ca81e903c6062c523811f15fa129c14d875d03ce2aec07285c707960f1439883f116021efc2c58357070210dc2a185e50dd22bfa1d7c22103ca055c01a819503d2078c0c58a47023e2bf4253829b0eba079c55d80e5078a0ebc3988b010b160d5c1f887bf0e1a0e04730860f15e610dc29e854115ee0f5c578443783c6079c0f28abb0b8e07643c3882711960c3418d873f15da2bfc34f938087e307940ab8035032a078c0c583f115d60f143988b0106ae162c11081e9148e047c57e84a705361d740f38abb01ca07642e583cf077a1d4c3a884310ce21c4441188750c0e4ddc3c187250c1e18445798aa308b6095c03d820301da010c57243f1806a078c0ab8195031607941e2873116020d5c2c5822103d2291c08f8afd094e0a6c3ae81e71576246c0ec83bd06260fc43a9869f08622094413930d06f618d45768b0715fd10c60f281e303ce2aec48d85370a862be439c8afe87e3055c01a819503c607940c583c50e622c0408f8afd01ca1c3430443af844207940ab8035032a07a40f1818b148e047c57e84a705361d740f38abb123603940ec8677075e2c042c583570e46231c43e853d0a6e150c57b8af915fe1a4439c8aeb0f7e0c4c2de43af8cee08840f28157006a06540f481e30316291c08f8afd094e1d740f38abb03b20ebc347869315fe2bdc18d85430b0e2e821d7c3c50e5e08840f28157006a06540f481e30316291c08f8afd05361d740f38abb01ca07642e583cf077a2bac1a88313075e1efc60083810c0e0ed4649879d11ae1d043118ae9050202ac61a807b08b6096c579808315450ebe0f281e3078a1cbc336891b0df6176a110c157006a06540f281e30316246c1de859b0b3e))) (q (ReplayFast.packedGroup 6 0xd46d583c50e5e02b46cc83bd0ea21d3c10680e583d219ac072420d8bd202b401a8d9903d20834072cda10e2e039454f420d83d60f2c1e283cf077a176c3028d910ade2f3c27386950e7213420ddc0351b5602b40f48a9d01cb0cec6c3409782a6048c04b83c5079e095c16683a50376336407241bb83d60ef43038443041a06ec3a9420d8c0e02b40f481eb006a0f2c1e283cf077a1d1424086451b4a362c1068c8d15621cc427f87110cea2f3a072c2cd074a054c0918097006a36646c8923710861dec11b851f01ca367228fc26103d2078c1d780cf1a3d0e96056803503d20f142e583cf074a300455a86691b3a181c2b48ab2859b1bac0a98123078a0f3c12b807b015a079401a8d99019607a41668a4f0aca08e428f853d0fce0d8c1d28c011542220c30e8d9d0c0e15a65878d908acb07a40f28bf719b114f60f481e5149e1bac0f583c50a3e0d8c5648a9e8a3f07a40f28a4f0b1a079c51e85a103561eec43585791b0e045444e8385027a32da166c0cb0b421bac091807b015a00d40f285c7079607a41de81e706fe0b34519858d06aa06ac3dd8c9b102a21ac0e481c7068215ec2bc83af026e12fc6ce83a50e8a369429482ff26310b36091803503ca07a41668bf71b210b361e283cf015a00d40f283cb03d20ef419b851f059a162c2c3855d14ba29545e784e70e61147e1998d86859b0cdc065837f0b421bac09180ad006a07941e581e9077a0b343e88579026e04fc09e88711036295c526878911aa0bfc0e4869f0d7a0ebc39d8736859b032c1bf80ad006a07946cc8cc703d207642e583cf077a12fc1668c9b0a3e19a46ce8a5b075e2c3c32d865d1c8e297c3c38a4d0ea614dc35e8a568a3f00d46cc844f8c3e0fc607283a4859b02b401a81e50196171c0f481c9038e0ebc09b813f1b3a0b3452b433781960dfc2d086eb024601ec05680350b8e0f2c0f483bd0b1a0d540d587bb193621ac0e481c70af20ebc09b813f027a12fc6ce83a50e8a14a417f8a9482a7048c03d80ad006a079406585c703d2079c0548a3714f62a0c524844506fe16840a9858d06aa06ac37587bb193621ac0e481c70af615e41d78137027e12fc6ce8a81059b0e943a28528824702b401a8d9903d20f142e583cf19f6096c125812308b638ec53e412383ca00d405683cf078a096c6cc8cfb049607a453d8a8302a61bac52483550b1a032c2d084210245054e0f483c50e5e36ac3788a84815b00d40658d9903d2079c16683371b22054c03a807707e233ec68f8cd7049602c405680b300aa4f341fd80e10fd2502c6c54153888a0f141de84410c0e18143978dab0ea236146cc81e903ca0f141e78cfb04b60204125815316161bb458643f180ea01dc67d80db1a3d0cde22281e903ca10840388e3b015208f4051807307b6347c05882370fd21fbc9128e3f00e6347c2038db11b150b360f280351b32032c0f482cd047a091c1258d8119f6028402e807300ea347c6c880b1015a02cc10284251076483410b82111b050b3601a81e3019607a42e582cd066e364422d883d07e2347a19bc1e503d20f141e7833717ee096a21bc1e903ce089c02944318ca603b219bc0351b3217742ef8da1254e360218bc22704090b3601a8d990bba2aa46d0422183d20f1437586f10e5e2a9a0dbc6d90bf1069636c85fa82af31cc213411f89fe4fa2065c03502ae06dc06582210df60f143988d9903c60f3c2f1811f0349088637d83c50e6236640f183cf077a1d4c2f2856d023f32346c08257048e24f2072c745059a3692065c11f01ca0d540db81570196078c01a8d9903d20ef41108d9d0ea619c438886071b220c5c19b860f075e347c21883f180e633f422e83f1264d10c60f183c50b960f3c22d825b16b10ebe2358271264d0cde0f481e3078a172c1e78bb714e62d842c6825b00f61b24055846b091a2eaa18bc35503d2078c1e783bd0c2208bc1258bb714e62dc42c686c901560a0212fc31b0a864ce2110c157006a366430187110cda4e9a072c1b702ae032c32c81e3006a36642e383cb04421d14301825f172e1c4430885d10cda2d5c3748da1172a19f40728b7484bf08840f189450349088608f81e3172216344a281e914ca06dc0ab80cb006a36642e583bd1b3a1d4c0dd86070df636445cb83630c1e18445c4840108b611ac03d86c8837719c41e2825e836f055c065811f006a078c1e283a518021c346ce8607036e2e64311822116cd06de0f180350196055c1d28d9d078a3004303811f03d20f3c1de8355037616340db8a75062e0a0405586c900f601fc12d8b62862f078c5b9826d1b0506de6c88d99036e3672110cd9d0c4236440f481e3079e0ef4140831714d233f40398cfb1c76088218bc3c50e62172c9888488844301fc58741bb9b3236746c881e3177206de31186210b69055e01a81e3077a36ac0db81570ea206ec37886ef177106eea008b9082af078c01a8dab1b3206dc38b8da1077a055c1108b91128a2d9c37681bb173108860f183bd0de21bbc4a88b6b177206ee3a786470c82217a0abc1e3006a36ac6cc81b70e2e36840f483bd04421bc43778a6d12a22ee40ab874f03762e92110c1e3006a36ac6cc81b70e2e36840f483bd172229944a286ed02ae2e645c5874f0377191431f885e836f078c01a8dab078a1cbc065811f077a2edc5cb86f306aa) (q (ReplayFast.packedGroup 6 0x6dc2ff82ad26912d4608b90149697045c8224b49822e41025a3c7a302a12c9e3f78b26967f43b433590ea966719ac5994b3ba57a2cde0e587898f12235a59ac60725dd2cce36c86989663167458d8c1e965b0b6459692a6965f30ec58bc853162e2162596c207047a085c9554b2b84da08dc645821096531b643604b27900a0f9a591c575084d2c7e19d9094963b0bc41094aeb8d8e2bac3604b19836a1dca3f1c6050fc52c5e911880707cd2c4680882e921251c5638a82bd0d352c3e016833905d2484a586c02d05d22f6a541c02915052c2e1cf864b0ea12c1e9479294960b0ba46e643ad8daa0eb41ff47b980e21ee2581c247046d2c0603890b695ff11f40de47b9a46e1ee40d0462f8e6618ba262c4f509892a0e3bb8a8295fb09c47024a6f804e29ba57dc7b503412be619c920695ef0e5c13d4af1983e120c2ce8bea95df09b492a4aed848e29b2575c39b0ea12b9628b83f695b704648c147f980de1fe256cc57f0e252b36037846714ea377a565c11720092b261c981d2906f119c41b4ac5822e400a53eca7d05752b0e2808a86957f04648454803848e200a55ec7310e15200e19c8a6d1006493a55dc151032a0aea536c06d14d92ae608b905087cb0f945434ab5822e4072559d30d04412abe017877d1489109691c84249557210c6ae4aa780c601b47904aa5849608e2542c1b515091ef622e87bc9547291493c87e69543014c6528058953f31541094a9d80564b341f54a9b8a120bb438e4a99805e4052542c50902a12a0e3f78e18950300ac0338776947f1ffc51f880494fb33443ff4a7b867a1aea53ac02b14dd29ce94284c694e3045c80b4a6f80ce1de2536c33904710f46419885907a11f7617587dc94cb14049658a4494bf13fc1f64a5d822e407a52dc1172085296608b902094af21449af87a10322054252ac2ed1929293e0178a4e8ecb15c4037876494a3140401783ee949f140494287e6949b0e740e94a498ae21f7c42c84c4948b14046bd4a3fa44a487c1e84a3d81ba171c2934a3785520abc052436d86da095a519c2db06de04ba45cc1e503d20282454c36505b5229e38b86f4911b498426347b3805e1eca444c41d00ad220e1c780dc90f711540de48719bd606f2437c39b0cad217e1ce8656909f165443e48459f2e3e742328f9490533e0419c8f7a904f11947ef481b83ce0794096481585420412406c39f0ea1202e39892e10e151fe62b884268fcf043c60b47e3890237d421f43d1a40a0f441f747e1867e481a3efc06f272d1f462a581308f870fbc1e884ca8f8315f43168dcb08851efe2b8806f2491148e29183f68f6701bc0858bd08f3701c411c478b89ea18723c0c06d06724e64927476f8b0200723b5c2a304f51d969ad84c8843b0c2c10e473b80d636c21f3c06d07cd1ce60ef8e468377077c0dd416d83c205b212fc1df04bd1c6e0f0871a8e6f01ac630471d805e211237cc1db17891b460368c8e811f179c04743a586f60e92367c06d1c651aee08987b28d170d4434546b988062c6235acbed087d1a260358e1c877f00741df46798a8222a232ec75b0f35159625485648a3f0a6c28f4337851e0cda32dc1eb1bb519560389216879b180c1e6465386c21952110c543044100d62538034836f17940db41a58bca0692323c599192d19160158c448c83180c6b5463f882e372231bc543189518b6303876e8c3b19c4961460b8ce21e2a304c031042116f62f58dc68b77166443745b1873238322cec07719e110462f384108adb0e843a7456b8742073a2b4c5490ec9159625583da8a7b0eec1e482fa8a3f129c0748c390069113e28483ec889314fc36a4447853a09ea1f8c28f19f10e961a883090f010cde3128cf8859b173c124c45307b612ac21f422186361b52106c7ab02e106ee2a1831b199505b614d84a71015054e03a8440824713fc6e940e58df2176a065c5e910bd02b62428dae812f0f3c1de827a806b0a6c32f401d83d20f1401a8d99015a00741238d81041a172c0f2812303d2007411e80351b32028403a8d9100e6025c11081e5003a08f409181e9006a3664050805d00ea36440548445084a20ec3c880731a3e092403d80ad0196079c5558a9b14a629042d0837f045e16340d587bb281a326c09d81c6812f079401a8123003a08f40f48d99014201cc68f80751b2211ac1f88d9c803b048c03d80ad0196079401a8d99198e07a40ec81e7012e11146c2807500e6364468f84470892007452c8a45153a06ec1aa837f066e06ac55587bb257616ac2338c9b1046362c0e38adb02da335a00ec097088a0f141e7815304ae00d46cc81231b0a01d46c883df03d602b41e581e9077a108c00e86eb0ade1cbc5e782cd09ce1d443a78da10bd2039438b85db0c7e2aba00ec03503ca048c1e283cf02a6095c04b84451b0a01d46c884231b320f7c26d8449088e01740f6807b015a032c66381e903ce36ac19b8a531482007454d4337806a025c6cc8123088a361403a8d9100e6172c110c44f091900761bf85a106aa06ac44487bb0f8214dc64d881510d6071c1a08579027204ec0b6801d26b622e204bc123015a00d40f281e903ce025c54c8a3f154a08846c28a511b5601d419b8d90812f0f141e7815304ae02b401a81e9012e08363978dab03760834166c2cd0de21bb455042cd953e1bcc55c420d8376) (ReplayFast.packedGroup 6 0x8f4084825c8ecf046c181425d84ba386c71c8e571a8109762e5848904ba0ebc72c8d3084bb078c0f38e111bba34d4236827315062b445b48e51027a49b46b141b98a3a0c0c33a81b90bd6180c5d141b987960ef41818ae105f60f141a1801d0ab60f3c12d807b19b209741f08e6303da08f40f481e30b96079c71c8de91c0236746b68669022229b419c802d05d21fbc5498ad316f6310c71f8777094e00e40da81b919aa1d9c657451d878a0ef428e4a8997fa2a240598b6484bb09741e783bd0c3e09f40f481e3078a0d0c00e857f15c2096c5c48073019d2e266958d2f1a3e2c3c68d451d8692160c00e425d8b96187c055848d04ba2e2428e83029747369c7314b898bda0fe212ec5cb0c3e2e249d7825c97132b84181c3c5077a2e2212ec3bd0c3e1d4c13885cb015612341e7827d0796078c0f3830304ba2b445b48bfd027a227e6bb8d5505d6356a12ec3cb077a0c0c0f481e308d6227c720825d18092df60da81e317462df28b0c46508d634c28abd235046d39c611685fc9cdf058c266812e97130d0c5c44e6d8052009c6aa4e6b845a17fa57dcd0519ee33ec19c8afa9cd3121413e4e6784d61822732c10d1609398e1e283cf04ad39862ad83310039397e6b683af1a35396e1e283bd1ca9396672b8d411a5609b423293269caf119c1d7932704d637a272ac3430039394600180012421393e27781bc9b13153c6c44e4d840e2b5c1044e498a9e1352723c54b0aa21352721cfbd1f8211947dd4e3b84061a6a719c33f067641ca717c39902ca0742716c3710e5938ae0b281d297671d44952874e915f1bfc2b6479f8a7e011c3cf80ea8b7f16dc8538bb3235116de2db91b90aea42a22dbc5710ade42ca1ffc4230b12208c436857a843f087c36a43b387c60ffa1d4c3e308e50bbe2df83b3075216dc31082ee8fcb38ac00a421f843e1f944574e2b920608bc4824e1d92160052461c2a704a90b2e46192f10595383e4a280149c1b0da41a14c31813230c204dc09b036138163008d4b8976352a6fdc2a5278537d692087e691070c7444146a986721aa45364df382261dda6f1c26d0421377e19c87ef100a29b46edc1fb0571372e9c2806d2731318e0ba8c62999713ac33784d51666332c2954a9f8412081415e8217153d37260d8812c8fbb13fc3ee4dc7882617f26e1cdc3210641e42b790769b874bfc2ba8573221d36c6717848e9b5f45bc847857522a52d9e5b39161211615d48a74b6796ce15cc2b7908896cf2d9c84a4dab8856160a6d0d08f036a40c26ccd01f225e14248834b09910a2c226c0c5e30cad35f60e980ce9af70d446b5c3111039353606281d08ffb1ff446b4d4b855e040a6a3c2b70ffe48942274d23872e0a8c06e4cf98cde139c26a4cf18a8a21c2650cca107b933be2e98cd1895612b42fc4ccd802604c2665cd890d31331e25984b1167905ee0bd817d198b17fc65ec5f9055a4c6a656c39905f9329e6f5935099471a442ff4ca196360f7a64ec5d3064a0ca42ff4c9786e20b6a64ac24d12f9323e2e99388991b09ac138915a9903267c4ba861113452e3602f8b8c98f70cec75747c3906621643e14b538bca2d4a3c0c1110f011ce61c2873898f316ac6564b8182262e025abc11116ad20de035883682db1d740b646f98eae1be2580c06d1601200e08888028f83181c3e0433789320cda63bc5e71bc9148e2f6852298e7079c0f2812e968301dc5a04c7186022642637c26b00d22c32633c4db026131861358c9087d309ac1f44c0b86ce0d0a5a0cb4115e129f62f6860709021d143f180970cad295e240935683332c5c5614193805e140408a82e91816295c0cc819314f9302e174802f0a0204543b88dfb18162de262fc57123c52c160168b0498971b643054b9197222e6a622c2eb25b5310608b9038986f0ce41424c3388ba29ca5f3c82f1066492c94193ab17ce49da611c031098e49e41f64b9b8062489490683eb1736182260bc1172031302e3d1819502a1295e017850114ae4812600c5e525dd223627f888d098e214442c920d100e2f9c9d54bf3844e35ba5f6c2e9056e2f9c15d4beb806209b411a4be7857a0ac41038bdb842e49c2446c4ff111a49da11acbcf057a0ae43ff8801241a488c11a8210979f081c1048217047a351c1084bc78a8a1b1a5e2c2170bf92f0e2ff8bc1855a19a25dfc60501952ef627f9404977719ac65e4bb98cd61b6434a4715a49622dc15c87150de92ede1768d4a8f0b01b43c24bb58c0a19a25d9c573235d2ebe0368071217d2eae10b8c84975315c466a4ba7855604125d2d231098d2e8613086c4973f045c6ad4b9b842e4eea5ccc31f05f92e5e1d08752972b140c17687711bf61e8c9258151032a365a5c9c2710d892e4632c862a971f00a40338b8d8eea497a5c5c2eb24bd2dfe5bf87ee971315fc00e4b8780de019c7ee4b838bc23bda5c0c571267a1fe25bfd21f18752de601682e919012dd6138823a95df00b41748aee96e717b45754aef86762bba5b8c56f06764a625b7c8610a1d2db603884288edf00a419d8069160d0d1e1de83c5068e1dba5b5c56f00d6378a5b3c57122ad2d8e3e386d296c309b491e46c580da1b125afc2ed16212d7617482ed22bd19862ad8660968f019c01381b5168e1dc25abc24700da348a541c06915052bee0338027036a2bec3b84b538db2)))) (q (q (ReplayFast.packedGroup 6 0x346c13881b9012e33dc6b486550fde2f2a32ac1b9012e33dc28e8d1b1cda02bc3bb45eb80561dda28ec1b90076358c2ce883d037207a40f1803b1ac601dc0678261012e33dc05787770fde2f2c6b440af8372294c6b881e503ce006c6a982d909e604d204bc1b90076358c0f481e517ed00ee0dc8a531ae2108401c851d015e195404b932b0c0622e4039803b0e061c0400e4097815e06e403884210072025c45c80731aa2346c2f593d710861dec2f181b91a36078c0f285cb1ada12341388b69162a061411d4655802222e204bc039012e01cc45c40af94ea06e46ad80af003a156c32a83391aa129d60dc8a7519ed1476210851c94eb092c6b445eb8372119c2358d5f0bd635b201dc1b91ad2358c68d85cb079e0ef46b6803b091a19a4140846b04e230f241ec1b9107a35521f5c11907d529a61268d6894a706e46964a4b837207a40f3801f0056334c0708d5e947707a40f28bf70605227e087810b1b2920f60dc8031005a357a0c1c1831bdd206e0dc889e8edb06e46a1803d1acd1b4601887750c111afe0f48db519c2375413586be8803091420041b98372396a35fc0db048a29e2262c1e903c62a22042c1e903c607940428a8d098a2f3403f8b12898b02c405a8b9c8313062494a41b983d2079435f830317ee06e46828d870d7e37f408983030ab604dc0f481e303ca079c3688df70b3a03846978ce1003e005c6f88859173e04bc0b184db09891b460dc8d05103636d436880170ed91b460dc8d871bfa044c18181e503ce045c09786d109b634bc2648a7510b1206e1e283cb03ca079c0f6811710364bac097476d886e33823b3c3c5077a15f472a42839a6237640f481e30b960f3c1de8e1b0506123c1398a888da307a40f183cf077a01dc0688e69019d06e672d81b90d7f046c0f181e503ce39ba324c26b0da102a601c80a887d707940f384e9025d06e60dc83eb1a05148e96080be884b493c00c939887d719241f5801304df179412ec76d068d080e23284248373078c0f383470c9206e43b38160837319240f181e70372003c00881630d7e148a0dcc1e903ce080c41e8a3b0c920d1c12e83e103c60f142e583cf077a079c2f2826f0372175c0b1834304f61af400e86691b0234545544a3b83d2078c1e783bd19fa033c31e827c907b19241a383cb079e17940d2931b04dd192612e83e10c911db659a83028ecf17940dc46498b8e0f2c0f183bd03ce149417e81668373004c0dc464384962272291c26f068d0fae1f58c7284bb09740f281e7022e04bc1f5c81b09b60af408a81e303ce05840b182dd09ea316a1bed3990571097612e8e1484df4cac303830284bb045c6bf4237880e148a119c1e903ce080e20d805483732cd43b341398bd21b0c31985f8810b07a40f18085027206e40438a61017a29e20dcc1e903c6079452580bd148d04e60f181e5010602cc0408ae6810b02140408138810b07a40f28a7f010e294a01ec5010a12394a01dce5f1ac500e601e80391aaa37540868ddd0372376401d8d2b08ce396c6c1855b159a0ce458c403d810a003c1e581e3077a079c0b0816305fa14841814039810a06e411e85cb077a00e46b18d5f006200ec223848b1a3609ac2338232807302140078039103500ee04283c5079e4fba01cce6307960ef417d8237005a02140dc81eb047a00e401d82f11c1600f41e6851c807b37dc0f481e30b960f3c1de848904fa380406a826d22c208cc697403b8072021411e83c5079e07649f78d2e807302147318203057a08f4174810d03ce07a4029805d1cca00e43548cd6807307a40f3803b14ee00e4567403b83d2079c01e803b147508de042805d001e398c0f581e903ce37e4086881b057a080c0298ce5160a005c684937f275a0c0a119c05d03d2078c0f3823715a22a3c5b487e9244a07041f783fb008a04fc02a8cd283b338640c4d20f25b5060e1748e0a810b021412e81e903c60f141de80cf01a219243218e550a3a15fc33a8ba2810b06e411e83bd19be111c0428e111bba34d413581d9255a09ac0f481e303ce489490692db0c120b7410b8167030613d40c48ce483b336446ee826b005607a40f181e71ac606d40858ac114c607643f487ef241a1ddc3048039042e060c67241d99b2208cc19c8df883134acc02480471471060e0f481e700a502161e283cf0306398c0dc8cdf077a111c2e5848b010a08f472d855b0caa347c19c8d2e815f0f141de8342810b08f40f481e303ca02142338dd91c3209ac3f78e3f015e298c5258189246e061c6c54189878a0f3c0c1c4451b0a096a057ce190fde38fc135846703c607940598ae9015e109c22280811b0a341a057c55b1cb5021611e80850272060c200932727ae20f41aa837d04d60994057883b18b2376491281d900fa1db40c48d8283b3078c0f3887f038233240f481e303b2079c1fd8045094a3374076805b0f3a080c1da831316ed060e09c81e703c621fc11e84451b0a02046808d070062386413587e9244a48341f58c7f0c1104e60f181e5162a02c457a4085847a07a40f181e503ce2a3c5348a4114a609ac13780bb1bb22a4c22285971b0a340404283db07f607044168833244631643bc8239085204e40c183550b4232da549c401030a360a12ece6303d6005473183c5079e096c0f481e5014611142e581b9091233f41de827d03d6) (q (ReplayFast.packedGroup 6 0x746784347803a329a1a2c01d10e10c0e00e881e85ff007444142e5803a3932141c01d1b610a0600e8afe84df00743e0425d803a21ea128c01d0fc5090600e8dfe8467007412841e9803a31720f3c01d1635079600e8ad683c7007435c41bd803a1ad2047c01d011d06e600e834c833b00741a5419b803a0d120c1c01d0481055e00e9350827700740de40dd803a0372070c40301ab114c1ed40af803a207c1f940ad8ade055a054c4c32812391204bc0770159022604e8e0280fb00ac3be81c0807b45a42ee91728077117452840398bda1b0200ec039078a0ef41a4801d07d6160201cc03d011203846c5803b005e07940f4803917ee02bc03e8767113e365412e877107f648646fa403d83ca07a401c8bf7015e0224070807d0076042c0548767007a394c7138501005e025c3f7842d03ca07a45fb8d1703c603541308bcb1cb900f6044803901521d9c03b803b021607940f48bf7015e01f40f1813b007a00bc635882a8277038401c876703ca07a45fb80af00763854281813b04660bfa09dce1503ca07a45fb8d070076042c03e809726ba1fbc2ad801d06622a9470b40a98112171c0dc80e10a5600e40f281e917ee02bc054813b030600ec013810b00fa0fac70a8b951bed060e01d81b5004e042c0f281e917ee01f4284819b17a22d1c17281e303d229ac0f38ac7078a0f3c33c825b16b504ee01d80a902160224070807d1c4e0fac01e8183168d02a601d810b03ca07a401c8bf7015e02242e381b901c214ac03e8d311a9200bc28487690ee220ac912921908ba02a469c84c709b600ec28482808153181c59c857d001e110a01cc08901c201f401d813b0152111401c826f02160a0c6988d351a9234ec01785090fbe1ecc3df883307f634e494885dd03390a0e01d826f02160384044807d14de210c1418e411c4e119c9b2428380fa00ec01380e104de042c03387690f421ddc402819b14de210c41985cb091602242e381b90a560a0c70884270316365c6fb42838076009c085807d03d2078c0f38a850a12113c5218737152e0fec022805519c909be0708089007636946c58d911a3e1424344403980e600e445c413b87d604ea0cec03b0a1238f44668d44827702bc0ce84db01c202242e381b90a5601f401d81e303ce227c2bf826f1c4e38546c58e110a0629242b88adf02762ec2057c06d015d09be044803b007a00bc2bf801d0662227c03e87770ed21dc43f79225243209bc263803b005e01f40f481e3105611744668d39273a0352137c4c71c61067604485c703720384295826f033a00ec0f481e50506389c70a8d8b1c22341c28185711a7a2ac40408b428507336401d889f011201f4017803d0ed2489401d8281805e4cb212ec07d007600bc01e8bd0833b19d426840e18372171c04483eb0a52498a057c06319f5025e03e877681130fac18181b907960ef417d807d0076171c2e583cf068e02bc13e809707c2149c0448437091e13145be846d1c9637a40c98e00811307a40f18088815f06e41e583c5079e0ef41e6861d002228f42ce8a7c812f0c0c01d80970b3a37dc70d8dd9161e362a04bc3cf077a09f41e28ce90076227c0f281e906062fdc03e81e7012e10dc057828301c217b412e81eb04aa067435f81b51b060a04586428383720f2c1de82fb007637dc65c8282815f00ec21b802703ca07a41818bf7012e0f141de8343003a33a42ad807d079e10ac12d84c50eda37546f08339015d10de0dc84368edb0f3c1de827d007607a40f181e5036a09ac5318ae900fe2d52262c3cf077a09f40dc83cb05f600ec68f8d831b0e0a0417484c4812f0f141de8343003a156c01d889f00fa025a181c3eb060510de5c48d4085ff00ec017802119c509be1f5857e80fb0fac51d807d04de006c00b823319b509be03e8cff003208cc667407d877a0f2c1f583c5079e01f46868d0503d600ec67d834706860c0c00e86070672156c6008bb71a2d01f621b83eb04de005c6738ce1007606e42e383cb077a0bfc2948ced0a060bb403e426f87d607ac137407d83d20794590807d15291c0626d8aa2833700ec01387710f6a066a21dc087033d02a60f481e501510676380843a833706d40cd8e6103391c060f481e303ca1c04579807f14cd1c060f481e303ca021c0418a468cab01dc60c451d8a064d7221dc1e903c607945ac8ae70102298221ac7772451067601381b5033910b622e882a850309b46ce40af8076043c0f281e70ef21ddc42c88050992319415c409783722bec679408980ee033a01dc1b914a635c42798dc5007502161358974807706e404b8d65007606e46ad81111aa100ee0dc809719ee02bc01d8d63011218146b68d69010a10b42ef87771aa61f6c3f78b2b1aa902161e281b90076358c04b83cf04b6181467b83bd00ee10ec21a8d1b05020212216c1b90076358c6b4809719ee092c1e283cf04b6181c39785cb176a21040dc803b1ac610b45258cfd1a3502260dc809719ee195453481b90a3a346c0dc809719ee294c6b8808917b2334a32ac1b90a3a346c5258a531ae219546b68d5303d6032c380823d0372356c6aa881b153d1c060dc8a531ae219546b68d5303d6032c6bb851d1a36292c04b8cf7015e07a40f38d550e02334c0708d5f1bda20cc42c83eb1ace1db4381d25314bd1c060dc8097011233da32ac1b90a3a) (ReplayFast.packedGroup 6 0xde01b8b7c88970d441ae89e0864718ec13e41a799d6072a01bc44b06520cbc0d38037120e1e5c02488e5097226aa0d3c32d0ba618340d384bb0bf9069e1978329065a1b8c0d3860d0646269c22583c907721c6c36f827c8c1b0cbc194832d0dc6069c19189a70926112c25c84b711ca26d414b860d0e3723944d68011131e034c10580b51d0518361e483b9266209f4055861f0c191b8e02984b900b100de2098037065a1b7e2e986650bf91096482804311c50ace7d285e11f8500de197832d08960f241dc827d0646208438d86e30022175c0f586df0ea62c541fd84b90962102c069843f171223645ac88fd11c600dc6038e430c4e0ac4159806922d610948744b898086243c5898904962b00442eb85d30bfa0fd425d84b31642034c21f890f120a2364589c0b51c8520864848b15008612e4473471b95ea082c0248043132a12e447141a788961b8c0f583b91042069c36f87531626082c38d4b4384da26420d3c1a70b861b8c009801106460cbc1dc86df0cca257c6479331097238ac06841a79686069c38dc3c907721c6c4d2888f04f9069e0098329065e04c42e186e30bb2175c1e083b90d5e1d4c3a785bd0a4a13341a181a6968707ac371882108960ee4130820b16261abc4af875296270c8c38d89ce92bf175c2e986650ca120867618ecf058a3ac238dc7570dc607ac2258323065e0c1c1e483b9111e09f45c4871b1332270448783830516082c0ef8ec31d9e0b0c410471b8eae112c3718323065e0f043138621120a26444cf8387097617c447189950e6215044d1835d0e35223e2eb85d30cca1932225c6e303d60cb41948323065e0f241dc895f16861b7c5898b9f12d22e8c225888f03d209f43a9895d12e6189c5c4cebb17123b725d1cb1302752e7e589832d0ba62e765ce813a96272d0c194832d12be1b8c191832f0a92154c02c8b12973b12ac5cac4ad0bf92e261628efe96d3237c029896912022584009801102c224ec068813d016639fa589c901002607ac0b28b131d263a5c1628e9e96871b7c196832f12022df45b489690dce0ca44af832312c21b8c2e983c90772223c13e875312ba25cc3138b890bfa259425d8b42971325744b480110bae12e4258840b11be034c21f80b5180e3f041758ff8911f24040ef896107820ee430f866512de323c3ae84b911be0d0c14d8c5312c6224c1d2444b92d2124c48081df12c2004c2eb81eb0ba60ee40b2896b1626168c29b8b770d4e25cc3a9861f0cca19444b78c8f26621d7425c84b10156237c4b3829b18a6223c44c884b0f3a21f4238844b01d12df6373813a96f740e427f903c96ef411481182c520d52da625784ab16cb237c5adc04512c92d664f284b911dd2d56023890c968f111400881eb047a07bc041861b014a3ce25a1c04511bd2c86021804911d52c6e7508e9b147a3a4258cc18520092c564b0804913792c4e4b0814112d52c364c083e313052c1658289c5027a253a582c13f0282250a57fc929125e0f8c4964afba05240d427f902c95eb2404105890495e725e404c892495d30cd42d68ae8952b0c7c54a4af18a96199409d4ae986720cec3c4c1c70f121cfa573c75d05322072570c5a70b5a287256fc52f0aa2155c4e189cb0cff19fc18a86d295af05a4569c163159f0e3c7644ac78bbe46723b5c76b0c992a3e2ec8013151d2b062ec801309ca1352558c5d307ee14641404a9786422a561cd82fc952727141f189bc951f15342a384d4951b344423d813a90df004c00885d70ba6058c0b48a890642035c17e886f1ff12a260098163276605a2542c417027529e620b8a79033a0f7a53cc1eb204613cc53c4a7f882e29f6209813a94f3178483546d1843600643684a77848a006c94793cc8f2f011402189ab0bee257a250c4a10b2a03a439293770f2d29d60098011014629be093933294d7004c00889db030e383a534c01302fe04ba533c5d30aaa0cac65e4a63854a4c6a530ca0707c627b2529ce2f03a9292e4f18627132529260f58e3303d643fc19c9082948f18e43a84a43849a113432d4a3d8aea0cfc4ed4a3b8fde1edc0cf48cd86ea22e60f582a904ad227e00881eb06ce1df405182a704ad125624a842308e1225614e827c9107004c099487b822a0ae243bc8950c8d21c6438919f067e4272438c33b067243421fec3e307f921064208f5b06723cb2420c33f06763c8241ec1eb0fc63c7240fc3391ea9206e0f590d1048e420a3f2c9e113be19ec4eb47e3848a091c79347df80a24c6a3e0c07f010225fa3d9c5d30bf91df60f582588edb00cc0b84767926e186c495473787264ca2381c3190da91afe14d80ea8d73046427483ce8d6b00b410a92a302a11a2608b817502c519e627f81090ffe2014912921f0e05172e93a93ff09b630ca2e3c41307b51676203852987b612a40dc444f89ce0f3a082c5450a49023606284af1a9a07549df8117076e0ee41dd8399072604140818c4f02ea113c046834d025d1316864833b2135113e2578117020a05d409b926d25f60c0c09781311862075c16d85490cee113c70e887713bd113e22787e5045e21dc4c4444f920a21dc4d0443793820052216c115025a04bc15e84db18b50fae3038af0879f007426a43cb87be0f7422293f6878b49f430443bd895612dc320401d803a32821a6c01d1c9d0d2e00e8d228693))) (q (ReplayFast.packedGroup 6 0x1c9c34f86eb0b32067464085b38b6616942d48e2f13cd32062e993130bae176438586cb071e004c01b82fb02c6155c70d8727033a16641b181dd05961d5c09b869f0dd638f41c68cd5119e23549bb87cf0e4a072c0558d3b0686302c1e180ab03d6174c57b936b190217f459d80b1045a012c4774e3d929e252c5b789468597174c2eb85d92626004c36580370e160e3c17d81630aae386c39381370d3e28744ac8a311416169c0ed87590686302c1e1834f06ca0da44c689b9127216645b789f10fbe25cc18881ef1c7a0b2c1eb8a129c7b18442f88a2a96df14cc1f1849716de1e1a3c4cae1071a1e2271cc6130c3628a238dc71b27c2189c3128a2a9c5f28044a58e2f141538c62ec86b89c5f14cc37c4cd78cca335a713c8e301662662454c1eb1151386e1ed83df08260d3270bc5390a66283266bc5d319ae190413d8e1588fe04ea708c5950b2e24da535ca6b031606144a84e0b8eba1d6c5134e038e8206fc2d2894e9c030e7c1c8870a9bff0e4c0ea4c2f87060e1c617447387c611ca6fec38f05f92cde1d080d68d5304443544a41836613d4582814b121128e649c8921167624b239ec5ad166e1cf251ac50305e2271243fc87f148228d405e8a389bf314248d9917721522c3c8a24df7a096414c2338f8a968b164c2c88b449beb0a5425186629bdf404c3a2900c9bd308842a18c49a6d205ba02dc41b17923124113805a9bcb13ac098443d8c0e15f421e4de19e0a092c7d7451d821e1472072c6fb01c9377641083f696131b941388b090fd1376633984d894771e1419f8a3a9bab0f7c6e2c3db09560d326dcc8091792106c18b8c49044e027402dc12900b536d66248e949b630b640994da78a9e31aa6d2c0311b1536761358e1900524aa26cdc29f072e09f26cac025002e1dda6c8cd91022204348064d91a082042c84f4d8b9bc6483c6794d8785d6084a581c069160536160ba8054949b034452680d29b072344432850e82cf07540b347438d4e1d0a6c0c3e301663f6a63fc0c3277d0ca61b8832896d326e44d68941131e2cee1c48b3a96cb05ac5b28b68893b12742c78c7e9aff1d5c9814743870e1d0a6bbcf65048e3cd255bc75707022adc6bd468f8eae1694353934486530ca434782da99ab0e3439f487790ee33526b8c821087d149e2e185269adb11146cd4d6988a604ea6b3c6d90b9e06dc2ff82ad0459293e2368a4e9acb01dc13746998baa1a626b1c5d10d31357e25584b901a1356e65887f8801720bc90c882d18b2002c2654d5587ba06dc25982409aa711e421f4d518cea1ae26a4c1271249351627483dc9a8729141fd8df49a8312d41ed4ba580ea2d52261c10f0a062e9426145299bca14a41fa4815895e20525d5c5e51755131e27f84c69a77180c320865705462bda69cc511027534d619c92989a633ae42ee8ebc9a5f119c9db4d2d80e64dd2695c2230409348e33a8db89a3f431c8608cbb2169346e2e1848a9a2f20c471f873a9a2b0a7412b4d0d836613d40b44817981e094c09d434186a20ac434588170681342614883590769341e186814102dd34160c381a8835b0a4c2cc81ac9a070e440f24c13809a304a17fc36505fd1c9e254813a85971a1416587269a0331dc5e4841119ff15142b2813a978f153c5e34b298bca2ca267ec4db088a2e025bac3b7078609ea372c06916e9070623381c085a319b437284f105a11676931859d0e1d31a63ea8c691b2d1aee03381b50a021aea67dc0150ba6094c1ee4c2ba61611b461581c0902b031c40a4cf7853e4cbc1164cf384da4f32678c31d05fa0edc16d4059840e016409483dc99db0aac07f4ceb87b60f74254834c99d308f40ec4bdb85ba2f6a673c41d00a928ce519813099cb0f0c1e482da99c74f1c0974ce18692135a66fc0f701a13376607815699b715f426b47718226018400b877098270a846094cd98742074a621c5a51885197e2d2865e88630ab418f80dc835b06b403f843099af1d14301864e891b1d641bf939a887306c4052843900e61232619c4a518650ea624b83a8967716b405e862716751ff695e87fd04e922c6195822c834f0cdc05e8389034d1ab624c86ac88e712643128337116211ca66ac59906c606aa669c3850b56072a667c39f0e9d33262ef90aa9973177c8664caf8bbe3c9a61cc5e122f9002e00584268f33314c61c86be87631e643c187ab10ea0ec40b8432d865a0372653d3d700e2491a650c1dd0b324f742dd4c7f8a724c1a639c377013531ae20b83dc98cb1b7409d4c5d878619a262dc37f0391310e350873e987b1a3437447e38fc63c74125907a973b0f045ce4c33816230c614680ea983304f418681708cff14ec33f4c058982166c38c432f865e155c9684bfd82b2074a5fbc64b04fd022625a8088979b155c19786e88cbf1a9c39f449f893e197a1d4c5a307512ede35792728d7f129c35f4bb5976a44141258f32976b091c1228f5c976312a498e4ba3894a0c4c9fd4b9f888a0f625cec3c306e20dd4104822c916f04549259219116e0ae426486850de92e2608a811321312df608a811321412d563028b2188ae06f258ac46504da4a6257ac07124212956089935c935729546cb4907858a26c2410c5530dcf12ac09d4037806e174c19686e717391e5e5908b5511b11c6e4cc8a050c46282a371c9c104162662306caf51211) (q (ReplayFast.packedGroup 6 0x134375894f12b20e041808943070e197c46887ab028e23fc29b8d06828f01344ac82f9129a0e042c98147129e1bac1808943070e197c46b86a70eae1544094894104320ba41f885af229908661808943061207ac6ba903520460b046498263047e086449f893d12760cac68143f1929e0c044a186a703d60ba428090ed07fa0b1427583f0828f0cc44a786eb0602250c1c3865f11aa1a9c3ab85a5002638248228147160a23fc2a885af22fe140427d83fd16724de409d90a32316156c38284930f72213c4ab4593929e1bac4ac804d07020c044a183870cbe235c35382f9129a1d5c2ec80130022175c0f5870b1c1e164c58288ff025225041a88309056238248a190fd19260a1c11f8219127a24ec46688b10096254c14d88dc8b5f174c607813a8b27004c0088e0f208a138619c901087030be44a689590eae253c2d2804d0bb2004c00885d70ba61bac09b8a8902d2058c49f82dd064215441c58dfd0e161c4c7078c3d0ab6255435085351886234446b930d10ca14341c0914304da08bc8d1893d08e72334327438183d604542648859100e0adc18a83510da6373c1628c9304c643b217cc959129e01342ec80130bae136c26a838105f21c4c4a884c107fa2b4c18043fd929e004c0b489430d4e46548af82e920b90e064ac894f009a176400985d70dd61c2c4ab8381006e37f40b48943070e1a9c32f88cf11a24ddc3d583fd0cee1a14454894087fb37f44a189570a62136c2ec83f10d36191c48d81251a0e23fa1c0c95709b6253c2ec80130d2a255433d86a107020fc4567816887e346948b8830120d60ba44a143818026058c47f8301160a41aa17cc013129e14c44ac804d00221bac3828e0f07020be44aa86a11886233c4689305261a1eac33f894107e2058c47f8301160a0c6c0b743f186e207ac193812505b6246c33b859309c10be64ac801300221c14707894f009a07ac01b83f10d4e0be44a143f183d60ca44a0801300221c1470785d909b613544a7804d07e205a44a182b1208a4654582850111fe45fc63b832e87e3004c00887051c1e07ac01b804d05f30c0417e8a89076e0eec49f8257045e24f2165c12702c5039e23b847904fd013602685d326260b2c01b85d90d96004c07383b705f6058c2ab8821027612b42fe817517390bbe70b89e681cf174c98985b3059501362e982cb0bb21b2c2eb804d0e260dac970404d8ba607ac98982cb06521764365869f002600442eb86eb0e0a0bbc1bc83b707760be41cb865701ae0134707894f12b2252c4a0893f0b4a1cfc31388d31126039c49d828b156e34fc1358de681cf17cc19b8952809b175c2e98657006e2b84026931b006617dc2f9871b01ce335446888d311aa20d444987cf07fa26644f28a0509460fc21fec3fd13362654299849707650ff64f7833713b9039e5708a1d141626944f88a2b017a11ca026cae103b6175c2e9865703d60ca42d78a1d13c6282c4dc8973134a0d44188828b017a2b9c6bd8c93076a326c41c879d18b6072c0c2813f127224640d8832f024e01ec0198a1301ce23f40268c7313e20ff44ff4ae783d607dc69345af83b607ac3ab8cd511aa232c3e785af147202f431389ef1f623f047e689a912c60b0410c82bf103928e64c7895d1b060a64148899f119a25d24f7c0bd0c4e316c19c8fcc8b5f27544d6896913320a2c6bd42ef85961c140f585d326260ca401b85d90d961a7c37582fb026e16bc17781db15c227bc5738757071a335446a88cb0f9e072c0558d3b04fe28e45b4837701ba0a1c6c18b3b13aa35ec4b44d83932635ec4ae4ae793c626e449c897306fe0d441bb831115ce23341a58cb695cf282c0ed864114562b9c64d81cb015602f413f89a493df0bbc16585d3262600dc37589ef13c624e41bb80dd054a0a7c65bc98d190308bc4d249ef95c2174c2ec86cb006e0bec09b869f071a335446a87cf039602ac99d8a3912530ddc2d9c6d90e610bbe0f585d326260b2c19480370d3e004c00886eb1c1e253c4ac891b129625041c085a506ee1cfc06e88cb05de24ec152829f127a08bc49f42ef850e1d5c1c08d7b03c20bbc46e82af12a516be00985d30bb21b2c989803705f6058c09b82cb0e0a07ac194869f00221bac0d181dd0b5e16cc3ab89ef0b4a24a465b8e0f07021cfc4658c81026532de34f85d30dd60e3466a818511aa27543e78b3b0396264c0558d3b04fd320609485f70be2250449d8953053235ea494c6eb0d3e04dc4f785a50b5e004c00887891c1e0d541c0873f119e4aec0d485970b2625241eb894c8b671a7c16587050ba617643659313006e0bec09b86eb0b5e004c0b185570b6625622dcc5b9196d16ce38289e3030a0dfc1aa85d30bb21b2c989803705f604dc50e85a7033a27fc2cb8cb68b5f16bc50e895913c6282c4f885a706fe06141f18533038e143c43287ca8b5f16bc4f785b313a224a44a349ef929e2764494c1850f1116ce00980110a6616cc707894b07020f8c6c1873e8b6714cc3c48cd5030a23444ea886507c6143a165c5d3262600dc2ec86cb0d3e004c2eb86eb0e160e3c17d813702c6155c70d8727059638340ce85af0b6632044f78a1b12ae282429983e31b0633522d9c91b125e16bc57f892919aa14cc6c145af8b5e16ca640c2cb0ba6175c2ec931300261b2c01b870b071e0bec0b185571c36) (ReplayFast.packedGroup 6 0x1a8c50c80370dd219dc27d891325a220d4506809f136233040928a1b168a24bc323813b118e124c20e82ef10f9027e33b85d9002607ac15e83090d3604cc394809f05924bf4990828704ae260c149829111e6012c4b5409f8022175c0f5835106b227644c1870504b2027c22048358cee1a343488127143626c4497830906ba315c32344fb827a07ac80b85df207d0be617c830580260c12170ca1d0176013400982e105f20c160bc816285f30c044e286a31b4e2862170c0bb009a0b841828a890602271417c8d0f1f710be61708305009a2a242ec85d709f640ec41b855b05f21c4a27dc04d060a2a2418089c50176051c17881b521090c161708a1d0176051c570804d0dd6266c27d838d1f7209b40df88d50f9e072c09b82f1060913ee0a3899b017a02c450084fb11e51e2681d8009207d13ee257813a85c30b8409d4367864a22a2170c0111abe037c22e81459a82034206fc0111abe230a05dc14715c2013400986eb0176450c06f8169208a2c140a281490286052c1708913143a3354468930d06ce16bc8bf84fb00da06d47e88789106a462c09d886f11874adc500486f8022175c2e9845d08ca03448d1884f8976193241ac0110bae20d4415845d087e034441cc4b5027520d60f590fd003630a47ac478980221be66af813a89f7013405d90a286cf14bc2ab86d51431051605d804d214601340a380bb01be004c0b49045028a2b8437589cf19aa234498689c5148217640da8fd106ce24940c389c70e0a08644e6917f0b32140427d86f9232a124c2c9ce4702750d9e0088369024a06c41a189a707720e4456f8c6d25a105164e28a410bb2004c4dd821922fe14048ca84d5214606146a440df809a02ec8a1814700261bac18081371512058c1908dfd05fa0de4851806d0b2606140c6801302c608648bf813703d643f48a18ae101be335446a87cf039609ac36886891dc1037e00981631512450c4d2893904da09ac8d1886f1fa205e423f81d68177051c0268013028a02ec3c48ad70662004c2ec84d515c21bac1808367139e27140868a4119aa23543e780df193220d4280821907e2453210cc5d3043120d61f8915e81bf2b843758301139e335446792bb26ee0e344e28367148204344e183310026176426a81db0bae07ac2e9806d036a037c8af91211fda2c3c64891ef04c2098c32b8381090a269c9998125138e061c49240df80da0cc437584c10576271c40288010e0a1edc91189cd033e16441b185bb154a037a3c4c013028a051c02682dd02d21e2409e814b12260f7c1ee84b10e7b155409d455180da0454018835b9be6377a05dc0130bb2051426a814715c201342eb81eb0dd61c4c2a880bb05ba0e140b48b110f72408c81a873d067201b413089d913c6275c2988cd511a22194287803106b610d400d92751e351ee60a5833913b11e2653c83dc8aa3044408a90c687fb17848ef40bb828a175c2ec871301760d6e009933284330fdc2aa85ae817705140a3804d0dd602ec0f58219067226ec4f182bb06020e34400813715121cf491190ed15da459a10cc1eb2102006c93a8f2a8177051c02686eb0176424c10c8c6f04d61e248088a89134908662eb85d90e260134009814509aa431c849855b028e2b8400885d30dd63e841f590b10432316c3e788d519aa273c1808a8901ae2694242826d21a908664f18d330f1102ee570833900da26ec4f182bb06020e3466a8805026e2a2446a877713261f3c05d81ca828b051c570804d0bb2175c3758219028a1c2c1ad89cf138a335446888d511ae232c98687cf13762ba45208129134e0d441c6875703b60ce464c80ab07fa0c1c19593311926099451c43fd8252269c2a881eb187a272c29a831521020b14369435b8bae17640a287130ab61c2c10c84db028e013400986eb060204dc54481630642154417e8c3d06f20edc1dd835b07fa1cf619c859393c6264c136826b0e790ff60f590ed0672459c12b824712f50d6e57081db03d61e240e38a1d134a278c51787cb19361d6c29a930d10ca143408a84c910b2201c15b8351062a20743698263058a43b20a2c04d00262b5c1988219028e2b8402686eb0602273c4e28cd511aa1f3c1b3814506b6326484983f180d231821adc219009a0c040a389c5148204a44d381eb06b60fc4876435b828e06d40268301138a05144e7838d15c2076c375806d161e3244130826306b50e0615f82c11afd0d6e18082bb16f21ffc906939f002207ac18881f51afe3ed41a7835b06b2033c4bc8af311850d9e5708301139e335446a87cf071a40d40e580ab04d60be44c84219828e2b840ed804d002607ac16e838502d20e0450e814b206a35e481182df07fa0d9c4c6823f0b26090c5bb881d076a26e464d87af043209ac0e5459383d6408c123823f1af21bac33b859314620d84711872086cf40d400881eb06ce302c1dc83bb072209544d2820b04d625cc7c58c6d2635164e0f5902306d60d0c83183bb048e49621fec4e113c50e0657085d90bae07ac3758cd511a24c341fe903520460e0416f8ae90e1627642f0906b0d1a277c29a86d287fb07ac09e814b05d2244c876812913620fc616284f322e10e065708cd511aa1f3c46887ab070a07ac81a81cb05be02ac135821905f2263c2798b7685f30e445ba834284330d9409483430722266c4398904828f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8419389c50d8e26c415880bb0dfa286c34b867d208603b68a082f1234902ee4ec894f142a0654851900505e2421204fc04d0dfe286c04f80bb028e2c144898187006e0c9c0764187813e013437f8a1b0176051c58289130cee253c1ca8707142a061c0f588a913621a1433e8a0d1432153c19788090276302c22c87e3130502ee4a7804d072a1c1c50a81870b421bfc50d858b0dd6086450c803705f627141c2932913620d7418480ba8433027c4a7804d072a1c1c50a81870b421bfc50d858b0dd608644e28b05070a0c3c489829101760d741b189b1024a24ba05dc75903b61c8c45e88c91936324c0e482870156099405d42918eb2076c193832b136225ac1ae8723117a232464d8c9303920a2c14880ab1336111c4c142198dfe286c3ac839503b60c0429e82fb063e1a7c3a282ff04fa0c1c190896b1362266c489835d07120a2c3e38636828f0c0429e86b105fe03b650c867d1361027e4a7804d072a1c1c50a81870dfe286c2c586eb01da051c4e28677070a027c10c938e830f061c1a18369125d08661c285a10b161bac0e387c90f964ddc436880f0e461c7c2bd83ab041e0bca0a3c04d129e03b44e2809f03d6405c2f0904281db1c1c50a86ff1436162c1ca81db0bb21bac180853d05f61ac43a282ff04fa0c1c50c89b10d2e266c33e835d07120ad4819409f870a0b743838a150dfe286c2c5839503b607ac3758219013e0b7c076814713622ddc1ae87450d060ad63ac872320ca23241368c9313360a1c13e4147915200dc1938a191bd2244a076c5a11436162c0769329136103b633b8a1b0eb2076c2ec82bd06ba1a5c3918037117a232464d8c9303960a1c13180ab017703745ba899a813f17642e990350d8e00dc36c81eb202a40cc4548906809b013405d809f01da051c18089c505da086617581eb202a075e2ef902e828f051c0768a1d071a027c570804d0bb2004c2eb86eb026e2a240b4816313360c846fe870b13b20ce411781c713061f3c46688d5142e188c3a041bf93c61a844ef40ed813e02ec0a38ae1009a176400980ed060211cc17c81bf03ae0e3435382b5057a086433b82ef0e0a1a3426c89c7138614c4260858706b2216c26e43598dd6232c43587410aee15e43678cbb22b10bbe180847305f2075c15a82bd04321764279869a856b1a9c1c6833108e60be401b8ae10bb2004c0f586eb134e0ad445483290d22200433b89cd09aa270c91182c905de233c3e487410c3e1b940e585031bf10bbe298859126ee4c1438f84dd0bbe35ca0ebc30108e60be401b85d90026273c17582ed03ae26e4454869109aa0b2457d41d783d6405400982c5206633e49318afa837f02ec02680ed060211cc17c809f0bb2175c0f5870b065206fc4e789e3056226e20dfc0bb009a03b4180847305f2175c2ec82c903d61c2c194809f028e2b840ed80130dd61d5c1c686a71376269c19c81bf043219dc34689c305de3334197813306b21d0430f827f03ae02ac143829f0392258464d8d7a86b314c446788d5260a1f3c0e3850309bd075e008827f06b2357c0eb43598022174c4de849d137e1c9c9b580d1009617f2177c0131b11086601b80131b121ba20dfc3010bae07ac2e98991045e25e4466864f13920a3c31183811b3103b604f80bb028e2b8402685d90026175c0f586eb026e2a240b48163064237f417e870b06f20edc1dd825704320bbc0df832901da26a20dfc2ef03b60af4076899312f60a241ac84fb037e35fc46a83110f9e258c626931b009623a227dc9930c3e292c31189d526922772076c75703b60ce40e387cd19361f3c3c1889311aa1d0427d8a3912ea4c6c3ef804b0be600cc4ca88e3133e37d414984a5049603b227dc61f045e189c31189812692261a177ccb713c508662d782190d4232044f1421993be08bc4d0409f8176051c57081db009a004c0f586eb013e086427f82ef151205a40b183211bfa0bf41dd84fb10de33c447e8689227607ac87a822d1db2230c10d897291fb004c02681470176027c10c82ef02d207ac4378cf102c60c8417e85d91bfa076c5708a89077613ec37584d50d12049c11688fd21be41cc46189e3030a24e247ec8fd0bc2450247ec1db1186278c49c8973030a086c75348c38d42277c4d08971136e09b41318ab690df013405d809f04320bbc009816302d20c846fe82fd076e0eec27d84ff03d6095c2d7801310de33e48c7486f802607ac1238cf921e916be4c686a1131113ee2eb85d90e1613fc00981eb0aae30f426a918f0bbe43d2177c4ff0a1217640098301207a11cc26a82f90a9e00dc67c86e88433027c05d8147009a174c10c830105de0fdc1fc847310420be2239c6a10d4a273a17cca2f0d4e272a177c3010bb2004c81c82e10a0629044e791770d4213544e5812919962f3210cc04d002607ac544816902c60c8417e83b70776086487882ef22f2095c123897485df44dc2eb85d304da09ac8bd8fc50cae11fc0bc813a813f02ec02685d90026175c2e9809f05de2a240b4816313360c846fe870b13b2086489b822f04da260c239917a85df287418089c50d460b841648a1885c340e417891368593174c1fb85530b5d027e0a38a1d0176013400981eb05c20be404f8a8902d2058c4cd83211bfa0bf44ec83b7077608bc12b8982813f28741c6875715c2076c3758301138a) (ReplayFast.packedGroup 6 0x5a454b816282ff1a7c2e98143181e124c023804d0bb2004c180817f097e2ce49bc84d50ab61bf4383819f030e142428384fd024e06a41709097128626ec0c28924835307ac37582ed128627344dd8759124a06146508009214d067e34f849303d61bac0d482e3205240ac8018d57204e405427c850500e200240888ddf06721edc4f08ca1033d0b8e0f582eb0f1106a61808011128626ec0d489c1180612bc4c888e7019e083605888288353250c1bf81a9105202f417741a99286169c00880ab1abe072c4de87cb0a660f8c432850a82ff1a7c18085d30286303c023804d002207ac12f820d128605fc0d484ff05c6270418280d101e62ed412c8978860b3e0c13582ef81662644473839f05cf0a8413d42e38602004460184af1322033c1358f828353097c1808011208e06a44de83e31382300c2578991019e09ac7c341a9928600446af84b9095606a47c3417f9286174c0a18c0f008e004451a850902fe0f6c6af84b909563f4c0d4c8e7016627020bfc453235232ec8d84143828606a409d809f8ba6155c0bf809e84bf2bec12f914d0a02457a12fc5030a124512106c2eb05e22dea0d4c73d028701342e9814307ee103c66e414384be01340a1821f008e061c00981690ba62a142ff820d05c614d40d442e3841a097c2e98a850bf201340a1821f008e061c009816905de0b8c57d82e720510bbe12f85d3150a17e40268143043e011c0c3801302d2411481c8b7b05cf298459c863909110b8e175904b14c2300c31c89a104da419a0d4c2170d4a0c3c822903520961b5417380311146326c6f488ff121a169c1f181cb035201a41358522855b2b0409d420d8286242412f89cb0636011c29b89430b4e2a144de85d30bfe17e4156804d043e061c009816903d604ec2ac82e31382300c31c89910ea6123c1c483b9015608b40e58033041a1f2a171c1eb07c640642f084ed20910b2682182eb20d50ad682e82eb20790a461368f8884cb0044132425f84be04ea132c27d04fe0a84068425f806e004c0f5854f0dc228ca10fc5d90ba6319436341a98396313405989051806243a0c3ca41160a23fa0a1c143006e0c7c18e83210276004c2e985ff0a9a04c20a1c04d0736004c2e982fb05fa058c358813b01bf15540bd409f94ce17fa023c09f008e0c1409d4047809a004c04f81690736058c19082fd0d6228643a2869f01be011c0a381432635051e2e985ff096e0f520a1c3c31336253c008843105560a9450b88f3019e260c66380b113ea029430980831e19011e24982dd0022098413f8d9b04fa0a840558d5f01a225ac14388f313ce117418c879f0a7e011c423821e81fb03f40c38fb881fb09ac138913e81db004413240df8d12027a05dc0ed04f9027e4a781db009a176400985d703d6174c04f89d9028e02ec3a3874505f6271436380df0292050c09e89130aae0cbc66e813b092603f417482b10f7226c41998329025204943888a1b09aa2834497855b0eb21644845908703524a1c53292bb0b56385c41140fd8022097c89f80fd04fa266c1388fb904cb03dc06740fda27e004407e80ed019e266c1388fb884bf253c09e89130022097c13e899b041609ac136896b17ea3f3212fc01101fa03b44cd80cf04d6061e1368fcc81db03f4008827f053e357c02b40df828e013405d874705f627143a2894f013e27641bf81eb01be405c813904104da266c13e8895053e0a84151898312d623cc50b824704860c2c0b640df813e276419c809f13b207ac2e985d90176051c026874705f61b1c4e282b113620ca450d83570eb21d144a7837f03b61bac80182df01be24bc6f7859904da266c13e82870865037e0ed81eb06de0b6c06e812b0cee0a1c5068591091902ee04f89d9009a1bac18089c501da286405d86fd030e037c19c821881bf1bac04f80ed1432013405d86fd030e276450d83570eb20b242ad8301138a253c1bf81db03d6411480b902720720b8c8028185125e097c06f8c9b103a0a1c11f8db31305097e055826b13360e7c601827b0542280405988f281bf409c0189045060227144a785d900263e04669927b01be055c724903c830f276450d8357060227144a785d9027a244c5e68677030e20d4506869b0b220494391892f118e06143bf4187929e0c044e282e905da1ee484940bb860227144ec894f142a02ec132825e81db0c044e28147013e27644a7804d030e03b437e8a15017609960ca8b5e81db1b3418089c513b2176450d826513621a5c158867d01d9099650d894f0602271409e89130d9a27642ec812904ca283434a892f0cf606145af90a0830f1b340a3809f13b2253c026825f0dfa0a440c38265163224ba0c3ca1b0d9a17640c389b085230c044e289d9129e0ac44d88265125e061410c42658bb207ac1b78bef05b5097e18089c513b2253c50a80bb032a086680182eb2021051e4a7809f13b20dfc0ed804d0ba60ee41e48307006e28640a38913043226c418e8325160a25ac132825f06a60d5c4c18a1b119a17ea132c28b0532266c1918a1684bf150c3ad85c48433051c489803714321d6c1e483b9129e027c4ec837f009a0d4410c8301063e1a7c3a2896b04fa266c145825e84330af40a38913006e286404f89d9009a17642e989c5160a1b1c15880bb0dfa286c0c3c6971811051e01b8a19013e276402685d90ba6)) (q (ReplayFast.packedGroup 6 0x12446f586fd0e0e08344a9894912ae383c307903f0672402a106c319041a0c8c18a89928647169c0ed8829016226544cb89a30a660d5c185420d93ba08344cf43198b4e076c47688eb11f623a4299835711ee0c2e2ca875d0c1e4f7439242ef84ca06a4177894b133228143ae828f061623bc18ac0b105230a447bf430b938226641c181db03d603641558b59045a0374299803300960d3c4878c19061a32a2177c2650352124c0f582ef05c612e4155822d01ba00cc025834f061602f44c88995120a14cc1d987b118310c2e4a1893f12a623fc1c1828f0c4a077c18692b885c70b8c49f80b511b90bbe00885d71f063dfc7c483e308ca09b47c2899505c312c421f41c38286174c607819f028a01343a387450d62014407681c305c22222171c0bd0166238a170c19f028a050c2e98c0f009a1d1435880510e8e03b460a41c38ba60cbc60a80110bae1ecc6af84ab096209fc21f82e105c60bbc0e18043084a23bc31288f683873a5474c81c31d350bbe306887f1efd0b8e0f59031203e086c74e42e184fe24ec46f896f12d2257431280b31f1103b600885d7095a12cc25d84b704ca10fc05d832f0be603b43cb8e951d323a6c74e81c388ca1b8a076cb65120102ee25d8cb480a301340a286b10e8a1d1c0cf85d30286303c0238187065e00cc05d80ed0386014402585f30493092449f894711ba254c170894b0c4a0f8c05a8fd685c30a3424980130022175c37584a9092225246f586fd0e0e255c70785950c1e0d5c39288c50f06224c0758271093d092624980110bae076c2d3814b132227244de88e70eba14cc0588c330f2a1e0c4258875049227042548491137e37ac2ca86fd1399092631283a8838703b4019849305c2069c124814b132227241718057137a12bc29989c10766070c19b42e3897212ac47389c1016218943cc42498022175c4a1893f04161ecc25c84ab096223744a5843f1625069e25d84b700ad05160cf85d3028601342ec81a7049205140cf817f0ba6050c60785c3008e0c040c3814706564b44019805100960b8c0a589bd11ce2cf42568d8113810b8e17185d3128625544a3830f0bf2124c256894b07c60eb2124c19f0ba6050c026801104910b864b0814b127505160cf8143009a00442e981450493357c0d4839f05c218ec2fc4145828601340a2839f04f60a7c0a34145828a067c0bf8249208a0c1427089928493067c0a1804d0bb2174c0d3c747049105160cf817f028601342ec85d3072a05140d382ef13420924182d03504d63e2a177c145034e050c2eb8011009a1c1c6f5819f02fe174c607827f17ee182c6fb8a06828b050c008804d072a067c6af81a905c211fc0a242e18bb2174c3a9827d0a7a1b1a0d4c011019e12bc06b41a78286175c008804d0e0e37ac198819f02fe174c60781a704c209fc30590531bee3e2c0d48069088a4a5a0d3c047034e050c2eb8011009a1c1c6f586ff033e05fc2e98c0f09260b8466385350eb6166c4fe89490352265c2c581db0e8a0e242488cab017a27ca170c143009a17641ca819f02fe174c22281a904931b1c17d831f028d06a653c83da834f013438383950dfe05fc0a18493008e25445108a2303b6169c3ad8535034e27dc2ca8825261a18d499489b2834f011c026870712a2169c0a185d7002237ac1ca819f02fe174c60784a9096612d450181a701a209943058df6833f05fc2e98143181e124c023804d0bb2004c2eb86eb026e05a40b1839b06420bf43a286b1033e1364124871103524ca43ac82e112a228844d981db0b4e14d431a83150cfa22b444b887d126216440938a0e85c3124c008859b0b160b8418285350a620b8c1778d5f09721eec13f88f9193631344d0430583b6162c2cd87590b82209460287c5261a0bbc31a89af024e248c1b18d0485df162c50889b706ba049c682893485c325544a0853506ba18d433e88a484930e6c2e986eb0dfe334466380110bae37ac249826501ae0bbc25d84b7119a02941248951140627a447a89f7130a0f8c05980831e15092600880d704920b844aa8949128e252c46e875b0b1207845b742e185c60b843ad89df14c206546c642ef849200442eb8deb09260bbc25c83050a6a28844aa89df1342281c4fd8a27032a108c31290b8860b382c0d3801101ae0b844a4894b12a6237449f84230c4a02d47f042ef9c16004406b824905c6069c1708949128e252c4a9893f0b12108c3128e3716dd0b860ed82e113aa27cc0ca837f0b124faa170c1db05c2264c4cb819507fd0b8e29a853313d90b860ed8389017a32ac42285630ac23f720d3c9511406287c0d3899c8353288c516859b0eb614d40d484a90966099417041a992ae27f42c48dd504ca282463c89a2833f050c0cf81a885c3255c5048a29034e268a165c4ab0bf109262d385a3129506a62bf80110bae09220cfc04d0e0e1bf400981690736058c19082fd0d621d1409b817f0286011c25f8b390ebe067c0d482cb123624dc0ed85a7126a1d6c249850d10c21e1c2ca8cc712550b2e00982ca835314d40938934833f04dc2e98c0f0926067c1aa81a90b4e06141bf81c70f9621942dc850c83530774249895512ae1d6c29a85990e32168c4a584a9095a12bc248894912a62374055860f01024f6a0cfc1dd128a277c4f085a70eb614d42cc871882ff0134009869f02fe) (q (ReplayFast.packedGroup 6 0x24dc1498e3901060d8425043578f820d5c4c3898b0536183c1b184a086af0a4c71c835f1ee23d1c250826d1345059e01b8011014e02042eb8deb03d612f42fb8969123a256c4b684230f8235da040c3a10ba6303c25c84af06ae02042b58167009633b21c0c1eb11ee23ec46d88f511c2183c0438d770ca615c47b442ef8ba6176401a86c701d21d1402383a1181e00442eb86eb05de12e425584b11ae2028c1d6837f11be0c541c0437f83d609641bf891f125a2ed471c808307550dfe0f582590f820dfc1d9c98b14122ed471c83aa86ff0dfc0558c0c875b07ac00880a304b223b44fc89f313fa24ac32d86110f822ed41d5cd7708ca3dc2177c0e9008e004437582ef095212bc0518c0d015603341d589d3132e08bc32d43ab83d60044051825907020eac48f934b126e020c1d243ab83d609643e0837f1316278471c881f0fc50dfe0f582590f8238441b183a5130e25ec1bf860f103d0e961498e3909410e060f5825911c623a411788e086ff261c48f87c10d910bbe2e985d9006a1b1c01b80e90d3e011c1d082ef096a0d5c2b58167026e0d744b7896b12ce25a44b2891d0eba168c70881dd16dd0d760f582ab009608b21abc5d3181e07ac07c80f701e64c6c12c808085df174c6078047074200d43a281c300220d42163c1eb123e2bfc5da41c384fa09fc44a829f1a5a0202074c0350e8a011c1d08011095a12ec0288350810307ac4b5895b12d20b5c4b24051854609f201ac047172e199402383a1172e014401b83c90ba6175c01a80ab06b900d60288037006a0f041e481eb0102095c4c4408180a200dc01a8a2706ae011c5cb861f0102331c4fd40818106184c28f403586ae078402880371c16011c1d08b9705de0f041e48493002600440f580351132224c3ce80e9088a0e04055847f074a020429a93790dfa095c05281b11c220eaa040c05106ae00d444c879d01d20e0405583a5008e2e5c23f8445112600dc70583a105de0b1c1e083c90ba6303c24980110102070c03d80a5186a08f41bf41c3888a07840f582550e62070c2ca83ab90ea168c4c08a05010630d21d2c3c1079207ac50b8c3500f6020c12a8982810307ac29a85430a76285c4898a0d186a01ec0408083024e095448f4381808e0e845cb8051006e0f242e985d706bb09ec165865082ef004c0bb8165063a04c2074c03500a20f041e481eb01d20d7412b897e86bb00dc66340e991224ddc02383a1172e0bbc1638051006e0f043758cc7047a00444fc80a50e6227f430885bb036224aa01ac357008e2e5c02880350c3e314c01b8cc713f100d61ab8051008e0e845cb82ef058e0f041e4861f092600443758445070208f4149808306ba029446287310f0638e407480351e8e02ac135827b133d0e061e083c903d60dfc01a860f04ae1cc44c5437f87820f240f58257130d0d76222801103d608f404180a50e6238e401a8f391452090c2ca872486b3261c307898a86af014402383a1172e0bbc16383c1079207ac375835704ae23821abc03711f223dc1e0861f09260d5c39888fa86af18441b0861711224ddc39085bb0cfa19ec46d88e5025623c2177c4bb05dd0b1e0238011058e12b4628835181a6303219bc1eb11e6238447788eb05af0f8c5da42c78cee014401b830707820f240238b970c3e124c0f58257058e23cc47b88f911c214d414a85c90dad0b1e0f5805107820f2416b8257008e22bc01b8e0b0cee0c1c5cb861f038a0c7c1958325066e0d4450b89d91306271416389b086a314d436b88ab115a224c3d78c531392341c48b43379c16272c51389df131226dc163c3530536078415883a50d16224c97e8035048e0b1a16bc051006e176434b8325028d01460238b970c3e0e842e98c0f0bb2004c00881eb0dd60bf433282ef061619dc66c8c0d1c5611fc05d80dd009a0d3c39483370caa12f42fb82d719f21a6c2bf8127077e028c0288c0b03860d4447688db11de23d44708423010e35da1a8c35118a622449bb87210c8e183c495435193f225bc4c38b4713690cde2e981eb096217f40ba822c86470a74152895f09561b7a18cc6650ba607142fc829f0956257a185c6650b86175c2e986e9191e071402684ab053e1942182c8770c8e1f044628da311ed0bbe2eb85d3095e06b40618650849319942e185d703d6174c5e68c8f038a12ac67b8650838707ac51488fb13fa070c4c5420d86f60d020e1c0830c262ed47ba84ff1ed106b62eb85d3095e0b9c328419f84361e620bfc4950b124a820a2c0330f31050e23f80110bae174c06984bb0ca102ee23f801104ee03e40694051942e23cc50d8c53125e22449bb8646809b19940f585d3038a17e420e822c808f174c02680470286170c607817f033e051401b805106021ba40e18187065e00cc05d841d0bfa012c11481ad073e300c07641ad8926176400881eb0dd606a4124874912be0374254834f0e520b5c34d81270146096410688dd12ae246c0d6893c841b076c2d3814b139226f44df89cd0a660c2a0e1d04b038606a47c58305127e083425684bb1c4d08362b285d70ba619444cc846d20cd070e1cf8c030ea603b453c86de81db00440f5829f045a337c13d4051828a00dc0cf85d30286303c023804d0e8e1d14358805101da070c177820d062b0a7c13e420d895e12ac2548493002600442eb86eb0352) (ReplayFast.packedGroup 6 0x174c0e983990d961c2c01a813b03d611cc246836386c607742a7849d865204c224ac5d319b217640e983990d960e741dd81d1027600442eb8a4d087e31cc334871b08e61254246c48d21a91256009836303ba153c097448da2da471483391ef067234ca239d1a32082464451a913e8867011c66c85d90bae2b24389803502762b042bf44319382264431389ce87d7175c2ec804719b22b2438981d1006a04ec00985d304a60fac999442594c617fa1ffc1e103be2362153c011054e0a7406943bf9e360ba47ac43b38022175c2e9827725350eb62c38c0487571b7498943a5802604ba0bdc1650b9a155c0bd43638d3e155c17c81dc858f0b1c1dc8035008e04ec0be81d285a31e5c46f8b5b12010b1e1dc804700260b1c1b1831f1c550b1e1e08035058e1cc4168813a86c700d401b85d30bfe011c09d854d02ee33621a8c5d30bfd0b5e0628e06806b00d425b84b307b50b1e1e083b910f1073e2ec85d70e160e4c16340358ba6011c00981eb039e00dc01a84b90bfa0d74155822d01ee294a165c2d7121d0b1e2ec80110bae1c2c6ff914901a60f0c13e4035859612c401a81cf006e174c00882c708aa0d44050835f03cb17f42ec85d703ca0a94385837501b90d7e0f592e886a312c42548035008e176400980110bae0d4406981d514a60e4c537871286a3011c01a820d0ba60d42163c2cb0962011c01a820d0ba60b1c1a8c0810bf90b1e02385d3181e00d410682cb095212c41a881eb04b20cdc00880d306be01fc16381b1076e07521afc71b131a260c4c3898112fa25d42d2829b161a02d4356435183d609643d980810e363d7c1a0831583d60e92165c047006a073c10680370b8617640f585d30dd60b2c36586e9062a09641b182ef06a20d7c1d2cf3b048e3dc21afc1eb0ba6303c12c82ef06a22ed42ec86cb09260d7c38d84ab074a0eac5158a1711ee27ac4fc89c9185e24cc3ab85a503c214cc32f859719e90eae30989ff0c46265a1d2cf751e8e3d541758b4286bf00442eb81eb04fe0d5c055843f1aee11944778a0513e6184c9ed43518ba61764365898d1306261c4bc86a71ef20d44310835713010bbe1af82ef12fd0d8e2ec85d703621ca41b4870a862b00440f585d3014a028c1b9825707760a9414e81d50bfa12ac06942e194c617f2165c1cf008e0e6401a820d0bb2004c00885d7059610fc17080d304fa0f0c970870b0e261cc4346933285c3011c1cc81d48597011c0e7803707320bec0ac84ab00aa175c17e80350bb207ac2e98b290bfa08b41e1880a841b174c2eb864f0c9a11fc1ce84ab04f60a7c2fe41cf806a174c2eb81cf059619320e7c035008e174c2ec86c1039e0be40ee820d05c20d8c18a871a870309146d2436389562cf21abc0cd04fd0d464c689870c4625d2170c3150aca0b8218ac08107a90b8600880d305c10be61cc8ec885c3174c60780110bae3fe48e2916d04d6266c4cc83e308ce265417091dc83bb0c5417c8a18839f174c0ee85d30bb200d4360804700260f54074816519ce175c0f585d30bf212ac326808106a2073c1dc83bb04590c562398a1d0d462712074c399173102061ce8314806b011c01a874501d202043588c0d06ae0f521b0c31b1bd10d5e2e98d9b03ba0d4600885d30596034a16bc1eb1226243416b890286832c344be415580860552177c35f06ae247a106c5d303bb12e42fc4081810212e46a040818026020437e86ff05de176426c81eb0ba600d4363832901d21bac1b081dd06ea0d420eec5d7002237ac1a08363095224b44778a0513aa270450189ad03ba0a4c3ae818b04190d064c38979123e25ec4708977130a1d7414d837b03ba062c1a04363802202840f587e306be35dc1b185711ed20dfe1238f3686c727dc4ed8a1f0c26207a1b0c0470742004c008808105de30342ec81eb0ba600d436383290e8a1174069827d07860d461a8813286bf0d8403f835e86c3236c041892a86a31a3439842ef806a02042e985d912521b1a040c5d30bb200d436380370e8a011c1d080130bae02046068e2b05de0d44706871086a3004c00885d706a212d4257843f14dd0d46009801106a202940d883c3024e09f4999847901a50d4600980110952034c13e83c30362115453742ef808e303401a87450742176400885d7112a0dcc06e82a71816034c23c8711116629d43be40818ba603a400881eb0102085c177835104b23054051435181d2174c040821706a212ac2fe435f86ae23b21acce3906b10d463758047006a1d1407485d301020bbc00880a7181e175c0f5843f06a20fec25c83ad06be236c48f892d126e2ed404183611aee119c1d2435f8bae004421f83ad014e07ac1ab83b30bae004421f83ad06ae029c0f586eb06be2ed46bb86530c3601b47aa8f711e8e3ce40888465006207c49de435f8bae004421f83ad014e1bac470898713020dfc30787071eca108c4c243578f82021c470435181d2174c5e2808085df085c2e981c3896217f2040c01105de1c1c2e985d9006a1b1c0748745008e0e8460786eb010212a425884b503860d420b3c2a50f65020600985d909b200dc2e98c0f092600440f5889f014e02040b388ed13f227d44fe892b13ee196c3ae86110f82166c5da8f6909ee32820b3c0370022029c04085d71bd6004c2ec84d90ba6303c1c08167092202ac0668357123e)))) (q (q (ReplayFast.packedGroup 6 0x233401a85d305c60ca42fc42e3814604ec1ba88cd083a0b8c01a8a6307aa0ca61af82c685c707ac1e4825683cb385406840a38efa00440f5813b014612cc51b92ec814704ec04f80350022175c2e9835f01460b8425480d1088e19446638037058e0792051c77d06be00d400881eb01460dcc12b82a505c60c5416383d4862b17642eb8e0d0e150b8e00881eb0efa028c1b98257064604ea170c1e700690aa6254848f03d3145c09d40f985c22cf2058c2e3129623bc058899881eb3fdc2f08fb0813f07a407a80f91bfe027c01a85d9002600442eb81eb055204ec25c84b5097610fc0e88c0d1176056c385849d16790aa601a85470a92170c0f480f5013e175c2e98c7f03aa303432b83bb092907a6046809e82f700dc2fc41678a8a04ba07cc0f50bb2175c0ea8c0d07261c4a07ac03501f203d42a585470fe2059a07ac03501f215142ec854901ea1a542a5801303d605ec1e08a3282f700d407c85450a96004c0d8812e81eb05ec04f803501f2151c07a83a10a92174c0f4837101ba0aac2ff41e9806a03e42a58545199905ee04f803501f2170c2a5854500260f2408381e9064a04c207ac5d3006a03e42a385490bf2027c0bd80f501f203142eb80c30ba6195c2e1866882f700d407c81678a8e152c2a485450026057e0e7813081f3027c09d84b9097603e407b836281770b1c2fc409f817600d404f854b0276056c0bd80110ba617e40a384ad0cca02040af40bb806a027c2a5813b02b605ec05d81d103a6011c1db85b30a5502ee2ec85d719b22b24385409f806a17642eb81eb02ce027c1b782a9006e1524194813b0e6e1c2c1d082c7181a02ec06e42a982f6015404f81cf8ba63274662409f82ce073c1bb80350bb2004c00885d7055206c40988303013e0e8438988bb08aa0d7c052409f839e059c1bb8731006a073c0098131060605ec0ea80470a8a027c2ec80110ba613ac34685250d861d141a8808116a6034a0e7c17b039e3332154c3930919073e01a8545027617642eb80d50e121c441d0848c82cf05ec02a8035002207ac2e981cf014602840b382a90966095c09d83c10a9210920b3c16706d90b8601b82e0839f05ec01a85d90026175c18a873719c6151409d81cf0e22035606a88ba839f07ac18a817b00aa073c2e983290bfd0eae25684b3087d0db602a836383d6174c59e8361806e39c2153c0550ba633120e7c01303d60c94219822d19ca1a44671417b82f6073c01a815b002604b41b082a70bb2175c0d893c524d50d8615381cf006a05ec0ad85d70022066c2a3813b096210fc009831511764f1a18ac01302590a9e00880350a8e04ec25880a501460dcc0cd81eb06be0a9c12b43139302261c310898c810b07ac12c8f0f062a02147a441cf806a151c09d84b1033600440f581cf014a0d7c1b682a7854e07520e7c03502f6056c2eb80110336151c09d84b1087e12dc2e981cf0c9a0e8401a85d90026175c671848d11764ed471a8710839f00d40bd815b0bae00440cd8547027612c421f85d9002607ac0e780d3039a03c46728ce3091a22ec9d441cf806a05ec0ad819b002607ac0ea8c0d076e0ee40e782db03621a4c097417b82f60eec0e942c78d5e1d4a0bdc0350a8e04ec0bd840b0a5505ee01a85470276066c00883bd01e2057e06981d081e30e7413e409f806a00440af8add073214f4180809f0336151c09d83bd097209f4069409f806a057c180839905f60c7c3598350808f174c23e83f4806b011c01a82c70276027c2ab817b07321b7417e409f81e200d409d82c7008e182c6568361013e05ee0bd80f1008e176400985d714a60594189436182f603c401a813b008e176400985d70aaa1734529831399b22b24114848515b108a62eb85d319b2217c0e9417b806a0ab2078c03502762b0402382c7006a04ec1b1817b0d3e04dc29785d90026174c1d583a1181a0fac3638bfd045210e42a684f106260d8407889ec8627011c1d583a10ba61764163803502760d8c0bd801307d61b1c5fe848d045210e4278854d181a1a7c09b852f0bae1c442bf842106c202ac50c89ed062605bc3d387ad10961e0c2378357018a268447c84a5008a30c2237c9ed140e298424b85a308dd0c4e0f585d3062626dc67284958cd217e2246c01306860da41b2812c81e3004c0f580f1192e04b2078c377025603740d889b7050e03c403d8ba311f110e602383a10ba61764163803502760d8c0bd801307d61b1c5fe869f026e14bc0f58a330cee1a5437e8473144228442c38a190b36130421c44738636312431b4229808e0e842e985d9058e00d409d836302f6004c1f586c717fa1a7c09b852f03d6244c114854d1466244433b86950dfa24542cd84c10b0e10e628684dd260a218a114c3a10ba60d4421982290bf2317406e44338ba632f21f5c3a10aae1ac471543ab808e0b1c01a813b06c605ec2e983aa82f7004c2e98cad02f50d8e01a813b008e176400985d70ba633640e98ac90e160e641ce86cb07d610cc59c847306c610e48ca914322fe41141368501133510e6023803502762b242eb85d919b21c2c0e983b707760e6438983eb002610cc59c855b092a3534980836308e6174c365848d06be10e2246c01103d6028c12a82ef1e563c6c5878f4c86c7336400981eb06c511ce009843316720fac2eb85d9008e336456487130ab6) (q (ReplayFast.packedGroup 6 0x1d1454a813b014e0a7c601827b01da357c023832b02c214aa053c13b12be027c01a813b0e8a2a543a4861f002607ac0cd8639095e12a423d85250a56058405381751161029e0518011014a0f0c0d883c3050e027c0518011014a04ec24980a10cee1bac177834309d6322437e80a7127a247c4bd898b030a0c12053c83d01aa207c0538359129103565cf89d2814f06143b3881e8143028406a82a7035a029c04f82b3025a0c52153c3b7054d0ace39880350a96151406a81ad0bb2004c2eb870b06ce04c206ac1ad014e027c01a80130e921d1406a83c906560c9415940d5806a029c3a2801303d60c2c2a280d486170c2c09d42b386be0acc09d412d8022175c2e9813b049204b4191424988fe213c0f2412d87224cda050c1ad06ca0d9c01a801302ce04b405081ad014e027c01a87490e8a0d8c09d40a18022028c0d6832b06ba02840538035064e09241b4830315e20ef43208bb107b50da62ec85d727150926008809f014e004c01a8167035a0cac1ae81e5064e17642eb938b0ec60c0c0ba8248864f004c0978133064e22a21b2c03500260d940b38315835a029c04f803502760c541db83c319ae0d7a1b2c035013e029c0d687490e8a0d8c1ba813a86c70d7c1e4830a86bf170c5cc80130022175c185832b02c20d7c546852a86bf066c2a3815f027614ac06884b704f62f92163c54302dd06b601a82c70a8e04ec2eb8011033612dc2e980a7077a027c6af865126620c2a0d3c057034e03dc0d643238c9e12b432b43158bb2175c55e42c7806a0c8c05386df02750a9e1bb8314814f00d42e980a70ad20a9c18f82c70276151c2ff42ff935a189c4c742c7854e029c18f80350ad2051a153c035014e309c1638013054e0eec1e1853d02ba1cc418a812c854f029c2ec85d7054e03741c78abc85c316b40e542a7814e00d42b485d90022175c1db82fb05fa057428d852102760bfc1b587130afe0a9c17042ff814e0edc17e803505f6146c09d852102ba15a42ec85d70e1215fc17f82a7896a12c415342ff814e0bf401a82fb0a3604ec0ae85690022175c170c43f033612bc15342c7806a17642eb81eb19ca0c7467882ff05b61af41b8870a856715140984295818e09fa115c19b07b505ee138826d1e0d03ce0f5829f045a0ee413e40a7806a029c0cd80f307b503ee13590e881eb04ec28b848881e700d4053819b002607ac254813b0a8a152c5198c9d0261029e04f85d90bae029c13283b70e62380206ac54b146502ee0f5835f1f61029e008809f01ae00d400981eb0ba602ec05380b10976327c0af813b0a8a15242a585ff045628ca053c011013e035c05181eb01e6029c008809f01ae028c1c980d501ea25d449f8999132216ac1c281db06a607ac19c8f911f1e34840e482df047e215207ac33904da3e4206ac99304da07ac15940bb81760354008809f01ae028c0f580f39f4e03f44ba82471f95035605380bb01aa004404f80d7014603cc07a80fb130208bc4cc40fb9c1603ec4c3822f133d03ee3128975127e26844c88353052a076c2d58385061e0ac41da8739131e1f3c48281c9024a061449040f593ba264c31289d481e707ac7ce8fb11fee200c7f840d58022027c06b803503d600dc5db871b01e902ee053809f006a174c058815f0176035401b8bb7074617f415580dc81ab174c01a809f0162057c2fc40bb8ba600d4053809f0162057c2ec85d7076e03541b880bb0e1503561e08035014e027c058815f0bb2175c59e8549176e04ec385871301aa0ddc44140a78022027c06b80a3006a174c07980fb02f61c6c1ca82c706860f0c1b480a705c232942fc42e18022029c06b81eb05c105ee00880d703d605ec0538d4b05c302c41778f110bc23c120bdc01300220da41a181b10772029445484bb027615143e840fb81e600d407d8103827603fe2a381b881f712cc38d8395058e331a079c0fb01e6004404f80d7006a0e4c05884b5037103ee0798011013e035c07f87310022027c06b80f30bae10fc07f8343077222a41ca83bb014600d42ec80130e1222ec44181b1026202942a5813b097603ec1b140ff814600441db83c307820dac1b28369014e0214177810301fe220c2eb80350bb20354384848d176e012c0a340f38146027c0bd83c306d20b84079417b86860ee41dd8395115205ec1708035002217642eb843f11761cc4384439383d603d20bdc011013e035c0518013026604c40d882e1014a12e446040f38022035c0538ca501620bbc78740a3806a028c079815f8a8e12e409d40f9833e17e2079c77d014603cc07d8099006a04ec2a28a6881e703cc531815f078222e2079c77d014603e440a817b01e600d42e985ff033f152409d417b833e09fa07cc0a301f21df4051809f006a06a409d85450a9605ea1bac01302cf152c0b3417b81320e9207cc5d3193e03e20afc5d302f6298a051c0350026028c2a285490a96151c02a815e864715241a8419f8bb2175c2e984471c021d24466864c814707ac05188cd06ea067c68a832286db17848d643238bae07ac2e9864f02ae0c8c12b435f84da3e92194c07122ad067e01a80a3119a174c0cf819b03d60dd497385fc85c700c41e2419f81460dd4466809f002207ac068827f01620b8c38d8fb11f823f341af82571a520f2415281a505fa3fe417588e71392067c4b042e38146) (ReplayFast.packedGroup 6 0x178c2f2907d210241c427f80310f864a0c83982eb04da08521d8c11922410eae1d5813a875b115c32a43958032006c73b4393872a00b41c94395872a3dfc0118e7e872b00a401383948757101457243a38746465c2ba9182874715c42b9918c872b007c74a4393804e00847414391916604d21c7c66703890a7e14f822c86ef0e2c3fe437580c629da1b5c1df07610da629883ac86cf00bc6a343658222372a1b1c02917190866193821886bf01b451d4311862234221acc40519f502be24180ae868b043c6c74327826e2d7a191c10f155d0c660878a64862b044c3df430b82261d92026c31900990c16204852885df01bc59142e18b1a3412159c06918550a9e0868aee8543045415b4289871a0b8211dc02d1639084e3358b28839f19d466d41c387322ff20dbc54f187906b62438d10832315340ce415182222aea0a7c10d17d9040608a888c81731b64335869506e22cca05bc07117f5013e25c804f174d022606e82331a55012699f801500aa01d4080403f9aaa0f6a01dc851244a00ec024802510b2042401f80630ef101260128859021200fc3bc88510a0202dc05c842102a20124842814f1e3d0126912802500660424959814d07de0fec17480490111054601f8859004a04246f8414f88ae374a0a6d225004a053c95940b9804a2164084803f0ef214040a680b905d237c40db40b990b2201c42887a10212054415d819100e2216440381090576214490682312402422205bc02510b2042401f877910a2489428087a10366054405c83ed05da02da0a6c06d00e2426205cc025007e02e4084850110a21e840d9815105ba21643bc8137029a37c4849414d99b20f8425f85e5029a175433881ad00da06de0389088835b003c0cfc5810885053636586c30a4e067a05cc0250212140442887a10366054442c803f0ef2489495982e9016f0fec55383dd07b611641a64049a41a1e8405b80b9029a0124108414fa41a1e840a78049273d02261ed800f1f26426406b80d11852114c6dd403f90a21e8408480250a0248940db81ad148a00fc0a681b307f60fbc236920b002e006401981cf038611b422e83e10026003c1ee83db169e2e1410980d701a20a8425a8089020e082461482b30457177488a42139f7a30a478341cf802e00641fd803308ba0f84009800f07ba0f6c5c281cf01ae034425a8dbb013a30a410490f2839f301c6148f08836f005c4289225004a140490687a1001e06dc0e7821325660fbc1fd8041007e11741088e1304c206cc0da80d707ba0f6c26d84451e122d545c08fc6842714044298c5910a248940078f4316aa44e41f683fb1ab5073e0e78b17036d073e0db801900061404429922310a2004c0848213039e070c87683cd21de0cf453d81b30d763e945d08109001e035c22e848517a6438a0e1c7a1244a009495982e90385084e00c920d0f424894012800f21be4acc1f78041007e11741088e1304c202f40d980d71f4d06de4288501036e48343d09225004a042400792b307de010401f845d042608440a682e904c206cc05e80d71f2506de00b80190006140442988b52446214425f80130212003c78f9085039e2d548499089079a42545b3833b17a61bd4056823b0472117c14487f4835b00644288859100e483408481ad213e41f45f6908e835b21440128501002e06b40db41cf8f42489401283ed05da070e01f814e836f44fc7a48dd3088a115c69e9152835b48343d09225004a003c95983ef008200fc22e82130422384c1748261036606d406b8fcc82f71134032856f249103ee1ce839702c1011e1218c92806b00d402380bb8a8e029e2e181b8814701540e740a18ba62e5204fcde1048a091c78640478276011c2e985c70966070a042c5d70ba6194425d80b0808f011c13080a7013e00d427a80130022175c09d81a901fa021413783450ab6028405d80a304da03562ef8fbe81473fc47f480a31f390286009801104de03f401a84f504e202841358c8d211e458c051c1150996480c57640a184e207ac07d4085827600d4042819b256d021606a809f008e098409d81a90146029c01a801101420fec0af84b10162029405d808502f618944c08b59010627ca042cff11fc2290c04240a1806a028406a85d307ea19641ee9291036e041206ac09f008e04ec05180a7006a06b415380d50bea0f6a06ac2610352254c4c3822b0ba6281405e80bb0fd60352153c2610352174c5eb84b3096212d4502898707ea02c406a80ba835b028409d8035002600442e9826f035a12cc39382ee835b00442eb822b087d011e0508035002600442eb8047035a09bc09d82a70756267a153c13b0cb20c144cc819b08ea0a9a182c659027600442eb85d308ba10fc177c4b107ea0a9e0db8524835b028c0238975014e027c2e9813b035206b425c84b5097612bc4cb899f13320fd430982a705de46ec23591aa85df11b423391d285674494888846522090a9e0f580d51f5d06b60d4897503d6174c2e38bd70962266405883f501aa3ec47d584651f51035606a82471fa9035612388271fe1011e05380a1013e00d4008827f01e604ec6af804701ee01540688b532525029e04f80350022175c0f585d3014e035409d8249095e12b43278cf70336028401a8a8d00aa06dc949412d82220ce421a40d5814e223c09d40a7813e00d400980110e92))) (q (ReplayFast.packedGroup 6 0x105618482f3006a160400e841508c72b0427d441586120bcc01a80e704c2160400e85d7002210fc06982ad896a0ab21e7c09b02cd093600881eb1afa015420a419180220eec1578d7c81cf00d417980e70b0213342ec8013079d039e01a8093049a264c179801d0bb2004c0c8846301ce1604724813a88c700d4049824d003a00442eb843f03d6115c12c897b08564dcc87b442b848e09147aa437b84b225ea0c8c035012609344c982f3003a176400980110bae174c1bd8b0b101a18ec2c0843f09aa06442fc437b806a024c12689d913260bcc00e84950bb2004c2e986c1037e428c36287e9241a10ac073858102762a3c723837a8857450c0f590fd13b200442eb85d3087e0fe44ea917f07c618244e8821b1dc20f5c5e4437b8ba617e42ff863d01e60a5402a430985e6176401a858100260c22126c2f3006a17640098581049a0c2626683ce849b0bcc01a8581003a176400980110bae13541268dc5087d093601a85d305e6160400985d909aa205c2788561003a07ac2158191158209741848871108209641268b0c861300d40f5825d10e2210412c8c9485e7125401a809305e6276c19f803501260bcc4ed8561003a175c0088443092a421428f89850bde288c3778a25068e2c2c231899d090a09ac7c942f3806a024c24a801d06120dec17981e70bae004422181eb0a46149c1308b0b13c61bb44f085ef12f614ac8398247213914ae0f585730d8a43d489d87e9241a07cc30445278a4600740f385d70022110c24a80350126264c2938573227609b41359191090a3f22293c523006a024c4c9801d03ce4214135826d1f26122484f4523803a175c0088443092a00d42b086f30de20cfc842851f0a460d1c5858463090a3e4c13589a30bde25d2291c035146217bc4c6451f806a091c4384463861200d42ec801303d6174c3a6875115d60ee41d1c54f0db6155c519437b8bae004422180350bb2004c2e98b4114ae0fdc07e827f104226744c98aeb0de61d344d243098bae004400e8443033637ac0dc42f3803a079c24a80350126425c2789177058f15cc4ed41e78bb2004c00885d719c2136200ec01d006a176400981e71b26066c2c184d70a8a4adc09d41e7806a024c2c2849503ce14ec4ed851f0bbe21c20f3c0350b0a024c84c81e70746276a0f3c495067e426200ec0350bb20074291852a803b125401a80930ba638c42c2853b13b6280c00e8a1507f213c41f18a7f13d1007624a853b03ce15a44d9801d09de125429d8a03006a024c4ed85d3069a1fac29384f10a4a118c23382c7144a1bbc3958a22858f1a7c09b80350c2a1abc4e38a2106120dec17988110f5e1f3c0e5895102b60b1c48a4569940600d404989db0ba638b451186ef144a0074277834d025204ac24987eb0a4e245449884f10a4a04dc2cc84630d5e197451041e789e62d3c0f383de8ac300d4524453b8ade15d484d452b892a00d404985d921320cfc4ed86b9074514a601a85d90a471ae42c2451f892a00d404981eb20e628f4879410782ea041a28ac5d90026391c28a851794a6058a24ac03503d643fc2ef919e87df125421a40a98062140c00792250f4248341f7845d0151142e08a86830d0e367a283c44509b6109c9679352853b498c38784f508ba2f4a13ec2451b39095e14e827d076e095a282c4b7027513f619e82b889f711e409d44dd84e209b47de43d987b2137227cc4bb01a513de302843f08ee04ea202c0351a450f66271840507b113b62e88d6309da1a52269c13b0a92153c26943718bde1cbc1b8820889e313c419c833f230113c684b833b216513b61b8872e880714446b48d3908060f6a26ec0e102750dfe1bf8f69048a446a1bfc24b06fd10561dc822c820f105407b8054815f181c07080770906307c59880af27fe1374991810689c335a421ec43d0dce0f6a083ca4d020e36ec1dd86aa88df0bc423744df80ee354a26ec48308a60fcc265c5190275132608a8c74898719cc35c44bd8a0220da250c115021e401224fc57302260cfc1e9875510a61ccc9118ba10cad12768ac918f1fce43048f4802906c9125e19d810d07d11256034806d1f311206240870e865b09b49108cf285ab0b5406e42f59aae0bd20b8c31b02e10a96152832c891b20b44298d428913160404b446f836a09ac35a445f85d60ce41f8444d805611b461686e4888f119c003418985d60cec0c44439822a13fc3e1443389d20f2a1e6c035079910760ad81d28817152c09d44098a661a3a025c32b00964b4204ec09d1b7d0a7e18f829e879301a413592430ed10ef6235827125310ec601280311d610b361d8800f059a2a121d8c3b1077a16741ee84db0792102c20490e10bca442c20e8c168813102421985e3081200ac08484ff14e611b487444098bc617948978117149e1022219c02b021213fc539846d083a178c52e441d836a130a205cfaf0bba4c921e4c3dd09b60f2420583b107ba136c1de85cf083a33ac084800f0886156c2648859084b201c913441d85d20bac08b840888174abc87343c98792437a204c5e520450f261d883bd0b3a173c2f290f121fa00c4084800f09fe0f4453987a5250611740548a70876304641d890f4878b49d4614854d02750ec61d8811921c90ec61de83b10232178c367911c876317941d843bd877a046483c43bd8b9e1674084800f20ea) (q (ReplayFast.packedGroup 6 0x11c2948085006a024c2ec80130022174c0ab8c0d0a46346c12984d702ce071c1f48e0f1326276c16582f304d612520e3c5d9008e14a4009812702ae174c68d825309ae059c0428523003a00d404982e924c618540d789ba8357015401a8093002600441f48b1b1c3a274402288e8834f02f419d826b1f45049e2b28046817b007401a8b1e810b011c05e8565010902f601a80470bb2004c05e8e47027612ac0f381259b560f6a05ec07f25ca04ea051c12713ad02162e9813b0916152c2aa83f680ff00d400885d70b0237aa023c047003a0ce405e803500fe160c02380a3003a176400985d3024a391c184813b06763e8c85f846708d613c427b83f526aa103404293310301049600e8047006a01fc05e85d3067606bc7d190bf08ce11ac27884f707f214642de813a817b00d403f8583008e028c00e81eb140602f40d381671b86131419a8333067606bc08a8da91f4642fc6d6813704d600a42b3855d13320dd413f93bf0c3e252c0e387c90f9e4aec46a81ab0e8224b45058125073e26b413d82bf050e0ed20d3c03500fe160c05e8a03008e028c00e85d90026135c26c8e470276069c7d1909504d6266413f888f014600d403f85830612004c2ec84d9008e185466784150a420fa20d3c0350026004437986f11416282430a8c25086e0ac44d640bd808e0ce400e407f808e028c00e80110bae07ac21f844300fe06dc22a825913020ce43f1407f8bae004422180a300fe06da05ac01d006a024c2ec80130ba61b2c0b483e9016a271410c87b9129d02d600e80350a0202ce19c84c480ff175c0088443087e011c051803503d6174c2e18455096612d4258858104b221041fa84f1016609fc5ba9331277e19340d88ccf073e03b40d392d10a420cdc57f807f068102ce05981eb04b2011c2eb85d30ca225d427b846d013d02ce0f58259008e175c2e982610ca213dc2368625013e261a023c0a3006a024c00885d703d6275405e843f0886011c4c980b5036e1154059837a836f00d42ec80130b261602059c23d0ba60fe400885d7087e07ac22a84b5096202cc19b40b583d6102c22a84b504b223a44bd80b3816a027a023c5d7002202f4221843f006a024c4ea80a303d6174c13f8b751a2a25ec059864d008e12cc20540b38026004401a8093277e383c2ec81eb073e16041738e4711d20974059809e808f00d404989d9002600449df8e0f03b607ac5ba8d1512f609fc30f801d0bb2174c4f1834b0eae0e344dd86cb02d2052c3538743206a408c46b823f05be011a05ec0350b06004c00880350126147c70789d50146276c1c7854b036e04ec1708993017a0c143a686af099a108c66389d2899b13747f043058a96257c09d42e1806a4cc4667839f0d5e03b40a341b7814600d404989db13aa004c008851f1c1e16ac2ec85d70ba6278c272838d04fe2dd4998834b0c3e19344dd81b7119e235495d87cf099a0c1426b8c890252049c39689a9124e112c17041b7806a024c4ed801d0bb2004c3a092bd0dda1a7c17586a313c22d9c4ef81b709ad133609b9331006a024c14480b311d2304c64f835d24b50e3e0098011006a024c28f8e0f0bb213641828169071e0d2c272438f8a4e004c2ec84d90a3e0c140b486b1099a09fc57b933b071d13360518035012627544ec80130bb213644ed85d307f216fc1f189d10aaa059c2eb899304da133428286508a4f028c009851f0bb2136418281690642004401a80931c1e2a2417e839b09c9147e0e88035012614a44ed80a3061230344f189d50bb2174c0ad815907f2276436589bb0b7e1a9c293851f18be47d2293cfa108ce42f228fca3d0ae64742184c5d9002607440ad84d8814700d404985d70ba6028c18485230a4e195c28f89d51326292c29489db1b5e133601a809304d61332293c0130bae174c13f80fb0ed5147e18485230146175c2e9851f0cae13da291c035002630340b1861502c1147e00e803506720cec85f90951f4609b4235899889ef007401a83390676435a1a5c5d70ba609fc5ba933106961932272c035012627542eb85d31326195c52580bd099b3e747f08a3d1ff50c267188308892b28f47c24415802617642ad84d909ae151400e803506720cec85f8fa3212a0ba44e08943084602cc4df883911cd0fa600e8339003a00d419d901286c314f457b430981460744182c167006a161400e8093002600440d789db1c1e0b2c17985750ae6413424b8fdc85e70bcc2b88fef036a417a179cfe5036a4152165c035012616144ed8167003a0b2c86490131f4604541f442cb85963e6424b9008859715bc5c4900707d23e5a0d7c167003a00d42e983390676292426290bf20263e8c08a82e904d631bc00c8eaf060a13c42808c1c82cf00d42c2801d01262d9c4ed8339163d028e01a80110bae110c051858081fb2c14174818715a902c62ef8ee68147175c0088443087e028c0ce813b096a015412e81eb04b2174c1fa801319c613342758a530596058c07e8dc9076e0f0c1e08b7505f608b40588b0505a239fa07ec4b500aa07ac2e984b319ca0d8466340a38bae004421f8013151e2b040b384e519c604c42a481af0136028a073ca931381007601a80110bae174c00e82f301ce0984184841501fa125421f8651096604ec5608580892b039c20a80fd06120bcc00e8035002236ac2c08ac109ed) (ReplayFast.packedGroup 6 0xa040b385bf020609b427f8e03218615d48e6408193c61d5c4ec85a703b600d42ec81eb0ba61a7c57592bd0c4627742f9821312c60b6c396828b1352112c6b5407f806a024c02389d9007200742ec8013002207ac2e9813700fe0ba44dd83010a7a0204051813f011a0c8422e85291b262bac17d89db0aae0cbc1db83971b860a044c980cf0b7e09b4077850104aa06c47b591cd12f6249c043840081470c042ec85d319b20e64360803705f5023600880a301ad020601a80110bae0204046819e81470e5c132408d826e00d4049801d00fe0ba44dd8301008e00e42ec85d309f62bac01b855705f60e6409f4081826e00d4049801d00fe0ba44dd8301008e00e42ec80130ba6135404084fb0a9e2baa040c0390022175c051407f826e011c01c80110bae020403f808d014710fc1568a4c811b011c00985d9026e020403f84d5006a024c4ec80390022174c27d8e470a9e38745758141060226ea03fc039008e00d404989d90026175c5a085d903d6174c12f807f02762bac01b83a2810300d402385d90026364c0b34047806a024c02389930072174c05d813b010212ec25c80f701e617f2040c035012602344ea8047132620344f180390156004c0088a4d01a223a40e6808102b601444b18e1d0137277402186210f31023605d813b092600d40498047132620344f18757007202ac009801109f6066c25784ad09520d5c2c189d111d227744e98e0f13b6078414d8589071a16b4046890b01064bcc61a87951936072453589270a72028a041c9d303d6020c12b897a811b07842a080450b821fcc35f4047807202ac01a80930026004413080470c2a16c44f18e0f01f214bc2a585491c3a277c18d808d060204dc14487cb0f5605ba046c0470072098400885b101ae03e404d83b7006a004c2a58545019e06a4046409b8a92066c04d812705f5026e2a4819b0ba6146c5cc85fe811b175c28980f50b02110404d812e808f098401c803501260234485854b008e03e420e813b074204c207cc1a90275011e01a8093011a242c4dd82610072007400882e90416011c4b1815b06560d74067408d806a024c4dd838304c200e400e85d9002607ac2e9816b03be0c340468161039a1d444f18757017604ec07c81310b060bac10589db12c6167c08185210d86370c1368263257a235c649834f04860a944bd4103806a040c13691fd0aea4352081c26d23b9023601a8093137600740098011011a04f41748e0f19b2040c098c0350126278c130803901f2160c4ed8daf1496188c4ea84ad13b903e600885d709be11e425a80d2811b0e0c27a801d006a07ac0239003206e4054818811104ce023415c88050bc2487c81983d3010a40b2046c1eb202a0c340ef816b003a004c00885d7057a0b14160903305ea0234098869f02ce1d8c1a4408d80260af46f2404789ea09b402340858bb2004c2274047803a00d42ec81eb20d2407c6c8900d1bbe487c1e986b920b100e601a809300260044042808d03a2061c70e8e0f034e26ec09e803904fe264c148827104d6368201cc0f9008e00e423b81ab833606e20d3c085006a024c0088013030e387402380f9033627442a0808d03a2383c01c861506c20c0435989e313261a7c4ef838b0b5a0c6c0d3861f08ee4af409d88d10a8a4c344eb86d30cfe19dc3f28e2d1351069e0468301008e03e40cd82a907b5061e07c84f5011a00e4023845d003a00d400883e90672061c05e82e9108e13c4128847503d209fc63840f98072011c01a85d9002603e40f384d51b5637120c3c01d006a0ce40d340b3803a00d4059413f8026004409f8e1c81f30234023808501f200e403f813b030e06ac24785d90ba606bc36086390e960bec18f81c4838f128c30c41af802607ac01b854f0db628ca0d5c5d90ba61b743634187806a160407c8013010a294c046801d01260c0407d83e913b626ec4ec821904be0ad4175857320dd03ee5828187122503e601c80470ba6295c23a82831ba204ea046c0850026145c023808d0336174c5ca808d008e021400980fb02c207541dd83b9033604ec16b854901f102360238085002603ec0b081d507760ee40cd81eb045a023402a40fb808e066c01c808501f612bc256807f00aa14843d9831f26360eec5cc40fb808e066c09d85150a36152407d8127863e0d4207dc0390bae004402380350b02110409d85490336004c17e83b707760f3c07cc08503d6174c02a8e6a807302140238013024e00e49df80f901f6058a07cc0470a52021401c84ab095e015409381eb19ee0b440d793bf003a0d840d580f909ea03f20d7c03501263b4c7528a3d1d8d03ee998801301f6058417e86b319dd03e6023812704fe00e423d84ab095e0984294808508ba007401a809306c206ac17489bb108e13c201cc12704fe011c31e85d30072066c07c4039838e059c01a8047024e2c2c042801d0026174c245803914a60fdc5448301104203f40ee8a78824f02140238013024e071c0b381af0a2e132c24541c7808e00d42ec80131b2634e424541af838e049c023801d006a024c11f82e904a609ec245813b0a2206ba13dc0350126011c09381c7047e007417482530bb2004c6c981ae84a726ec01c8300827f276409f8e0e807317642e9848b03d2377401c423f8a5200d404983e91326276c1358f851ef615d47c641c7824e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec1c4899301d7192c31d89d513ba126430c40bb8b4e072c3e587ab10e5026e025869f008e187c01c80ab003a00d404985d9002600442e987330eae02144c982790132277c36085b11c1e076c2d6838d257a234446a88cb261a1f3c144813705f60c1c190831d103a38744d482c30c6d026602586b30e66011c01c80350bb2004c00885d70ba6026426c84d50b06153c27d843f027612cc32640998072011c64380350126276439980110bae174c2c089db012e16fc04c813b08fe092410689d5096e0f8c4e84099806e012c00981eb07450216399804b0d3e011c30f8039006a024c2eb85d304c20e2c0a18657090a14a409d89db0b3e4af4468930d0dba00d4049813b00961a7c2ec80130022174c4ef86c10a96088470e404b808e00e400e80350126176400985d703d6174c025856d13c602144c981430cae0e2c09d8485018a14bc29488e913b607841468099137616c465689d91b260c1c01b831d1b86277c0df80f71351026601a8093009615b44f180470ba6175c04286570072121429489db0b3e264c0a1813b0a5e0e2c327861f003a026417582df04164af44b188d10be64c3436a89de813300d4049804b0ada278c02385d30bae021432b8039090a14a44ed859f13260314474828d0286187c055801306ee059c35184d313bd0216025839d010a04dc0e94085806a024c0258039019a275406188e9093602ac0098011010a0be465680e91c3a00dc4b189df052e0552042c0350126012c01c80cd13aa030c2b689e3008e187c0558013002226ec5268085027617344e880bb13b21d0c9e783a8810b00d4049804b0ada278c1c38039019a275406188e9093607842d480470bae174c32687570c3e02ac00884b70966274421f89d30a52276c2c4817f081215044ec815b1215012e01a80930096278c66780350126012c4f180130022383c0238039003a264c06b80cf0352121431c81570a522fc43a789dd0a5e276c4dd83b907760a3c2d08081064e04f43dc854b1215020601a80931376264c1c480470c3e00e4055801d002600440f581cb0f961f343d587fb04ea0b7c105896306ba08b43b68e1c8097004c0088035012600e4399804b010226ec180808501ae06a409d81ab13b2058c2ab81be810b004c00880350126383c01c80ab009602044dd8301026e0a243e587ab0f9e0e343ab81db008e07ac1cb8a8904ee0bf45cc815d078200dc18e89631c3a277c4d4854302e20c44904804312f6249c474809904a90206008803501261ccc02380390bae174c35386a313b2277c2a4807f849204ea025c013002200d40498e0f071a16b4023861f007202ac00e81eb257a23543e78289039204dc0868301137604f417481490f72242c876854b00da03e40f28261009610d44b181f103ea1aa2023c039006a024c00980110ba6011c4ec807f010227541fc809b0e9a278c042808d01ae26ec0b486a720ce412c31083e313ba274425b93c0810b00d4049809b0e9a278c02389d9010a06fc3538037195a26ea042c1b3013600d43a680810126275401c801d03d603ac0e680f521aa47f4897811100da377c2f087b723f602140d0857323dd03d64f18a4b0c4201444ee40eb813600d43a680930102275403f906703a60e74525409b8d3e00d4049808113aa011c01c80ab0bb2004c00885d30106278c36586c1011a0e6405181591c3a03ac63f8d9b00a223a404d896281d700d404980390102020c4f1804713b227542d180ab0022264c0698a4b07164af4469884d0752274425c85530275020e01a80110ea2203459b4081808e00e401a85d90ba6020404186cb16161d441d081a9043d020e01a8093008e276404089bb0e9a278c35385a50eae03d40758039015620844e88533024e13ec09d85290206124c25784ad0952276c4c988e913ba274c04181e1053616249794127806a024c4dd807f008e00742ec80130aae153c0b284d5043241bc82e8581058d03d601a8379070e1d444f140eb806a024c04089df01d6242c02389d913761a9401c801301ea05a40668993020605e427d4103808e00d404985d9002614a46c981670206276a07bc75b058a0b045b140f5806a024c02389d9010226ec352830f08ba01fc00e81eb0432408c81a906720de04443f0826d0fd21fb44c988852496177c14a862b057223a4160816c81d700d4049804713b226ec352853500fe004c0f5816b02ca408c2f08472810301fc01a8093008e276401c801d002600440f58081019a03141cc80a3132623a43a88159051a278c70e8757071603ac17e8b99006e0c744b1805313be06fc4d4804303760b0475f40eb806a024c02389d90022004c04080a302b2387429b8039019a264c1cc875113c60e2c2d280c511d20a3403f80ab0bb2174c34f8aeb10422744252804501d61e541b588cb10c21cfc28684bf0abe16044ed408185ba117403f80350126011c4ec8039015600742ec80130022174c70785a701021d444f1838d05121f2c3e7886511aa021c34f8aeb257a00dc17d81630aae13ec14085291b26059c4ed85bf04da2ffc01892550a66045428640878026495c1804081806a024c02389d90026004470785a700fe00e405585d90ba60de41db83b907360e5c0e589e3132606a40678c9b0f9e2354040830102c606dc1ae84d913b6021c2aa85570bfd021e01c803509f6) (q (ReplayFast.packedGroup 6 0xd64140409b806a011c22e84f7003a0ce419d90bf0b6a21c2040c053003a011c04280b3022a026401c803503d6050c2438485027613c42c0899d1b860ce419d8baf0da233ac20c8eae80a7011c04280b3007200d4040848700a613c2040c04701020262042c0350bb2004c0428035007213ec0f38a8f024902162948d9319fe135a040c26d09ed014e04c8031003a04540258047007200d42eb85d306720cec524826d046213dc0a186510c9e11740ab8ceb07f610649de80191d5d012e0238039006a176400885d70ba60204025813b01360fa402980d7039a021405186571766070c05d834d0ab102ee01c80811509028e02380530ba60214008803901a6035c04d83e9010204ec02585d90026020c36080a30bfe17342a681771959028e00980e902ca05f41ae4085802200e402980d3055e011c04d83e901ae0734040813b0096007401a85d70ba6152c2a385450a3616c42b6865709ee10c42ff82b1010a0c9406e836f0749021617f89b880a70214023809b07d200e4040813b009600d40e68a470146121424380ff008e00d42788039018a11742ec80130ba61b046c980b301be004c0b28cad01d2014c05e80bb05a102f6023801d006a0ce47548eaf000e3ab2051c039008e026c1f480810096028c2e9813b01be00d42ec85d315d604ec0098165195a03a42ff80bb8a9a05da051c039010204ec02585d30a8e2f0a04dc039010204ec0258047006a174c09b81910146117404d84f1081e498c2ff854b049a031404240a3813200741748137008e00e400880d7045233640e984f7073210c204dc099003a0ba409b8039010204ec02380350bb2004c008809b09ea140405984d91c8e2a3c2c180bb01ae028c21b40bb807204dc0c8804b006a17642e9848515d60c042ff80fb018a093204dc099003a0ba4086871d0366021204cc047003a0ce405e408580720204025801101ae033c0d580350bb2174c042863915d61d32042c13b008e176400985d30d820214723816307d2021e18080fa810b174c2ec86c10276011c01c803500262c9424384f1016a021c18083b902c615541ae85fe809700e40258081802212b427c407f808e00d42ec80130a9e15242ab86dd0e9a498c26a816309e20c0405a404b9b4e04ea023c039006a024c2ec80130022011c025809900fe1d2c0428143027602044ee863901ae336428d83eb1765020601a80930096174c2ec8099008e00e4042814302762f1c4eb852f1376264c1c1869f0156007400980110bae19641478651090a14a44ed84d702ce0ba41058963013623a406282ab1c1e16840e580810f9600dc192930d13be19fc4d4409b806a024c04c89bb003a011c01c85d3010a175c32c8651090a1764025807f028604ec5e380130a52135c0b382e913b61d744eb874b0d3e004406c81e1094e35f41b4851b13b1021600e8035012602644dd8047007209dc025807f0e9617640428bb3006e03741a7863b13ba1d7404d80bb018623a40f080ab0c3e03ac4b181eb18a6226444d879d043a30d403d824506f503ae0a2931a813700d4049804700fe192c4ea808513b2168c02585d901321d2c5d989bb0c3e00e405580130022383c1c2814b03961f3442683a913a2154c37c4085806a024c023807f0c96275431d89dd09321d74025809913761a7c30f80390156004c00886af13be0c3c0428e0f01a2076c2d5838502be2744224853f114622b44258c9b10fa11c40e484210ac6160c4ed4085806a024c025807f0d5e277c023864b13aa18ec4ee84990e961a7c30f8013002202ec20e86191c3901fe01a8093013226ec025869f008e187c01c85d9002600442eb85d313c61b2c3618757010a0e1c01b899304ee09e406e834f00fe030c20e80cd11d238744ea864d257e17cc4b183ff061a235c14b8c9280ff02642ec804b0ba61b0c3658549008e00e400885d700fd0266025869f008e187c01c80ab006a024c009801101360e9c04c89df01d618542d889e31c1e02142d68993257a09e446888d50f9e0a2409b82fb06422acc70e4099809600d404986b10132278a075c09b0096011c01a80930bb2174c36686c101d62c2c31c8993051e2772075c04b008e174c2ec86cd0d821d2c04d8039006a024c00880eb01460bec06b831f0c76258c14c89dc81d700d404989d50096011c2e985d90d9a1b044ec853501361a7c30f80390156004c008813701ee274407580bb02c6357c39e40eb8bae174c4c98651051617d44b140bb808e00e401a80930c76030c4ee829b11d1026e025869f008e187c01a80930026004404d89e30c2a1ac44ec89df0176070c66c8e1d05ee03ac18d81df19b204dc3ad85350096011c3a5869f0c3e00e405580350126264c0a1813b01ea27541d985a301ba0d3c07b89d1151e15342c0848913ae276c0b384c10a1a09a4649886881ef168c1f183a910ce143a07ac1df19b204dc3ad804b0d3e011c30f8039006a024c2428639018a14a44ee88e913b6129c0e3836913a215344eb40bb806a024c025809b13c61ac44ef861513b214d401c80470e96004c00880bb05f6058c07a80d7019e18e41ae83d481eb012c34f80470c3e00e401a80930022192c31d89d501a227741ae849912c6172438140bb8026004401a80931c1e012c04d89e30d62277c30a89d90d3e011c30f803901560c1c1908e1d027e) (ReplayFast.packedGroup 6 0x13d46ec412f8dee2db2062d3e3114d012602480c48203483491287450c0600c4938860905ba098430e87bd0cad035e33580df26261bec1208694819309b436840bd9792141c40440498192035c02280bd019e012405cc4f301721cbc5dc40c981ae011405e8049097e370c06440dd81de4002064d073022a01248418e3301ba41fc28582b924ba200434080c881bb41cc3359309020101261e6812f019e0f3409781250bbe42ac84e90cb00e200c406e8048825f41f483d826d0b6a1174232812e8263119406e883b16d904be387907481af02f406b84c3018d049e20d925a824b34042038098820748340f98de2820304547199237107e48649bd871481ff37b455540498fd2045493781fd0ed10046008804881cb004407240fd80224bda07dc011177d03e6008928081ef004499f40f580223002065c011019503ce0088b3481e300443b040ef802249b2076c011265503ae0088b4c81d300445c240e7802248b200ac0110029037e00885da81bb09b423280d1910a2e4205ec0bd018b02ec83840bd817a034484040bd818a02f406e80cf008a4c4406f800b8ade2d3c27983fb07be11142ef90ab09fe002c9c840dfa166037c5ec8eae81bf429410d93a10fb9037605e80cf008e031a06cc2451b1502f606280d721060114839856f1c6602f41429074800f119400340d7a0f6035c2ee907e81af011c83c40d388363512066c5dd20f5031606280cd01a3177c86740cd818a011406680cf0022034497b8bd90bbe3aac86590ab0436119413684ff05c503462038b4f019f178465c40cd9aa2031e2ef90c0818b42040518044818707dc6e640bda0e60bac08a80711c66311c0c48c9109ea3e3c1368c8720f9029e018826d08ca029c10a40bb8bbe423205ad0c10167177486240a7910e1f5a051c00920f5026e00490ca809b0b649538b4f0302026a025c117030101160258045009a028616c84f31665026600885e50cd61b645a68d670bfe0ee418f83250d8604e45dd80e50ea1011683b8045010b29fc5a7404b810a02640259089217a42645c480951a02429a04cc09920ed02460488d84813302145e484f30089021685e8099010902565f38094813301348448ea90046026484c409b89e60e441ef4099a112012c04c82171b0e1f6c41880950b3a429a04cd0890096081c15e93ab0ffe489404a90a7080e04742f38ca2812b0404046d2512721021e314925117a1021675490772112086c011804b217a42646c387d924964eac16290bb169e0fec3ee8407214d020e040817518cd020601884ff098e308c42883fb241a496c10b8d8680ff004442e405385da04341b340518ba21ae2025c04b009b42ec2ee90b6809742d4023c66f0d7101162f090ba80731d1c06e403780224e0a01ac44507f6080a019c67508b6139c2718607068e375a00ec0950361004e0188063048a006c08a84ce802300d400e8039008e0264025826100661174063801107d20ba4026801309ea211c278828108fa07a42a5830100aa239c4de8909008a00da009c04d01320074023801107d20ba401c804b0066117413080350bb2004c2e983f709e2211c28080b308c6364a026c099003a011c00883e905d2012c01c8033019a117413080350bb20fec0cd8bff09e20a0424388210aaa2dcc0434011809600e401980cd08ba098404c8047006a004c00883fb033605a40b182dd0aaa2ffc14084f0802300e40258033018e117402682610132011c01a8ab109e2004427a82e3042e086c02b8036802300e40258033018e033401a8b0b0bb2004c00885d302d2058c54486c10aae04ec0f28d9b014101362b08046806f011c00e8035067231ea019c04b007200cc13c827704c2026402380350026014410b80530276223c2de874f09e218243ed8831009a00dc35886af01da4c6c11481751c55013633280350bb2174c02685f9063e0fec5d984f52565014e028804b007200cc13c8099008e007401a80130ba6014c1fa84f100fe18ec2f980811732029c07382e907d205e40b240818bb2174c36086c30a36220203fc0350bae174c32685f90dba1d3a029c0350bb2175c0f585d30aa617d420f85470c9a0a7c5d940518ba6014401b8147150a17fa028c0330ba601441148053027619946e34053809600e413c80130ba6014c2ff85490dba155c17e8e2a80a7176400985d30aa617342a383d5195a18ec3604051809600e40198279002600442e980d100a604ec02882fd05f6146c36e81630aaa17fa029c4b90dbd01460258099008e007402885490dba155c54480fd07d101460258047006a174c1ea85ff0c760202019c04b008e00e401a80110ba6020c02982a300a203c41db83b9072e034425d813b00fe00cc2ff8081881e057c54780b509e100ce0258099008e00e400e801301e60d74019816101de0fa40d882e901f6249448489cb128615141aa81850d6e270a029c035008e2924025805304ca0ee4008803901a2023427b8099003a004c04080f306ba058420880ef07d213c442082e9048a0cb2040c0390022174c2fd85fd00fe1be2029c0390106011c27b804b003a00d41ce889506260ce419d881a8097011c01c85d70ba6012c029865109ee020c38d4053808e020400e80351492026402980850166045400885d70b02028c278803101360dd422084571081028e01c80130022))) (q (ReplayFast.packedGroup 6 0x2be0c18c288107045408790168017020c0058f1d015e005c0b28ea2815f002c04180cd00ee037478e8063015e00c43038ded0f8613fc0ad40dd821e0372066c08300163c74041800b02d6041400b8ea3019a2f6483f416b8016020c9a741058016020c7c7826b0209056e07a9080820b017c05785eb0fde2f2c83d40af8106002c08280af20e90416041800b1f1e41d478e9073022a0414240907d06c60bac0bb9080820b005c6808ea28107020c03b800b020a03bc65784a102b505965e4880909de35a20adc60701ea00c403b801b00c637b42ef87c309fe433a082c083015e002c6644083810604540d08083022a042400584a11f2606447538011883605d440484530021020e082808300163c0c034826b0da239cc5e484f3019d041604180310016006c122806302b61ddc3f78cf31f3a03c4076c5e11f3d020e0058083022a1674791816b1f29020e005859d212d0076034802904d61e4a005c4bf003a05fc25f800b003a01dc08981550c0e020c01880ed0672059404081051e2a0ba42808a3f0575041619c800302aa181c07a902322520ba432140ed810600c425f800b003a01dc089815500da0ce41b28df10eee1fbc4028af905760b740db82390496061479f4083897e00740aa80af220a03dc30385dd22120b34076408180ee03ba00ec15f003901fe99a8fae803b05e403f800b0222055430380811e0a005c7408083067200747be82e9013e4f5200ec0f5003a3ed2041c0310222055430380ef1efa0ba428084250f8502060bc807f07c2002c08881550672117c1f882dd05d2020400781af1e7e408c00b8ebf189e05d40828ce28103002c088833907e20ba422f8155035e06e200ec2eb09fe003c0ba8081010610b426d836f003a0f7a0dcc0ef204505e6303815302f106de30383d122521e2c8924185879a3cea0bcc00b02aa01fc19c8031030a37cc3f79295013e29b203fc00b02aa01fc0aa86070d9e16740bc407f836e04440aa845f00fd06de7d484811f6101fe03f8671036e120489741b7a2160f34883418580c2019c782407f8c0e01fc0bc400b8016055487b8155030a19b42ee90fa830b055430381848363005c79f4185836e03da0bcc0f52215002e303815302aa43d403681b107c2055430381131f4e3cc407a90fd09fe061400592831bda405c73392db002e085c16e8a7102f23aca0dbc2cd26f906c60aa859d21e106a688481938bba44120bfc17f09de31aa0bfc0750c0e13ec12e843e82e7181c0a94165806205fc403938482ab05540afc60702c90556303817302aa03d46a88f6f1ea6057c7b441818bc23db20aac155030205cc03b860701ea03bc0c98f591eea0efc5ab4193806205fc4039385034105ce0aa81810326018400d80770062181c07a817300ee03bc0d48111021640f20d4c06100361ddc3f7809b06ca2bb48f4417384de06a40848172832706040aa8031003601843038077022637b40bf80f5003601840188df30fde01dc0778ac703262bb483141af8c0e03d20d5c831243e0232051d19101e2028a0d4c57d0cea18b40198dc0834f177c8fb419f8afa19d495a418b84d6062a0c2c8591066044c046c08d098d0606303819f01ea06047848f1305d62d5c78641818c0e0554018819f01ea006c0c08d510309060630381550062067c00d80f500da060407881a706ca1e047fe41a78bbe3f2a0cfc06d02aa067c0d381a9022235447a941a98c0e03d413586d1035606a44048033179106ae7b7845f1ea5069e00d860701ea177c6a8849c833f181c07a819f034d06a673b845f1cf9069e08981a108be177c7ba41a18bbe3d520cfc15504d6044c0c5c03106e900ce229857d0316003c0194191843609f20c5c3031671061e0fc81fd1b3906167e483651fd905e662781790a4906066f987ef03020d940ab8fcc83033f4457c8ff882ff13fc1e8417d89fe29520bcc41f0b86004402b85571c0905de2f680f282e301b46f987db1bc505be011816d80da055a0aac59d02a902be24180af03c60fca0b5c01b02b5059e1358b0282cb115c6ea93fe82c7115c26f83c482c3008c743415da2f2091c0ae415f85d62d5a0aeca831f8905560aa860701da05662f085df237905560ac85e302a9056e1228a828117062c04541598bca177c8bc86cf237d055e6f987db0fde378c0f9926e82a730a422b93ff0306054a0aac5df2375052e2ef8fd48293177c7f341038bbe46c2053c1191ac9028e2f091928137177c8c74051900646c2005c10b08dd001e02485e70bc617940228051013605240059093211e421c84580072129002e2f185e70bca002c86e90d52162431c038856f08ca09b401884290652040c41d400b8bc6179c05180a721ae430c005814a814f051c27f90c9014e0bac84d40a38bc6179c85985b7215a01c439a85e72166178c856826d09e210ba04dc0450092179404d90930012423204dc045009217942f185e70146026c86a90b108ca00c402280710bc24e8c86c409b808a01242f285e300a2028c0aa809b008a177c0a384ff2181051e136846500e200c40a34155808a01242f380092155028e051908080a30144024414b8bc2434a06cc21b01b10526841908120f241d4003907c828f482c171882d03e62d820a2c115021a40220a1c55b256905062328a7309b636da09fccb3063104f62818be08273) (q (ReplayFast.packedGroup 6 0x35c06c80a910a20234263883309b64a0c1ee823b07f607e4038832281b3035c2ce80f101160bc4016909722f601bc136819b02ad035e045800d01ae13fc97c8aca81af003404cc59d1881022e045800d001605e404c80d701b2001c0bb8b0f0bc22ae206cc405079a474206bc1790116002c003859d06da00c49c283650ffe48340fc8d86813305e4045800b0132001c2ce80d7006203640bb83cd07f90366036818b02ad035e8d68803235502660bc808b001a002c003859d06da00c433c93848117022c06c800d01e2002c06b88570236001c261809881af0364045800d01e2002c00381190d9e473204cd1dd161e414a045c00b01b2022c01880f10cda2f6407f81010bca03ac36c809907f6104c06b84f51ba60fb41eb882f0d322ee492582bd01ca503c15041018062002c77891dd043600640b8800681ff002c00680d9011600c433c9385000d022e2ce808a81b3002c0068adb00162f6407f80d9000d03fe00c8ed681b3036401880f10016177c036815723a50366005859d22e9023e00c821b022a023a066c115010d02c62ce80b0811f1b443bb87d30fb61fbc4029271011e07ec15882388147043c2808086811f0804117887a801b0034066801d1aa2006400d808f01ce39e2047cbc901ce13cc0c0400d9aa20032045c5df23550036066800b000e0074047800d0222042c81e80e71ea6022c76c821b0702028a045c809020e116a006c08f006203340058007003a0034045806f0eee1f6c3f780d901460326018816a811700c48c1808b0f0203c48e7408b9dd6473403680c8801b00c4404801501ce111402e8ded0eee003442187ef0f1a040407f923701163dac2f0815482033d8c8c1824514d9022e122808b0471023e066800b000e023c088859d22ed023e0058007003a03340478185024a04040118ee510263bd2080c1ad00de1ddc3f78aed2362204c08041ada2ee204c8c8412580de06b40118ee517063b6409286cf1df106b63bb87db0fde03666f18af904363b62047d1a91a02204c073808f1dd6473406c8f62834340fc0b78f5482fb00c46ae820326e220ec1fd84f5241a06820b7c07301dd05ae3bb8dde8203464457691e4811f008c016808f1dd50336066816b001603f60c58006819b002c00380fd00de05ac2ef855100ce040401180cd1dcd0406089835a81fb05ac00580070aa2007400581010bc603f4409836c8203002c0be85df235634048e9816f020105f600585df235604948e986cf23ad05ae0058007003a05ac00d81bb00ce039c1ca416b8016001c0368113035a00c46f6884302d615c40ca817d02da0f34563416d8bbe46620b5c11300da37b442c8833006205b48c383cd02d506b6005801d000e06b40e185e301fa033461c41c38ae201b408981c3038a008c0b78bfb0f1e45ea0e2c59d1da9070e680880901ce45ec2228f4f0ff209140e141ada2ea34042038ed7035a05bc8c341c3a45e33ca0dfc50125f106ee0738f50807f106c01f41b99aa23b920dbcfeb0bba3f9a0d0d25b17b6313a00ec00b003a001a0cdc1fd15e9065e2ef85e1233505e60058178830717940c141318bca04c20cac465175106465a483cd1695063e3bc88431751063676a806722ed061e235936482933f8c2ee8fde811f3b8c0478e9a81871da490682eb0186361a082c111030d031e1e18ce51b9100766a8810502920074063818b83fa07fc35440c7820a007400c8e85020a002c4048bc9088a136c5c0841b169e031a0c3c1b5153506162f0817e83071b641098a8b0d8505fe680841b169e46d208ec5dd20c504160c3801c8203178477740919012106c04840b784d634d2053c0b100cf202467e8bc8803b04740a4801d023a029c0058b8700ce00c4233826b016e1e44060818d031e4a6205bc7e91076041494a401d814e002c08e80670062119c13580b7003a06541f7407d8c0603e2033cb870062460c088876906ca474433885e50bc2473c03391cd00fa2eac08041658bca321208ec0a702ca002c089811d00de37b4421885902fe2ea423285e10bbe2a1c7f98ff109ea312a0bfc11d00de00c42b8817d0bbe3fd20b2c00b014e056c0b2407d87f601f45e8845d09ea19042f8860a82f3177c8c241778bc2476a033c5e51502222c01880670ed211b41398b8f10562e6c16e84f50cb218bc365416b811a462a0b3c2dd1a1905960898a81100a1fbc018816707924614536833903de0ae20adc1130ae22b32068c46d04e60342053c15b014e05220adc00b014e2e1c0ad414b8bbe052a0adc02904d604b404d414b8bc2479a082c19716d9029e0ad800b023a052c08280a682b716740ad415d8616136c1ef84450629056e08980670052057419c8b0682ab03c47b6411d8bbe3f7a082cd0100460e4c7458e89046e083c74740cd8bce101c6ac40c78bc23f8a053c30b09b60472005c19f001500ce33a857d0c0e003c3168443006613440cd83dc8017002c0bf81730017002c0539079014e002c3038f3702ca3adc00b8023019a0d9406340ed81e2037688f85dd22350336053800b21e9031e07a9120814f033405381550016031a066c173033e002c0aa80cd0c0e3c947cc824501ea431c17581d8819b426c2be80cd191203b2066cf210cea15f4066818b0212136426b8545006610f2066c6750afa33241ec840300661342005c15f0015) (ReplayFast.packedGroup 6 0x8de3bb84cf100a376a118c4e724e908be2ce81a8815f003c9ff8457015e1102105ceb9002e3ce200dc01b041508b603687768453044c08a9096834f17840d34221a21e448465d911a843f3d946ca8eec843b13fc45f4219916a229a0f5c01903d5028e03180a2842b01c4056420f9876480c3c241ff867607fa106c5e10bbe47e2051c02f0145082e031928f03fd080e01a910284030cec0ec40b788ca02da0ffc06317a907f619f81d883f317842ef906083e33ed40048fae83df15cc19f834483d700840ae41b5804600b4749419588b2171a0b3c11502cd034e03780d282fb17942fe405f80be36520b3c573067a2ef20adcbe90287136c1e540cd89fe0332097cfa500be3cba082c2ed0a1226ac63486271921034e2b8923e81a32eb400340b78e6a15d409740b180d2018c782409b810643d4086901a806b026c08c809b01a600d475d809b01a243e4058901f000e0ce488980b7002e3cec0738fb108ce04140da912f0ee619cc0a140b7800e0ce4012810d2226056c05b8fb082b7039c79d81d9224902de23381ee816300d487c8ebb01360344889800721d2056c7d884670c9202dc897855b0161056e01280e71e76005c1b284c3225d026e01a911d01a2444c04d816702b63aea0b3ca5d00762b0c83e413f8ae212f2046c5710226009403880170ee2365418a87b50fde0232056c501021e15bc09f80ac813700d488e90f901a2444c04d815b80ce41f204dc035223a03448898ebb004a41f40208f3b0136407c2808d4f08ce039c7d8409b8ae20ce403880e71f62119c0ad8ae30992059c3b94041802e057201ac0d1031e026c02090f321be00c401a40b18a42376204dc04101a202c404d800721ea11940ca883b244a2944538409b8162010404d817d21e9072641988430e7505f603890df00620724038817c8137026c0588eb7004a01c423293a301b904be19f812e836306c475f409b8162010404d41db89fe05020e4d017010607da04dceb3004a119404d8fa71a5e43da04dc0e71e6241cc00b809a816303448798041808202c403881c903b600d20e4c0b100e2010408d81c903e2039c0f541f1823613a40ba8ce283d700d40f1c02b00623e920e4c071076200d20d9d127001244c201ac4e907be00d41ee40b181a2010405890e282d344640c491168163011426181c8808303440b4910f21ca1194136804120360ba40f18bff0fb60fec71f8cb127ad01060b480d1221e01c4872817d026e05a487280d1221e3adc0588fad03d609b4018807108ca345c0f787db0fde222c7338b8b0dca18c40208ae9153902c6136803103e202c4003417d901211140be416982d206cc06881f580ce001a0d9c16901a2438c88880450392177401f911482d304540fa8071076207dc0d983b103ea03440b441f78a0205020d9d015276240720b4c13700e2119408a814109ea07bc00383390ae22b8c3b98b1505ba06cc5a8816883eb034488885dd010a445206dc27101b602fc0f9d2c90f2220b441d873a83e3005c0b78f3683df01c46538cb3277907ae088800683b3018c0ec8017251d07a619d81d980c62a92043c4ff010d074e26d927481a302140e981cd0016079406892dd03ca03440058031054e024c0ec833b04da002c08b801103ce037408a81eb03d201d422b8c2924ea05bc209827f078e1cac608812b0d062fe20f5c26d00c610d42ee80171d7107a62ee8f3883cf351431f8a7c81a309b4005803122660a9c8108a5900223af483f86cf15f202c489887e9002e17940688f3d02de3eca0f2d0fb0bba43da0f1c26d240107862ee90e683bf44a42ee913083bb30a493a83fb0e01076e0188a9883b3177480e41d5a52a483c73341d3a24a177489641d188ae4eb20e6d28d21cd030e011807102ae030a0e5c33b038906461748190800b00a462280050ee9072688b86cf2225071e2ef9150838b0ba4016816c830f061c0148e3f028d070e5ae82b5205906fe08884fc837715d419f87a88373437c0d6c5df2279066e08c8014832304340168a9f047a2bd20c7c07100da01120c6d0cb0bba434a0c2c5dd205d05de01481768303477c2ee91d682ff177486c401d9f7a00747d541798e621c320bbc26b046905b644e823d153d0016002800105d605b20b8ce95002e3c5a0b6cce9153d055e002800105d607e40ff8c551b0d05567a080171d81051e3ed87ef165505161038dfb041104c61358b2c824b20143f78124825b1774819412586763462083c5df2029040627184e081af1d1406b4095822a025207fc5ed075503ae22983de81cb04440a240d982261282006c1ed0019035e2f48d3a819304446ef40b180da04b2054c5df22d1029e2358b08813701bc089818e81330f3487e408d887608e2045c02302b9014609087f0801b023400580fd00a20234045800d0016001c084806f019101460058007001a0464045808d0132167404d8019037201440bf409b801a022c04680990b3a04242f091b501e246cc09286cf007e46da04cc0990032019c05840998b3a057401180a6811b003408c809b0116002c04c808d037e001a046c08d001a178452d4099811a167461c408d811600340468099015214040a380f102d902a65658b4b032215c40984099801a12fc04580990b3a02a400c818d212d02a6045800b000e00b49848314811b00340458109003a)))) (q (q (ReplayFast.packedGroup 6 0xcfc2ee9189038a41420b0c161015a17748078d1d2085058603885dd22fa412408a81ca82b7167407d85dd238e41b48f090db0332469a07dc0fb00b602740b785dd218a3db40dd91ce82ab00c40b040fb8b3a047c07d815501de05bc02e85dd16fa056c0229189235a3d9c7778d95164d056e2b7815b067634743d48f2882b7428476f8f5722fa0cfc04641558bba3f8c7e78d1d1f3d04f60c7823881f701ac2ee91e11a3a436a068c4ff25f102762ee8fea813717747ff408380221674041807701de027404d813d2246080c88180fb01a2448209ec01100ee03bc5a783fb09e649d405c8bc9036a04f401a80970c0a178c2ad8319200240941289022827b44348788f3304023ad204ec0830b3a0044969803501f21952041c59d013a0554279801101722f240419121220603440b780071b86161412c837f067e024c5ef40d1969e0fec80d90f506760342041cb4f07f6020c88b9101272213fc417921907a60112041caa9088a2d3c1fd80110ade04f40188319010605bc0038d3d062a13fc0d840839552111404190231ae634da09ec56f0022442c91b883f108648643bd813d203205bc0038bb50f090556891910d223202e489a84ff25f2420a04ec59d019608ac04e811702a902769c6801101ce001c03381130bba035c8848f3d004a02720aad38d0bba442410a9020825717748d640058156001400840ff8bba473a062c5dd23b5027600b817a80b717748f9402990120c5c04e805a800b03fc002826b0052054c2ce80c50256062419d82350bba04548f8415389e62d3c6b782d90bee0dc434e40ff81420014135802901fe1674095833b046a17740888115218904ae09581438bba464a095c26b015604bc07085dd23122df40958f5704962f2c6ce8a832446085c00b848d040a3b7c6319042825701d422b8c2924ea2f74209812b078d04be2ee917c81ff0284062c26b005201ac2ee91f3022a08d419c90da80d717748d34005827603fc034812f0b3a01ac8bb8005236d01ae09d80ff025e16740a1826b00d215bc0a98005067604947148e2500d638fc90f80c482a701a409d80ff025e16740a1856f04d600a45968152828701a48e48005230104be09d80a1025e028409d80ff04d601a40a1829d0ade054c19d812500d638fc90f8e211c3e03120a9d17d09e201aa0a1c59d23023474859413b84d6049e01481c925061dec1088c8b1c3103fe07f813b024e16748bb8189236d04ee0508127025f167469241278b3a08a208fc227024d03fe07f859d237103fe08a859d230103861048207047a085c6ce40d7847e34c2068c02f04a5032e10692de8163069c0ef40af81c203fa04fc22505c9023e0b180ae80ff045c685401d804a023a008c01100fe00740238fac803b00440688fa9006a3e9404f800b003a180c03f80cb03e1027e03f80111f6e03447d480351f4a2aa406b8fab01f6115c7da80b1013e3e9c17581152795035e03f8b4f07f62aa422280111f6e03447d481e30ade48dc41d922514be02e47da40d1a62201fe008807e818f044c8384011810a0042062c1150ade2dc491b935317c211a4230858f0a624c1a05ec56f017901ae0629294802316740d480d1006a031c00880f121ca43d4891802b00d6443c233824480d700d407d81892241004600890df0022031c03580d7022a00d430180cb027501ae00890ef21be035c233806b0ade10a441f8011088e031c33b8b3f022a2fa426d833b0e29035e00890df0022031c06b90ed21c600ac08a84ff006a18142e58f2f025e021c00b80df97b23ac206bc03501f6438a008c0c70022037406b80df01ae43fc03584670ade10a441d9225241a07041fd8165042e399a06bc467022a035c0a1826b023d050e035846702b644d206bc66b08ce00d40658d170fb609ac7338183042e18cc0d240118022002c87980110016031c33680350c06045406b911705d631141f887db0fb20cc490f88a10439035e00880c704d619b401a85e90e8a1b640c186c308ba035a06ec66d04c5004606380b9002243cc01a85e30056181487f90fd04a241ca008c0c7017205a408a803502a600440d587db1889004689a84970ede408c0d881170021031e06880dd018e073209dc14321d903ae1e68034818f079408a80c7001600d41e692d90286077a063c0d101ba0794063806925be045412692d8818f07340f28115049203ac8998f3d092e1dbc19d80172042075475e8a59042e05d40638aa081d7079407585dd25be125c80e8ab5002103ae08a85dd01d61dbc96f40eb82aa125c55a80ea81f3114c1a68c6b027503ae79c901d002e004475c40dfa1fe111c87e40d1808e08bc06880df001615f48738c892519037e01a80d10c0a03ac07c86730bd2037a075c66f09ce037c075813b09da154c94840f981f207340ef818925bd03e601a80d10c0a03e433781e481a30344261825704ba19d4131c07d00690976219816884af10cc87140d1806a101486f90f304d6119c06890fe827b043c09e425586720232129c5091986365a128d29d09fe117424f424d88ce056a0a1c4670056050a124c1530069050e27f814314e5091e28083d280df01bc71f921f1be60f945d4424390662164121424580d64e8a11fc5e1047d090e52f9251098d08fe2ef8efa82a718140a941fb8fde201415c81fb047108ee9a98c7d084d) (q (ReplayFast.packedGroup 6 0x2c200ec005001a03ac009c01d008601cc00280130c0e2c82009c043003a05bc002806b002602540e1818f011202d2009c005003a010c03583cd0026063c01c40139b7200141e6806b02de063c0098d1d01f20632009c11507c20114009833917d60312021c005001a010c03580dc807300e407c809c80870014021800b000e0194005800d00f2088402d806725ad016e2ee805a80f306cc88a4065800a00340754043803a010c032807701de025403c801d00ee03bc0e1806d0111025607280950136025419c806d0112071408e82c881130ce4088803102d901960218089013e019403cc0b300f101960888b2700b203042ee8f6d00ca3bda060cf6900ca3bca04fc0951a3a026a044c039012a0602021c005035e00141e6818f008603e4044809da3ca17748f640899a3a016408a818d0062051c13692d50139010e022811106722fac06291d28073473c2ee91ca803b00140068011005200e4002800d0022007401881730086027c03481310111027e7e48f931fa203447e34089800a00740b98039001a0044135812725c5010e002801d02e600e4006801100620f841e680a104fe124460380431f923e4c7e68fc71906063c0a34043806201a413580e125c60f2c0e4812903e64a0c3bd8ad1017e399c59580431db900e6002800d002200e4035c66d009713cc98b4039800a00740b9800d00220224025806b007234740db404b800a027c0258d1e813f0254025809b82fe01e2044c005001a00441e685e501e602240db80391a3a3e749d88f9a811300140068011003a022402580b481130f84002800d00220f342f280f3092209fc34f82250062045401c818f04d603840bb846703e6064416980c115d202243a38c2080f3433c04a90c080d73e8404a8f988097044419c81768073030c022401d800a00340088029003a00e4045841700f2067407483de8073104c112834d00950076002800d00220f7427783db169e022c014822508b615fc259809f003a1ba430085f90b9e17443888b9d0e61007604f8005001a00441ed808b08b612cc2bf8b4f044a05f4111801d05a600e40bc401d800a003400883cd01162d3c014818f00d6038404d8339003901ae1ed844507ba136c0c780e100d63f1c5c08f928137082411e803101c22f3c09e826d0fde3f8404d8c831f39027e002800d00220f740458079013e0d0c1dd825b01d2082204fc3b705a6027a025c145026a012c09940c382220ce40bb8148817b4eb410488b3249902e609591aa811b04bc8bc4083a15e1774855402d85de2a440df401d9f3e17747cd400583ce0012009d18523aa3bb48d5904f022a140407d4005802607b40028082802702f42ce802d01fe007420d8bdd169e08342f0814b032e056419d80131ee5007607f80bd0b3a00b406184f3169e02e493a83fb003a040c8c791eb1de647a47b480310436361c90781fe803b007476d8ee71dfa39ec018815700c6033200ec02304360064065808d003a1f740318f74811b467c215808d1b3a045c07b8fca819745e48e08f5d022a0cec03182368187167401680d70296065c0ac80190aa2033a05ec0c308362d3c01680ff0196065c2f0814b022a475403880bc81871674016810d169e02e41fd85df018647a48c78ef302ae008c1b290c08187030c08f8eed230a475c10d87dc823f00c4038811f1db63bf40ab80cc823f00c400c815d000d030e8bc8ee7235646fc08a80c2821b1674086802c81230244077410d8296177c0ac80d70bc200c400c91d502ba033a07fc5df005903ee174814d0ffe214415b86870fcd03e6018814708ca20c471f8d6d27ad03662b781251c7e487c11d409b9ed63bd48618017164e04443bb408d9db640fc246922301463d545d291990fc24272041c083011703e470d408381061674046808b239647ac8c7905700e2058a045c87116020364045809b01f60714092904f1906402a07dd185233e085481f408d826e047c077816f00ba21c404691cb231e46c477990c11ed22c9c0888064811b022c04d808d022a049404e8d1d043d02767558d951e4d02368c28edb0342023484e409ba3b2467c68e90d08107167404191cb1fce04ec8d8408ba35642ac68e9178810716744388083011646147ef8b8902ed022e09d8fcb1a3a3e6a041cfd5045205dc8bc406b9f9246440c3918280b74444105808b1d7100b600880050b3a00b403b912b223644140778035203a181424285e30a02127c83d402d800a00b4008859d22364414888803100e202b480e816f000e019c105815c805b44ac002c0050106054c07d809b005a016c03b80ef00b21674692803102860cec2ee905b1dee043415381d923da0eb47b6402d80ee03bc02c859d02a601ac2ee809d022a00b4018811506762fac07f814f1a6607142ad8063012e3dda0a7ce9f03b23c6207fcba508ae41942808dd2805b4124774833b005a0a9c0ec91c3075a3d8204ed17d20863b7c2469223013a3d5c051c017014502765d291a10fc24282035c15300d604542ee91c720da03fc780409b82a60274014815301f6026c2ce85dd02aa3f647468fcf022a0cec5f581d91fee2e947884059844e106c02c40ff8a020ba40a687ff10a2053c90a8d4280cb01946ca40fb81f6056c02d816101fe01c40a18163821a072a0b0c5dd20b5056e07d859d02b603640c78161008a) (ReplayFast.packedGroup 6 0x6e5e484ef1012106c090883900a90036033809a80171674002801b0016003487080591d8900360028073003e003402c809c801b002c0028073003e0034036800f00123a947658247067a15cc10c885280170014039801f001a003c004800b0076091c041400b80fe00240108109000a01cc00f800d0b3a01b40079087067a15cc8a388b70e2e002c3b88d9f0136074c7a24073801204dc049807300ff003400d859d000a003c00490e1007601fa049c01b000a037c004813700e500360048005003643bc09b8225001a00f203fc009001e140400281090fce2f8426d809b07be31ac6b4401b8b3a0014022807f001200bc084806d0676006c00280930136025c04cc5df1e8d025e00781dd0011024e007800900e202b403fc005015101ce167800c80db019400281b880cb001401c913c80a31774765404d8bba3d1a007c1190b3a003c0268005157e00240849145005e012e0c58050801f01340028abf0672002409b800f0126012c1808b5d0b3a14b412f8c3e80970014872804b005a007a025c0050cd6012a007c59d000a2afc02690e5164e20c419c806d001204dc084800f00ca2d748af825f192204143ea89ab04c2456c22e87330bc6180c32b4065800a19c4025d1590bba012c00f404d800a44ea007c005228900365f9804c8013045c004800f03350026002803303ae4054004902b205a347456240098012001481740098bba0034302808f09020024084807f000a409c032801f1e2e011c078902d04be40dc0318073024a198404b407f8bbe001480a400d801e066c0198009001a00148169031206e019481a8167158900ce0029026801b00140064009801e066c0d78033000a01fc80a859d205240b4813902f1e2e023c22b8db90baa00c46e984f50bba002400f4033800a01fc80a810900f6409c2ce8033205240dc8178e950062080203fc00503ad002604c800880171bac2ee914b0016451464187ef254e08f43cd4057804a01c423280da806300c40178dbc809f456401cc5dd0116007a016c5dd22b1007e848804f21d6007c8b5802d013612045d280a522963d2c059915d007245cc02180a68073044c03685730f0a083c1af87ef09b6068c90f8d95048e3b3c03f9032805b013c875802d22ba320c01c402d80ae00b48b94057803e10148b5402d814a026c02790eb275a02f4016914080873d2c00b8063004a007c8b58043080a4572021c01f22d60f348b88043010d007e0508057003e029e02c8ece803f007c053915d2122450403680431a3a2c9c04d8d9502be3d2a053cd51003f45cc00f915d014a026c2ce914b212202dc2619170803f007c04d917300f2450202bc59d229500e65939140803f007c02d807701de40cc01c9173015e45048b2914b005e14042468dd32446115c0f48f4a807345c400f805b00ee45cc077903303de424200fc01f00724574021c115228100e600f810922e6029404d80430b3a452c1de80a7089a156c09c9170803f45cc00f915d0072029404d40438676450201cc59d229611b41388bad2121007e055917300b23b3c00f80b10086015c11e8205007202ca058c0171e9645949dc809b24ea424426d8b7f172502860509164814b02940cf81d109d245cc8b28f4b212202c40fe8bc91d9d02ce7a5824b22c902c608590330162046c052819f03a213a4671917322ca3d2c0ba81fd1d9d02c60889140814b16748a5802b005e016c04090328143177c875409d8bc2078204dc09b013902568a8808b0129027e1168b26813b45542ee91508137022c0e390e281331b642f286c70736084a04ac5dd22a9023601a90e080b7016c06a8011011701ac0a9405b80b63efa044c025010d01d60128074810b178c02440838bba423203cc071022a036203ac01f1f75009e0138111022a422a013d085022644ea006c00d205d004e01380f71efd0036083902702be004c8168f1700c6181c0328115001a03d4039c3e11efe009c8169035010e00a40b8400d83ae40540069035030a0284819400d83ae4054817800d206e01d478b8073025901d619d806500c6092c09288191b2a0af46da400d80ee40bc30381bd001a04b2039c06508ae2f741188e95205a009409140658b3a40a201fc045007e177c7658019004a4234028c06d02d5010e0348afc807f024401f80d501ce2f2420d8050807f01142618043179200fc5ee84db03f2293c8ac8d2f229d009e01580272051016e2ee8fc280af45545b59172809f177c8b240458bbe451a021c5df22c500e603a84571852013c052400d88a60032004c2cf04660024104822305a900b615e8445005900c60188d608067089c18b841b17c632fc02b401d86760df468984ce802700cc08081ce801b35a41208c6a801713ac9538d6f001619bc71d83730e5d002e08c84eb1b6100261198204800b00146a8800b00120014006859d002602148844013800a00340c9400b8b3a002c002806b00120232005c59d0116001403580090172020c68e91b50bba46c2004c01d00260014006800b21e600d487b800901310076002806b002600748c985dd231d0076045801d000a01ac00992e300724674068909c807332ec2ee91a4803b00140d78005079a0014009806b25c601c407c91a10bba4662009c005001a004c01a80ed003a004c002800b001a00d400380f10016003496c8571186e))) (q (ReplayFast.packedGroup 5 0x400d90e521da007404d860500ee10e46f89070803b079c8728071019900560f380030002006c002804f000a0f8400a8005004a3b4400e8ba5013600ac849401d800a3d34031801d001603c402a8042804b0014043807100d2003c02d83ad007d006e0f383e1000a011c89d8ec322860094043824300e2018c00d8067001d0006000801780ca011a000c003005e00140f38011000243948768eb10486005c4038f2f02de41c480a82ed244d00be0028041000a005c0308031000a2e9404d80791a3a002c078801f000a020a001c1e7006a00140178065009e0014001804180723b2a001c0030002001400b804101160172020c0050486048c3bd880707ce423c0ed800f08ae00c601c8f46805f079c002802f22763b0c8a18053011100be00283e10116007c0188041002b1914012801500b63a9403b802e8083027c002808b003e00c475290930112048c01f8457031d00fe002808b003e021c031804c8063079c002802c805f347404d402b80de2c9a013c1e7000a009a011c025008100660028038800f16740034009875e32cc1594007835a001c011809b0012045402580ba80130114015802f00b602040044007804610840f68045003200c40008073000d00c60358099003207b421080fd00320114038806d0eee177c0fd85e10676007c005866d00fa033401f9166803301ac03680451e8642142b8803100b62b3409f8019204e0244761406d83ce009a035c04503da01ac2ef806c80e701bc064406d884207d4765406b835a10840f68255000d0116002806b008a438200dc05b00362ab2035c0050072451a033c3ad1e8500f603c803c80c300140f3804e80bb015400f405380ba0052028c03b0051011e00290de807b0f340054013804a00c473a40098012004a01bc009006d00ee00480f680630024073401580120052011c5e10bbe007c023915880430f84018401b804601d2007c0050129002e005808b0079002e8b485df21dd002600780090212001400580210bca0f34079809b00a200bc00d908f031e07da00dc009001e0144280802f000a002c01085e501e6026c1e6801b1586034c01d8ecc80a3001400580210bca03cc04d801b0b3a003c03680091d8a421c0f58d1d21c1008600d800b0b3a0014007806d097e002409b825f00a23b148a6908700420bb4029809b0c0e023c7a280610ee2005c28e87a324960542029c0050b3a01448a3914d001e12fc65d800a80a3002c2ce8005001e01b40048051003e03c40358b4f011a0fec52285df106203248464051801e0014004805100761f9c02980558bba459a029c4db07ba0fec03680090d0e014a028c00500a2) (q (ReplayFast.packedGroup 4 0x11400a8003001a003c00280191d96008c7a340198032001484240198006001400a8011001a003c68e908c802f016400140118032000a004c003000a00e40018005002a00340078001001200f489e40098006004400280291d96065403d800d001e1674022805b03e6119c322801500e209fc2489163001209c411e80bf040a0a4c0718bc11836198c44c889b10921fdc127835327ce0ef42ae84508023000c006800f0b3a0114002805b0052000400a8011003e177400b803d0006003400780051d963d1c02b9162802b0184001400d8b3a000c02880050022007c01b800d00b6011400a800b0bba079c0348003000a44f47658f4722b2045402f8124802b06bc00040118116000a006c045001a004400192751852136c1fd8aa300c100460f3800324ea136c002815f001602048168033165e400a006c081004200140068f171d2a0014040902f000200cc0138201035e002a006c0030116001400f85dd03ce00147658f4701464562001c0110076079c00080050022167404683cd21de011487285e5013607d410a8eb1202a01240b780231e5d0006000859d00890006001800d00b20002006c1e7000a022c00f802d022a0192001c1e70006001406390e48007000400281e7006a004401d8085001a4392000c00503ce00541d880110006) (ReplayFast.packedGroup 1 0x28007002a000c006800f00e20014000859d008a002400b8011003201ec0b78013205e14040878215001619c403e814122c5006600b80110b3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41731 : (runProg 6 (evenMask 217) (s41731,get4 s41731 0) p41731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h74 h77 h83 h85 h89 h98 h110 h111 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s41731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R Z7293 u77 77),(R u1 Z3 1)⟩,⟨(R Z904 u17 17),Z4626,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5528,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6518 u89 89),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z262,Z3764,(R Z7409 u77 77),Z262⟩,⟨(R Z1198 u85 85),Z4807,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2015,Z5748,Z2015,Z2015⟩,⟨(R u50 Z2963 50),Z6734,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z401,Z4058,Z7531,Z401⟩,⟨(R (R Z1410 u83 83) u89 89),Z5071,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2204,(R Z6050 u83 83),Z2204,Z2204⟩,⟨Z3139,Z6882,Z3139,Z3139⟩⟩,⟨⟨Z616,Z4338,(R Z7704 u89 89),Z616⟩,⟨(R u32 Z1576 32),Z5254,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),(R Z6294 u77 77),(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,⟨Z3334,(R Z7057 u89 89),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z7317,(R u1 Z90 1)⟩,⟨(R Z1015 u52 52),Z4698,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1871,Z5565,Z1871,Z1871⟩,⟨Z2795,Z6591,Z2795,Z2795⟩⟩,⟨⟨(R Z294 u66 66),Z3855,(R (R Z7441 u77 77) u89 89),(R Z294 u66 66)⟩,⟨(R u96 Z1235 96),Z4858,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z5827,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,Z6778,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z489 74),Z4134,Z7550,(R u74 Z489 74)⟩,⟨(R u96 Z1445 96),Z5132,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2231,(R Z6111 u77 77),Z2231,Z2231⟩,⟨Z3180,(R (R Z6935 u77 77) u89 89),Z3180,Z3180⟩⟩,⟨⟨Z644,Z4410,(R Z7727 u89 89),Z644⟩,⟨(R u96 Z1608 96),Z5284,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),(R Z6338 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,(R Z7080 u77 77),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z157,Z3668,(R Z7349 u89 89),Z157⟩,⟨(R u21 Z1099 21),Z4743,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1922 u97 97),Z5658,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2828,Z6622,Z2828,Z2828⟩⟩,⟨⟨Z326,Z3875,(R (R Z7469 u77 77) u118 118),Z326⟩,⟨Z1312,Z4923,Z1312,Z1312⟩,⟨Z2084,Z5871,Z2084,Z2084⟩,⟨Z3046,Z6805,Z3046,Z3046⟩⟩,⟨⟨Z522,Z4202,(R (R Z7585 u83 83) u89 89),Z522⟩,⟨Z1489,Z5168,Z1489,Z1489⟩,⟨(R u48 Z2260 48),Z6154,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3235,Z6958,Z3235,Z3235⟩⟩,⟨⟨Z741,Z4482,(R Z7790 u118 118),Z741⟩,⟨(R u96 Z1648 96),Z5310,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),Z6373,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3455,(R Z7103 u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3716,(R Z7389 u118 118),(R u1 Z199 1)⟩,⟨Z1148,Z4769,Z1148,Z1148⟩,⟨Z1981,Z5720,Z1981,Z1981⟩,⟨(R Z2865 u52 52),(R Z6686 u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z359,Z3990,(R Z7492 u83 83),Z359⟩,⟨Z1368,Z5053,Z1368,Z1368⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z5986 u89 89),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R u116 Z3092 116),(R Z6837 u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z559 u67 67),Z4266,(R Z7617 u83 83),(R Z559 u67 67)⟩,⟨(R u32 Z1534 32),Z5220,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,Z6260,Z2302,Z2302⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7006,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4546,Z7816,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z5460,Z1765,Z1765⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6422 u83 83),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3512,Z7148,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,(R Z7300 u77 77),(R u1 Z9 1)⟩,⟨(R (R Z934 u66 66) u114 114),Z4642,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u98 Z1848 98),Z5534,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u50 Z2745 50),(R Z6525 u89 89),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z270,Z3823,(R (R Z7415 u77 77) u83 83),Z270⟩,⟨(R u32 Z1203 32),Z4814,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2024 u111 111),Z5752,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2978,Z6740,Z2978,Z2978⟩⟩,⟨⟨Z406,Z4074,Z7536,Z406⟩,⟨(R u32 Z1414 32),Z5091,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,Z6070,Z2209,Z2209⟩,⟨Z3152,(R Z6890 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z624,Z4358,(R Z7709 u89 89),Z624⟩,⟨(R u32 Z1580 32),Z5259,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2350 48),(R (R Z6308 u77 77) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,Z7064,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z7323 u83 83),(R u1 Z100 1)⟩,⟨(R u116 Z1034 116),Z4714,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5579,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6595,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z299 u66 66),Z3861,(R Z7454 u77 77),(R Z299 u66 66)⟩,⟨(R u96 Z1242 96),Z4875,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z5836,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6785 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4150,(R Z7559 u118 118),(R u74 Z501 74)⟩,⟨(R u96 Z1452 96),Z5139,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u111 111),Z6116,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3191,(R Z6943 u77 77),Z3191,Z3191⟩⟩,⟨⟨(R Z694 u10 10),Z4426,Z7769,(R Z694 u10 10)⟩,⟨(R u32 Z1630 32),Z5289,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2409 48),(R Z6345 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3433,Z7086,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3677,Z7367,Z161⟩,⟨(R u21 Z1104 21),Z4753,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1932,Z5679,Z1932,Z1932⟩,⟨Z2832,(R Z6636 u118 118),Z2832,Z2832⟩⟩,⟨⟨Z341,Z3879,(R Z7473 u77 77),Z341⟩,⟨(R Z1330 u10 10),Z4932,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z5903 u83 83),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3050,(R Z6811 u83 83),Z3050,Z3050⟩⟩,⟨⟨Z529,Z4218,(R Z7601 u83 83),Z529⟩,⟨(R (R Z1516 u77 77) u85 85),Z5184,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2274 112),Z6162,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3252,(R Z6967 u83 83),Z3252,Z3252⟩⟩,⟨⟨Z748,Z4498,Z7796,Z748⟩,⟨(R u96 Z1652 96),Z5414,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),(R Z6384 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3462,(R Z7121 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3724,Z7394,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1159 21),Z4776,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1992,Z5728,Z1992,Z1992⟩,⟨(R Z2890 u118 118),Z6700,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z377,Z4006,(R Z7497 u83 83),Z377⟩,⟨Z1374,Z5059,Z1374,Z1374⟩,⟨(R u98 (R u74 Z2171 74) 98),(R Z6012 u118 118),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3101,Z6853,Z3101,Z3101⟩⟩,⟨⟨(R Z564 u67 67),Z4282,(R (R Z7626 u83 83) u118 118),(R Z564 u67 67)⟩,⟨(R u96 Z1548 96),Z5227,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2308,(R Z6274 u118 118),Z2308,Z2308⟩,⟨Z3319,(R Z7017 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4570,(R Z7825 u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1787 u33 33),Z5476,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2612 113),(R Z6434 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3519,Z7154,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,(R Z7305 u77 77),(R u65 Z29 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z4662,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u116 Z1854 116),Z5540,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2749,Z6570,Z2749,Z2749⟩⟩,⟨⟨Z277,Z3827,(R (R Z7420 u77 77) u83 83),Z277⟩,⟨(R u32 Z1212 32),Z4822,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2029 u111 111),Z5792,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2988,(R Z6764 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z423 1),Z4094,(R Z7541 u118 118),(R u1 Z423 1)⟩,⟨(R u32 Z1424 32),Z5104,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,(R Z6084 u118 118),Z2217,Z2217⟩,⟨Z3156,Z6898,Z3156,Z3156⟩⟩,⟨⟨Z632,Z4374,(R Z7714 u89 89),Z632⟩,⟨(R u96 Z1600 96),Z5263,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2360 48),(R Z6318 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3384,(R (R Z7069 u77 77) u83 83),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7328 u83 83),(R u1 Z104 1)⟩,⟨(R u21 Z1056 21),Z4730,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1905,Z5585,Z1905,Z1905⟩,⟨(R (R Z2813 u51 51) u53 53),Z6602,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z308,Z3866,(R Z7459 u77 77),Z308⟩,⟨Z1255,Z4889,Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z5856,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3032,(R Z6793 u83 83),Z3032,Z3032⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4170,Z7564,(R u74 (R Z509 u66 66) 74)⟩,⟨Z1466,Z5143,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z6134,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z6948 u89 89),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4446,(R Z7777 u118 118),(R (R Z721 u77 77) u110 110)⟩,⟨(R u32 Z1638 32),Z5298,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2457 48),(R Z6350 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3439,Z7091,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z187,Z3699,Z7374,Z187⟩,⟨Z1133,Z4759,Z1133,Z1133⟩,⟨(R Z1950 u34 34),Z5694,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2836,Z6644,Z2836,Z2836⟩⟩,⟨⟨(R Z348 u67 67),Z3883,(R (R Z7482 u77 77) u118 118),(R Z348 u67 67)⟩,⟨(R u74 Z1349 74),Z4971,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2130 u97 97),Z5956,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3056,(R Z6816 u83 83),Z3056,Z3056⟩⟩,⟨⟨Z538,Z4234,(R (R Z7607 u83 83) u118 118),Z538⟩,⟨(R u32 Z1520 32),Z5197,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),(R Z6234 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3261 u111 111),(R Z6984 u89 89),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z4514,Z7801,(R (R Z772 u77 77) u111 111)⟩,⟨(R u96 Z1656 96),Z5426,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2512 113),Z6398,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,(R Z7126 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3741,(R (R Z7398 u77 77) u83 83),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u21 Z1164 21),Z4781,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2001,Z5738,Z2001,Z2001⟩,⟨(R u113 Z2930 113),Z6712,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z382,Z4022,(R Z7513 u89 89),Z382⟩,⟨Z1380,Z5063,Z1380,Z1380⟩,⟨(R u74 Z2178 74),Z6028,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3115,Z6861,Z3115,Z3115⟩⟩,⟨⟨Z590,Z4302,(R Z7630 u83 83),Z590⟩,⟨(R u96 Z1558 96),Z5233,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,Z6282,Z2313,Z2313⟩,⟨Z3323,(R Z7027 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z895,Z4586,Z7830,Z895⟩,⟨Z1796,Z5484,Z1796,Z1796⟩,⟨(R u116 Z2671 116),(R Z6444 u83 83),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3525,(R Z7163 u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3595,Z7311,(R u1 Z38 1)⟩,⟨Z990,Z4682,Z990,Z990⟩,⟨(R u98 Z1859 98),Z5561,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u50 Z2753 50),(R Z6584 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z287,Z3831,(R (R Z7436 u77 77) u89 89),Z287⟩,⟨(R u32 Z1219 32),Z4850,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z5813,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2996 u114 114),Z6770,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4118,Z7545,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1431 32),Z5111,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2224,Z6100,Z2224,Z2224⟩,⟨Z3167,Z6929,Z3167,Z3167⟩⟩,⟨⟨Z638,Z4390,(R (R Z7723 u89 89) u118 118),Z638⟩,⟨(R u96 Z1604 96),Z5267,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R (R Z6330 u77 77) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3394,(R Z7075 u77 77),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z152,Z3660,(R Z7344 u89 89),Z152⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4737,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1912,Z5624,Z1912,Z1912⟩,⟨Z2821,Z6614,Z2821,Z2821⟩⟩,⟨⟨Z316,Z3871,(R Z7464 u77 77),Z316⟩,⟨(R (R Z1279 u17 17) u57 57),Z4903,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5864,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3042,(R Z6801 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z513,Z4186,(R (R Z7580 u83 83) u89 89),Z513⟩,⟨(R u21 Z1483 21),Z5147,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2253 48),Z6142,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3228,(R Z6954 u118 118),Z3228,Z3228⟩⟩,⟨⟨Z737,Z4466,Z7781,Z737⟩,⟨(R u96 Z1644 96),Z5306,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2461 48),Z6365,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3449,(R (R Z7096 u83 83) u89 89),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3706,Z7379,(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4763,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u98 Z1963 98),Z5705,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2840,(R Z6676 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z353,Z3974,(R Z7486 u77 77),Z353⟩,⟨(R u74 Z1353 74),Z5007,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2135 u97 97),(R Z5972 u77 77),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u116 Z3080 116),(R Z6832 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z544,Z4250,(R (R Z7613 u83 83) u118 118),Z544⟩,⟨(R u32 Z1530 32),Z5213,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2292,(R Z6244 u83 83),Z2292,Z2292⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6990 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z777,Z4530,(R Z7811 u118 118),Z777⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5453,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2519 113),(R Z6414 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3503,Z7142,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3760,(R Z7404 u77 77),(R (R Z244 u77 77) u85 85)⟩,⟨Z1194,Z4799,Z1194,Z1194⟩,⟨Z2007,Z5744,Z2007,Z2007⟩,⟨(R u50 Z2957 50),Z6724,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z389,Z4038,(R Z7518 u89 89),Z389⟩,⟨Z1405,Z5067,Z1405,Z1405⟩,⟨Z2197,Z6040,Z2197,Z2197⟩,⟨Z3132,Z6867,Z3132,Z3132⟩⟩,⟨⟨(R u74 Z595 74),Z4322,(R (R Z7700 u89 89) u118 118),(R u74 Z595 74)⟩,⟨Z1572,Z5242,Z1572,Z1572⟩,⟨Z2318,Z6287,Z2318,Z2318⟩,⟨Z3327,Z7032,Z3327,Z3327⟩⟩,⟨⟨(R u50 Z899 50),Z4606,(R Z7847 u118 118),(R u50 Z899 50)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5510,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6502 u89 89),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3536,Z7168,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R (R Z7294 u77 77) u83 83),(R u1 Z4 1)⟩,⟨Z920,Z4630,Z920,Z920⟩,⟨(R u98 Z1845 98),Z5529,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2718 113),(R Z6520 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z263,Z3810,(R Z7410 u77 77),Z263⟩,⟨(R Z1199 u83 83),Z4808,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2016,Z5749,Z2016,Z2016⟩,⟨(R u50 Z2964 50),(R Z6735 u83 83),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z403,Z4062,Z7532,Z403⟩,⟨(R Z1411 u83 83),Z5072,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2205,(R Z6052 u83 83),Z2205,Z2205⟩,⟨Z3140,(R Z6886 u77 77),Z3140,Z3140⟩⟩,⟨⟨Z619,Z4346,(R Z7705 u89 89),Z619⟩,⟨(R u32 Z1577 32),Z5256,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R Z6298 u77 77) u83 83),(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,⟨Z3335,Z7059,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,Z7318,(R u1 Z91 1)⟩,⟨(R u116 Z1028 116),Z4702,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1873,Z5574,Z1873,Z1873⟩,⟨Z2796,Z6592,Z2796,Z2796⟩⟩,⟨⟨(R Z295 u66 66),Z3858,(R (R Z7442 u77 77) u89 89),(R Z295 u66 66)⟩,⟨(R u96 Z1236 96),Z4868,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z5830,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,(R Z6779 u77 77),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z495 74),Z4138,Z7551,(R u74 Z495 74)⟩,⟨(R u96 Z1446 96),Z5133,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2235,(R Z6112 u77 77),Z2235,Z2235⟩,⟨Z3181,(R Z6937 u77 77),Z3181,Z3181⟩⟩,⟨⟨Z671,Z4414,(R Z7728 u89 89),Z671⟩,⟨Z1624,Z5286,Z1624,Z1624⟩,⟨(R u48 Z2406 48),(R Z6340 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,(R Z7081 u77 77),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z158,Z3670,(R Z7350 u89 89),Z158⟩,⟨(R u21 Z1100 21),Z4745,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1923 u97 97),Z5659,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2829,Z6624,Z2829,Z2829⟩⟩,⟨⟨Z334,Z3876,(R Z7470 u77 77),Z334⟩,⟨Z1314,Z4926,Z1314,Z1314⟩,⟨(R (R Z2104 u33 33) u57 57),Z5872,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3047,(R (R Z6807 u83 83) u89 89),Z3047,Z3047⟩⟩,⟨⟨Z524,Z4206,(R (R Z7586 u83 83) u89 89),Z524⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5178,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z6156,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3236,(R (R Z6960 u83 83) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z743,Z4486,Z7791,Z743⟩,⟨(R u96 Z1649 96),Z5312,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),Z6374,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,(R Z7104 u83 83),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3718,(R Z7390 u118 118),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1149 21),Z4770,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1988,Z5721,Z1988,Z1988⟩,⟨(R Z2866 u52 52),(R Z6688 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z360,Z3994,(R Z7493 u83 83),Z360⟩,⟨Z1369,Z5056,Z1369,Z1369⟩,⟨(R u98 Z2164 98),Z5994,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u116 Z3093 116),Z6848,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z560 u67 67),Z4270,(R (R Z7623 u83 83) u118 118),(R Z560 u67 67)⟩,⟨(R u32 Z1535 32),Z5221,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2304,Z6262,Z2304,Z2304⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7009,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4550,Z7817,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z5462,Z1770,Z1770⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6424 u83 83),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3514,Z7149,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R (R Z7302 u77 77) u118 118),(R u1 Z12 1)⟩,⟨Z941,Z4646,Z941,Z941⟩,⟨(R u116 Z1850 116),Z5537,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u50 Z2746 50),(R Z6526 u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z272,Z3824,(R (R Z7416 u77 77) u83 83),Z272⟩,⟨(R u32 Z1206 32),Z4815,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2025 u111 111),Z5760,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2979,(R Z6743 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z417 1),Z4078,Z7537,(R u1 Z417 1)⟩,⟨(R u32 Z1418 32),Z5097,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2211,Z6072,Z2211,Z2211⟩,⟨Z3153,Z6892,Z3153,Z3153⟩⟩,⟨⟨Z628,Z4362,(R Z7710 u89 89),Z628⟩,⟨(R u32 Z1581 32),Z5260,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2351 48),(R Z6314 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,Z7066,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R Z7324 u83 83),(R u1 Z101 1)⟩,⟨(R u116 Z1035 116),Z4718,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1899,Z5580,Z1899,Z1899⟩,⟨(R (R Z2810 u51 51) u53 53),Z6596,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z300,Z3862,(R (R Z7456 u77 77) u118 118),Z300⟩,⟨(R u96 Z1244 96),Z4878,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z5837,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6788 u77 77) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4154,(R Z7560 u118 118),(R u74 Z504 74)⟩,⟨(R u96 Z1456 96),Z5140,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u111 111),(R Z6118 u83 83),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z6944 u77 77),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z695,Z4430,(R Z7771 u118 118),Z695⟩,⟨(R u32 Z1632 32),Z5290,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),(R Z6346 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,Z7087,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z184,Z3680,Z7368,Z184⟩,⟨(R u21 Z1105 21),Z4754,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1933,Z5681,Z1933,Z1933⟩,⟨Z2833,Z6638,Z2833,Z2833⟩⟩,⟨⟨Z342,Z3880,(R (R Z7479 u77 77) u118 118),Z342⟩,⟨(R Z1333 u10 10),Z4933,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5942,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3051,(R (R Z6813 u83 83) u118 118),Z3051,Z3051⟩⟩,⟨⟨Z531,Z4222,(R Z7602 u83 83),Z531⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5185,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z6164,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3255,(R Z6968 u83 83),Z3255,Z3255⟩⟩,⟨⟨Z749,Z4502,(R Z7798 u118 118),Z749⟩,⟨(R u96 Z1653 96),Z5420,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),Z6388,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3463,(R (R Z7123 u89 89) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3733,Z7395,(R u1 Z207 1)⟩,⟨(R u21 Z1160 21),Z4778,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1993,Z5730,Z1993,Z1993⟩,⟨(R u113 Z2921 113),Z6704,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z378,Z4010,(R Z7498 u83 83),Z378⟩,⟨Z1375,Z5060,Z1375,Z1375⟩,⟨(R u74 Z2172 74),Z6020,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3105,Z6856,Z3105,Z3105⟩⟩,⟨⟨Z565,Z4290,(R Z7627 u83 83),Z565⟩,⟨(R u96 Z1549 96),Z5230,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2310,(R Z6276 u118 118),Z2310,Z2310⟩,⟨Z3320,Z7018,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4574,(R Z7826 u118 118),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5477,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R Z6436 u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3521,Z7155,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7306 u77 77),(R u65 Z31 65)⟩,⟨(R (R Z960 u17 17) u51 51),Z4670,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5541,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2750,Z6572,Z2750,Z2750⟩⟩,⟨⟨Z281,Z3828,(R (R Z7421 u77 77) u83 83),Z281⟩,⟨(R u32 Z1215 32),Z4838,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨Z2991,Z6765,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z424 1),Z4098,Z7542,(R u1 Z424 1)⟩,⟨(R u32 Z1425 32),Z5106,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z6088,Z2218,Z2218⟩,⟨Z3157,Z6899,Z3157,Z3157⟩⟩,⟨⟨Z633,Z4378,(R Z7715 u89 89),Z633⟩,⟨(R u96 Z1601 96),Z5264,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2361 48),(R Z6320 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3385,(R (R Z7071 u77 77) u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z7329 u83 83),Z141⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4733,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1906,Z5586,Z1906,Z1906⟩,⟨Z2815,Z6604,Z2815,Z2815⟩⟩,⟨⟨Z309,Z3868,(R Z7460 u77 77),Z309⟩,⟨Z1257,Z4894,Z1257,Z1257⟩,⟨(R u112 Z2070 112),Z5857,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3035,(R Z6795 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4174,Z7565,(R u74 (R Z510 u66 66) 74)⟩,⟨(R u21 Z1471 21),Z5144,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2247 48),Z6136,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,Z6950,Z3211,Z3211⟩⟩,⟨⟨Z724,Z4450,Z7778,Z724⟩,⟨(R u32 Z1639 32),Z5303,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2458 48),(R Z6352 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3445,Z7092,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3701,Z7375,(R (R Z188 u66 66) u67 67)⟩,⟨Z1138,Z4760,Z1138,Z1138⟩,⟨(R u98 Z1951 98),Z5696,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2837,Z6646,Z2837,Z2837⟩⟩,⟨⟨(R Z349 u67 67),Z3884,(R Z7483 u77 77),(R Z349 u67 67)⟩,⟨(R u74 Z1350 74),Z4991,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2131 u97 97),Z5966,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3075,(R Z6817 u83 83),Z3075,Z3075⟩⟩,⟨⟨Z539,Z4238,(R Z7608 u83 83),Z539⟩,⟨(R u32 Z1521 32),Z5203,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),Z6238,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3262 u111 111),(R Z6985 u89 89),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z4518,(R Z7808 u118 118),(R (R Z773 u77 77) u111 111)⟩,⟨(R u96 Z1657 96),Z5427,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2514 113),Z6400,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z7138,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R (R Z7400 u77 77) u89 89),(R u65 Z221 65)⟩,⟨Z1167,Z4782,Z1167,Z1167⟩,⟨Z2002,Z5741,Z2002,Z2002⟩,⟨(R u113 Z2933 113),(R Z6716 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z383,Z4026,(R Z7514 u89 89),Z383⟩,⟨Z1383,Z5064,Z1383,Z1383⟩,⟨(R u98 (R u74 Z2182 74) 98),Z6030,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3121,(R Z6864 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z591 u10 10),Z4310,(R Z7631 u83 83),(R Z591 u10 10)⟩,⟨(R u96 Z1559 96),Z5234,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,Z6284,Z2314,Z2314⟩,⟨Z3324,(R Z7028 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u50 Z896 50),Z4590,Z7831,(R u50 Z896 50)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5501,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u116 Z2672 116),(R Z6446 u83 83),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3528,(R Z7164 u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3613,Z7313,(R u1 Z41 1)⟩,⟨Z992,Z4686,Z992,Z992⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5562,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2754,Z6586,Z2754,Z2754⟩⟩,⟨⟨Z288,Z3832,(R (R Z7437 u77 77) u89 89),Z288⟩,⟨(R u32 Z1221 32),Z4851,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z5815,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2997 u114 114),Z6771,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z4122,(R Z7547 u118 118),(R u65 Z447 65)⟩,⟨(R u32 Z1432 32),Z5114,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2225,Z6106,Z2225,Z2225⟩,⟨Z3175,Z6930,Z3175,Z3175⟩⟩,⟨⟨Z639,Z4398,(R (R Z7724 u89 89) u118 118),Z639⟩,⟨(R u96 Z1605 96),Z5272,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R (R Z6332 u77 77) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,(R (R Z7077 u77 77) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z153,Z3663,(R Z7345 u89 89),Z153⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4739,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1913,Z5649,Z1913,Z1913⟩,⟨Z2822,Z6616,Z2822,Z2822⟩⟩,⟨⟨Z317,Z3872,(R Z7465 u77 77),Z317⟩,⟨(R (R Z1280 u17 17) u57 57),Z4904,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5865,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3043,Z6802,Z3043,Z3043⟩⟩,⟨⟨Z517,Z4190,(R (R Z7581 u83 83) u89 89),Z517⟩,⟨(R u21 Z1484 21),Z5152,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2254 48),(R Z6150 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3232,Z6955,Z3232,Z3232⟩⟩,⟨⟨Z738,Z4470,(R Z7787 u118 118),Z738⟩,⟨(R u96 Z1645 96),Z5307,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),Z6366,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3451,(R Z7098 u83 83),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3707,Z7380,(R Z193 u66 66)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4764,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5706,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2843,(R Z6680 u118 118),Z2843,Z2843⟩⟩,⟨⟨Z354,Z3978,(R Z7487 u77 77),Z354⟩,⟨(R Z1355 u89 89),Z5028,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨Z3081,(R (R Z6834 u89 89) u118 118),Z3081,Z3081⟩⟩,⟨⟨Z545,Z4254,(R Z7614 u83 83),Z545⟩,⟨(R u32 Z1531 32),Z5216,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R Z6250 u89 89),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6991 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4534,Z7812,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5455,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R Z6416 u83 83),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3505,Z7143,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z247,Z3761,(R (R Z7406 u77 77) u118 118),Z247⟩,⟨(R (R Z1195 u83 83) u85 85),Z4802,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2009,Z5745,Z2009,Z2009⟩,⟨Z2958,(R Z6726 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z392,Z4042,(R Z7519 u89 89),Z392⟩,⟨(R (R Z1407 u83 83) u89 89),Z5068,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2198,(R Z6042 u77 77),Z2198,Z2198⟩,⟨Z3133,(R Z6875 u118 118),Z3133,Z3133⟩⟩,⟨⟨Z600,Z4326,(R Z7701 u89 89),Z600⟩,⟨(R u32 Z1573 32),Z5247,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2319,Z6288,Z2319,Z2319⟩,⟨Z3328,(R Z7053 u77 77),Z3328,Z3328⟩⟩,⟨⟨(R u50 Z901 50),Z4610,Z7849,(R u50 Z901 50)⟩,⟨Z1818,Z5521,Z1818,Z1818⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6504 u89 89),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3540,Z7169,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R (R Z7296 u77 77) u89 89),(R u1 Z5 1)⟩,⟨(R (R Z932 u66 66) u114 114),Z4634,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u98 Z1846 98),Z5531,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2719 113),(R Z6522 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z265,Z3820,(R (R (R Z7412 u77 77) u83 83) u89 89),Z265⟩,⟨(R (R Z1200 u83 83) u85 85),Z4811,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2019,Z5750,Z2019,Z2019⟩,⟨Z2965,(R Z6737 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z404,Z4066,(R Z7534 u118 118),Z404⟩,⟨(R (R Z1412 u83 83) u89 89),Z5077,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2206,(R Z6058 u89 89),Z2206,Z2206⟩,⟨Z3141,Z6887,Z3141,Z3141⟩⟩,⟨⟨Z621,Z4350,(R (R Z7707 u89 89) u118 118),Z621⟩,⟨(R u32 Z1578 32),Z5257,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2346 u77 77) u110 110),(R (R Z6300 u77 77) u83 83),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3337,Z7060,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,Z7319,(R u1 Z92 1)⟩,⟨(R u116 Z1030 116),Z4706,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5576,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2797,Z6593,Z2797,Z2797⟩⟩,⟨⟨(R Z296 u66 66),Z3859,(R (R Z7443 u77 77) u89 89),(R Z296 u66 66)⟩,⟨(R u96 Z1238 96),Z4871,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z5831,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3009,(R (R Z6780 u77 77) u83 83),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z497 74),Z4142,(R Z7557 u118 118),(R u74 Z497 74)⟩,⟨(R u96 Z1450 96),Z5137,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2236 u111 111),Z6114,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3182,(R Z6939 u77 77),Z3182,Z3182⟩⟩,⟨⟨Z679,Z4418,(R Z7730 u89 89),Z679⟩,⟨(R u32 Z1628 32),Z5287,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),(R Z6342 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3430,(R Z7082 u83 83),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z159,Z3672,(R Z7351 u89 89),Z159⟩,⟨(R u21 Z1101 21),Z4746,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1924,Z5661,Z1924,Z1924⟩,⟨Z2830,Z6628,Z2830,Z2830⟩⟩,⟨⟨Z335,Z3877,(R Z7471 u77 77),Z335⟩,⟨Z1316,Z4929,Z1316,Z1316⟩,⟨(R Z2105 u33 33),Z5883,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3048,(R Z6809 u83 83),Z3048,Z3048⟩⟩,⟨⟨Z525,Z4210,(R Z7598 u83 83),Z525⟩,⟨(R (R Z1514 u85 85) u89 89),Z5181,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z6158,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3248,(R Z6962 u83 83),Z3248,Z3248⟩⟩,⟨⟨Z744,Z4490,Z7792,Z744⟩,⟨(R u96 Z1650 96),Z5362,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),Z6375,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3458,(R Z7119 u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3719,Z7392,(R u1 Z201 1)⟩,⟨(R u21 Z1151 21),Z4773,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1989,Z5723,Z1989,Z1989⟩,⟨(R u116 Z2872 116),Z6692,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z372,Z3998,(R Z7494 u83 83),Z372⟩,⟨Z1370,Z5057,Z1370,Z1370⟩,⟨(R u74 Z2166 74),Z5998,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3094,Z6849,Z3094,Z3094⟩⟩,⟨⟨(R Z562 u67 67),Z4274,(R (R Z7624 u83 83) u118 118),(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),Z5223,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,Z6264,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7011 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4558,(R Z7823 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1783,Z5463,Z1783,Z1783⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z6432 u83 83) u118 118),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3515,Z7151,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3572,(R Z7303 u77 77),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z957 u17 17),Z4650,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1851,Z5538,Z1851,Z1851⟩,⟨(R u50 Z2747 50),(R Z6528 u89 89),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z275,Z3825,(R (R (R Z7418 u77 77) u83 83) u118 118),Z275⟩,⟨(R u32 Z1209 32),Z4817,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2027 u111 111),Z5785,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2984,Z6745,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z420 1),Z4082,Z7538,(R u1 Z420 1)⟩,⟨(R u32 Z1419 32),Z5100,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2212,Z6074,Z2212,Z2212⟩,⟨Z3154,(R Z6896 u118 118),Z3154,Z3154⟩⟩,⟨⟨Z630,Z4366,(R Z7711 u89 89),Z630⟩,⟨(R u32 Z1582 32),Z5261,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),(R Z6315 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,Z7067,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R Z7325 u83 83),(R u1 Z102 1)⟩,⟨(R Z1036 u83 83),Z4722,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1900,Z5582,Z1900,Z1900⟩,⟨(R Z2811 u53 53),Z6598,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z305,Z3863,(R Z7457 u77 77),Z305⟩,⟨(R u96 Z1245 96),Z4879,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z5849,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6791 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4158,Z7561,(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1457 96),Z5141,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u111 111),(R Z6120 u83 83),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3207 u110 110),(R Z6945 u77 77),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z697 u10 10),Z4438,Z7773,(R Z697 u10 10)⟩,⟨(R u32 Z1633 32),Z5291,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2411 48),(R Z6347 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3436,Z7088,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z185,Z3684,Z7370,Z185⟩,⟨Z1114,Z4756,Z1114,Z1114⟩,⟨Z1934,Z5684,Z1934,Z1934⟩,⟨Z2834,Z6640,Z2834,Z2834⟩⟩,⟨⟨Z346,Z3881,(R (R Z7480 u77 77) u118 118),Z346⟩,⟨(R u74 Z1347 74),Z4935,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2110,Z5951,Z2110,Z2110⟩,⟨Z3052,(R Z6814 u83 83),Z3052,Z3052⟩⟩,⟨⟨Z534,Z4226,(R Z7603 u83 83),Z534⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5186,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2279 112),Z6166,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3258 u111 111),(R Z6969 u83 83),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z767,Z4506,Z7799,Z767⟩,⟨(R u96 Z1654 96),Z5422,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z6390,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3464,(R Z7124 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3735,Z7396,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u21 Z1161 21),Z4779,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1996,Z5731,Z1996,Z1996⟩,⟨(R u113 Z2924 113),Z6708,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z379,Z4014,(R Z7499 u83 83),Z379⟩,⟨Z1376,Z5061,Z1376,Z1376⟩,⟨(R u98 Z2176 98),Z6022,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3108,(R Z6858 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z574,Z4294,(R Z7628 u83 83),Z574⟩,⟨(R u96 Z1556 96),Z5231,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2311,Z6278,Z2311,Z2311⟩,⟨Z3321,Z7019,Z3321,Z3321⟩⟩,⟨⟨Z883,Z4578,Z7827,Z883⟩,⟨(R (R Z1789 u33 33) u51 51),Z5479,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2615 113),(R Z6440 u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3522,Z7156,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3589,(R Z7307 u83 83),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R (R Z962 u17 17) u51 51),Z4674,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u98 Z1857 98),Z5557,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u50 Z2751 50),Z6574,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z282,Z3829,(R (R Z7422 u77 77) u83 83),Z282⟩,⟨(R u32 Z1216 32),Z4843,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z5801,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2993 u114 114),(R Z6766 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u1 Z426 1),Z4102,Z7543,(R u1 Z426 1)⟩,⟨(R u32 Z1426 32),Z5107,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2219,Z6092,Z2219,Z2219⟩,⟨Z3158,Z6918,Z3158,Z3158⟩⟩,⟨⟨Z634,Z4382,(R Z7716 u89 89),Z634⟩,⟨(R u96 Z1602 96),Z5265,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),(R Z6322 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3392,(R Z7073 u77 77),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3654,(R Z7330 u83 83),Z146⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4734,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1907,Z5597,Z1907,Z1907⟩,⟨Z2817,(R Z6612 u118 118),Z2817,Z2817⟩⟩,⟨⟨Z310,Z3869,(R Z7461 u77 77),Z310⟩,⟨(R (R Z1276 u17 17) u57 57),Z4897,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z5859,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3037,Z6797,Z3037,Z3037⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4178,Z7566,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u21 Z1477 21),Z5145,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2248 48),Z6138,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3222,Z6951,Z3222,Z3222⟩⟩,⟨⟨Z735,Z4454,Z7779,Z735⟩,⟨(R u32 Z1642 32),Z5304,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2459 48),(R Z6358 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3446,Z7093,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3703,Z7376,(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1142 u85 85),Z4761,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1954,Z5697,Z1954,Z1954⟩,⟨Z2838,Z6648,Z2838,Z2838⟩⟩,⟨⟨(R Z351 u67 67),Z3885,(R Z7484 u77 77),(R Z351 u67 67)⟩,⟨Z1351,Z4996,Z1351,Z1351⟩,⟨(R Z2133 u97 97),Z5968,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3077 u52 52),(R Z6830 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z541,Z4242,(R Z7609 u83 83),Z541⟩,⟨(R u32 Z1522 32),Z5208,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),(R Z6242 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3264,(R (R Z6987 u89 89) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z4522,(R Z7809 u118 118),(R (R Z774 u77 77) u111 111)⟩,⟨(R u96 Z1658 96),Z5429,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2515 113),(R (R Z6406 u83 83) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R Z7140 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,(R Z7402 u77 77),(R u65 Z227 65)⟩,⟨Z1173,Z4783,Z1173,Z1173⟩,⟨Z2004,Z5742,Z2004,Z2004⟩,⟨(R u113 Z2936 113),(R Z6718 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z385,Z4030,(R Z7515 u89 89),Z385⟩,⟨Z1385,Z5065,Z1385,Z1385⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨(R (R Z3130 u53 53) u57 57),Z6865,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4314,(R Z7697 u89 89),(R u74 Z593 74)⟩,⟨(R u96 Z1560 96),Z5236,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,Z6285,Z2315,Z2315⟩,⟨Z3325,(R Z7029 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z897,Z4598,Z7832,Z897⟩,⟨(R (R Z1814 u67 67) u97 97),Z5505,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u116 Z2673 116),(R Z6448 u83 83),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3533,(R Z7165 u118 118),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z3614,(R Z7315 u118 118),(R (R Z61 u10 10) u34 34)⟩,⟨(R Z1011 u52 52),Z4690,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 Z1863 116),Z5563,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2758 u53 53),Z6588,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z289,Z3852,(R (R (R Z7439 u77 77) u89 89) u118 118),Z289⟩,⟨(R u96 Z1229 96),Z4854,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z5816,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2998 u114 114),Z6775,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z486 74),Z4126,Z7548,(R u74 Z486 74)⟩,⟨(R u96 Z1440 96),Z5122,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,Z6108,Z2229,Z2229⟩,⟨Z3176,(R Z6932 u77 77),Z3176,Z3176⟩⟩,⟨⟨Z640,Z4402,(R (R Z7725 u89 89) u118 118),Z640⟩,⟨(R u96 Z1606 96),Z5277,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),(R Z6334 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,(R Z7078 u77 77),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z155,Z3665,(R Z7346 u89 89),Z155⟩,⟨Z1095,Z4740,Z1095,Z1095⟩,⟨(R Z1918 u97 97),Z5655,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2823,Z6618,Z2823,Z2823⟩⟩,⟨⟨Z320,Z3873,(R Z7466 u77 77),Z320⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨Z2079,Z5866,Z2079,Z2079⟩,⟨Z3044,Z6803,Z3044,Z3044⟩⟩,⟨⟨Z518,Z4194,(R (R (R Z7583 u83 83) u89 89) u118 118),Z518⟩,⟨Z1485,Z5164,Z1485,Z1485⟩,⟨(R u48 Z2255 48),(R Z6152 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3233,Z6956,Z3233,Z3233⟩⟩,⟨⟨Z739,Z4474,(R Z7788 u118 118),Z739⟩,⟨(R u96 Z1646 96),Z5308,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2467 48),Z6367,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3452,(R Z7099 u83 83),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z194,Z3708,Z7381,Z194⟩,⟨(R (R Z1146 u85 85) u118 118),Z4766,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1977,Z5707,Z1977,Z1977⟩,⟨Z2844,(R Z6682 u118 118),Z2844,Z2844⟩⟩,⟨⟨Z356,Z3982,(R Z7488 u77 77),Z356⟩,⟨Z1360,Z5030,Z1360,Z1360⟩,⟨(R Z2159 u10 10),(R Z5978 u83 83),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u116 Z3086 116),(R Z6835 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z548,Z4258,(R Z7615 u83 83),Z548⟩,⟨(R u32 Z1532 32),Z5217,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2300,(R Z6252 u89 89),Z2300,Z2300⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7004 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4538,Z7813,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5456,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6418 u83 83),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3506,Z7145,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z258,Z3762,(R Z7407 u77 77),Z258⟩,⟨(R (R Z1196 u83 83) u85 85),Z4804,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2010,Z5746,Z2010,Z2010⟩,⟨Z2959,Z6729,Z2959,Z2959⟩⟩,⟨⟨Z398,Z4046,(R Z7520 u89 89),Z398⟩,⟨(R (R Z1408 u83 83) u89 89),Z5069,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2199,(R Z6044 u77 77),Z2199,Z2199⟩,⟨Z3134,(R Z6876 u118 118),Z3134,Z3134⟩⟩,⟨⟨Z601,Z4330,(R Z7702 u89 89),Z601⟩,⟨(R u32 Z1574 32),Z5250,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,Z6290,Z2338,Z2338⟩,⟨Z3331,Z7054,Z3331,Z3331⟩⟩,⟨⟨(R u50 Z902 50),Z4614,Z7851,(R u50 Z902 50)⟩,⟨(R Z1840 u34 34),Z5524,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6506 u89 89),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3543,Z7170,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R Z7299 u77 77),(R u1 Z8 1)⟩,⟨(R (R Z933 u66 66) u114 114),Z4638,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5533,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u113 Z2724 113),(R Z6524 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z267,Z3821,(R (R Z7414 u77 77) u83 83),Z267⟩,⟨Z1201,Z4812,Z1201,Z1201⟩,⟨Z2022,Z5751,Z2022,Z2022⟩,⟨(R u50 Z2966 50),Z6739,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z405,Z4070,Z7535,Z405⟩,⟨Z1413,Z5083,Z1413,Z1413⟩,⟨Z2208,Z6066,Z2208,Z2208⟩,⟨Z3147,(R Z6888 u83 83),Z3147,Z3147⟩⟩,⟨⟨Z622,Z4354,(R Z7708 u89 89),Z622⟩,⟨(R u32 Z1579 32),Z5258,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),(R (R Z6306 u77 77) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3338,Z7061,Z3338,Z3338⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R (R Z7321 u83 83) u89 89),(R u1 Z99 1)⟩,⟨(R u116 Z1031 116),Z4710,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5577,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2807,Z6594,Z2807,Z2807⟩⟩,⟨⟨(R Z298 u66 66),Z3860,(R Z7453 u77 77),(R Z298 u66 66)⟩,⟨(R u96 Z1241 96),Z4874,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z5833,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,(R (R Z6782 u77 77) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z498 74),Z4146,(R Z7558 u118 118),(R u74 Z498 74)⟩,⟨(R u96 Z1451 96),Z5138,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2237 u111 111),Z6115,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3184,(R (R Z6941 u77 77) u118 118),Z3184,Z3184⟩⟩,⟨⟨Z680,Z4422,(R Z7731 u89 89),Z680⟩,⟨(R u32 Z1629 32),Z5288,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R Z6344 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3432,(R Z7084 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3675,Z7363,Z160⟩,⟨(R u21 Z1102 21),Z4751,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1927,Z5671,Z1927,Z1927⟩,⟨Z2831,(R Z6634 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z336,Z3878,(R Z7472 u77 77),Z336⟩,⟨Z1329,Z4931,Z1329,Z1329⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z5895 u77 77),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3049,(R Z6810 u83 83),Z3049,Z3049⟩⟩,⟨⟨Z528,Z4214,(R (R Z7600 u83 83) u118 118),Z528⟩,⟨(R (R Z1515 u77 77) u89 89),Z5183,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2273 112),Z6160,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3250,(R (R Z6966 u83 83) u118 118),Z3250,Z3250⟩⟩,⟨⟨Z747,Z4494,Z7795,Z747⟩,⟨(R u96 Z1651 96),Z5368,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),Z6376,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,(R Z7120 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3721,Z7393,(R u1 Z205 1)⟩,⟨(R u21 Z1152 21),Z4775,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1990,Z5727,Z1990,Z1990⟩,⟨(R u116 Z2873 116),Z6696,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z374,Z4002,(R (R Z7496 u83 83) u118 118),Z374⟩,⟨Z1371,Z5058,Z1371,Z1371⟩,⟨(R u98 Z2170 98),Z6002,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u116 Z3098 116),(R Z6851 u118 118),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z563 u67 67),Z4278,(R (R Z7625 u83 83) u118 118),(R Z563 u67 67)⟩,⟨(R u96 Z1547 96),Z5224,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,Z6266,Z2306,Z2306⟩,⟨Z3317,Z7013,Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4566,(R Z7824 u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5473,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6433 u83 83),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3517,(R Z7153 u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7304 u77 77),(R u65 Z28 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4654,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u116 Z1852 116),Z5539,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2748,(R Z6532 u89 89),Z2748,Z2748⟩⟩,⟨⟨Z276,Z3826,(R (R Z7419 u77 77) u83 83),Z276⟩,⟨(R u32 Z1210 32),Z4818,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u111 111),Z5791,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2985,Z6746,Z2985,Z2985⟩⟩,⟨⟨(R u1 Z421 1),Z4090,Z7539,(R u1 Z421 1)⟩,⟨(R u32 Z1420 32),Z5101,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2214,Z6076,Z2214,Z2214⟩,⟨Z3155,Z6897,Z3155,Z3155⟩⟩,⟨⟨Z631,Z4370,(R (R Z7713 u89 89) u118 118),Z631⟩,⟨(R u96 Z1599 96),Z5262,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2359 48),(R Z6316 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,(R Z7068 u77 77),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R (R Z7327 u83 83) u118 118),(R u1 Z103 1)⟩,⟨(R u21 Z1044 21),Z4726,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1901,Z5583,Z1901,Z1901⟩,⟨(R Z2812 u51 51),Z6600,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z306,Z3864,(R Z7458 u77 77),Z306⟩,⟨(R u96 Z1247 96),Z4881,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z5855,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,(R Z6792 u77 77),Z3031,Z3031⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4166,Z7562,(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1458 96),Z5142,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R Z6126 u89 89),Z2242,Z2242⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z6946 u83 83),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u74 Z714 74),Z4442,Z7775,(R u74 Z714 74)⟩,⟨(R u32 Z1636 32),Z5293,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),(R Z6348 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3437,(R Z7090 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z186,Z3688,(R Z7372 u118 118),Z186⟩,⟨Z1121,Z4757,Z1121,Z1121⟩,⟨(R Z1946 u34 34),Z5692,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2835,Z6642,Z2835,Z2835⟩⟩,⟨⟨(R Z347 u67 67),Z3882,(R (R Z7481 u77 77) u118 118),(R Z347 u67 67)⟩,⟨Z1348,Z4940,Z1348,Z1348⟩,⟨Z2113,Z5954,Z2113,Z2113⟩,⟨Z3055,(R Z6815 u83 83),Z3055,Z3055⟩⟩,⟨⟨Z536,Z4230,(R Z7605 u83 83),Z536⟩,⟨Z1519,Z5189,Z1519,Z1519⟩,⟨(R u112 Z2280 112),Z6168,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3260 u111 111),(R Z6983 u89 89),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z771 u77 77),Z4510,Z7800,(R Z771 u77 77)⟩,⟨(R u96 Z1655 96),Z5423,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2511 113),Z6393,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,(R Z7125 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3739,Z7397,(R u1 Z212 1)⟩,⟨(R u21 Z1162 21),Z4780,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1999,Z5733,Z1999,Z1999⟩,⟨(R u113 Z2927 113),Z6710,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z380,Z4018,(R Z7500 u83 83),Z380⟩,⟨Z1378,Z5062,Z1378,Z1378⟩,⟨(R u98 (R u74 Z2177 74) 98),Z6026,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3109,Z6860,Z3109,Z3109⟩⟩,⟨⟨(R Z588 u10 10),Z4298,(R Z7629 u83 83),(R Z588 u10 10)⟩,⟨(R u96 Z1557 96),Z5232,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,Z6280,Z2312,Z2312⟩,⟨Z3322,Z7020,Z3322,Z3322⟩⟩,⟨⟨Z894,Z4582,Z7828,Z894⟩,⟨(R (R Z1791 u33 33) u51 51),Z5480,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u116 Z2660 116),(R Z6442 u83 83),(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3524,Z7157,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3591,(R Z7309 u89 89),(R u1 Z36 1)⟩,⟨Z989,Z4678,Z989,Z989⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5560,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u50 Z2752 50),(R Z6582 u118 118),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z283,Z3830,(R (R Z7435 u77 77) u89 89),Z283⟩,⟨(R u32 Z1218 32),Z4848,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z5807,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2994 u114 114),(R Z6768 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4106,Z7544,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1430 32),Z5110,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z6094,Z2223,Z2223⟩,⟨Z3163,(R Z6919 u83 83),Z3163,Z3163⟩⟩,⟨⟨Z637,Z4386,(R Z7717 u89 89),Z637⟩,⟨(R u96 Z1603 96),Z5266,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R Z6324 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3393,(R Z7074 u77 77),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z149,Z3656,(R Z7331 u83 83),Z149⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4736,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1911,Z5603,Z1911,Z1911⟩,⟨Z2818,Z6613,Z2818,Z2818⟩⟩,⟨⟨Z315,Z3870,(R (R Z7463 u77 77) u118 118),Z315⟩,⟨(R (R Z1278 u17 17) u57 57),Z4900,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z5862,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3041,Z6799,Z3041,Z3041⟩⟩,⟨⟨Z512,Z4182,(R (R Z7579 u83 83) u89 89),Z512⟩,⟨(R u21 Z1481 21),Z5146,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2249 48),Z6140,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3223,Z6952,Z3223,Z3223⟩⟩,⟨⟨Z736,Z4458,Z7780,Z736⟩,⟨(R u96 Z1643 96),Z5305,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2460 48),(R Z6360 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3447,Z7094,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3704,(R Z7378 u118 118),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4762,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u98 Z1957 98),Z5704,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2839,Z6652,Z2839,Z2839⟩⟩,⟨⟨(R Z352 u67 67),Z3886,(R Z7485 u77 77),(R Z352 u67 67)⟩,⟨(R u74 Z1352 74),Z5001,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2134 u97 97),(R Z5970 u77 77),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3078 u52 52),(R Z6831 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z542,Z4246,(R Z7611 u83 83),Z542⟩,⟨(R u32 Z1523 32),Z5211,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),(R Z6243 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6989 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z775 u111 111),Z4526,(R Z7810 u118 118),(R Z775 u111 111)⟩,⟨(R u98 Z1749 98),Z5430,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2517 113),(R (R Z6408 u83 83) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3501,Z7141,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,(R Z7403 u77 77),(R u65 Z233 65)⟩,⟨Z1184,Z4787,Z1184,Z1184⟩,⟨Z2006,Z5743,Z2006,Z2006⟩,⟨Z2946,(R Z6720 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z386,Z4034,(R (R Z7517 u89 89) u118 118),Z386⟩,⟨Z1396,Z5066,Z1396,Z1396⟩,⟨Z2191,Z6038,Z2191,Z2191⟩,⟨(R (R Z3131 u53 53) u57 57),Z6866,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z594 74),Z4318,(R Z7698 u89 89),(R u74 Z594 74)⟩,⟨(R u96 Z1561 96),Z5239,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2316,Z6286,Z2316,Z2316⟩,⟨Z3326,Z7031,Z3326,Z3326⟩⟩,⟨⟨(R u50 Z898 50),Z4602,(R Z7846 u118 118),(R u50 Z898 50)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5508,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u116 Z2674 116),(R Z6498 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3534,Z7167,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3615,Z7316,(R u1 Z89 1)⟩,⟨(R Z1014 u52 52),Z4694,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1864 116),Z5564,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2787,Z6589,Z2787,Z2787⟩⟩,⟨⟨Z293,Z3854,(R (R Z7440 u77 77) u89 89),Z293⟩,⟨(R u96 Z1232 96),Z4857,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z5825,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,Z6776,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z488 74),Z4130,Z7549,(R u74 Z488 74)⟩,⟨(R u96 Z1444 96),Z5127,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2230,(R Z6110 u77 77),Z2230,Z2230⟩,⟨Z3179,(R (R Z6933 u77 77) u83 83),Z3179,Z3179⟩⟩,⟨⟨Z643,Z4406,(R (R Z7726 u89 89) u118 118),Z643⟩,⟨(R u96 Z1607 96),Z5281,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R Z6336 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3399,(R Z7079 u77 77),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z156,Z3666,(R (R Z7348 u89 89) u118 118),Z156⟩,⟨(R u21 Z1096 21),Z4742,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1920 u97 97),Z5657,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2827,Z6620,Z2827,Z2827⟩⟩,⟨⟨Z323,Z3874,(R Z7467 u77 77),Z323⟩,⟨Z1309,Z4916,Z1309,Z1309⟩,⟨Z2083,Z5870,Z2083,Z2083⟩,⟨Z3045,Z6804,Z3045,Z3045⟩⟩,⟨⟨Z519,Z4198,(R (R Z7584 u83 83) u89 89),Z519⟩,⟨(R u21 Z1486 21),Z5167,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2259 48),Z6153,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3234,Z6957,Z3234,Z3234⟩⟩,⟨⟨Z740,Z4478,(R Z7789 u118 118),Z740⟩,⟨(R u96 Z1647 96),Z5309,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2469 48),Z6368,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3454,(R (R Z7102 u83 83) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3710,Z7382,(R u1 Z195 1)⟩,⟨(R Z1147 u118 118),Z4767,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1978,Z5712,Z1978,Z1978⟩,⟨Z2864,(R Z6684 u118 118),Z2864,Z2864⟩⟩,⟨⟨Z357,Z3986,(R (R Z7490 u83 83) u89 89),Z357⟩,⟨Z1362,Z5042,Z1362,Z1362⟩,⟨(R (R Z2160 u10 10) u34 34),(R Z5980 u83 83),(R (R Z2160 u10 10) u34 34),(R (R Z2160 u10 10) u34 34)⟩,⟨(R u116 Z3087 116),(R Z6836 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z557,Z4262,(R Z7616 u83 83),Z557⟩,⟨(R u32 Z1533 32),Z5218,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2301,Z6258,Z2301,Z2301⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7005,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4542,Z7815,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5459,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6420 u83 83),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3510,(R Z7147 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z261,Z3763,(R Z7408 u77 77),Z261⟩,⟨(R (R Z1197 u83 83) u85 85),Z4805,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2013,Z5747,Z2013,Z2013⟩,⟨Z2962,Z6732,Z2962,Z2962⟩⟩,⟨⟨Z400,Z4054,(R Z7521 u89 89),Z400⟩,⟨(R Z1409 u89 89),Z5070,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2203,Z6046,Z2203,Z2203⟩,⟨Z3135,Z6878,Z3135,Z3135⟩⟩,⟨⟨(R u74 Z606 74),Z4334,(R Z7703 u89 89),(R u74 Z606 74)⟩,⟨(R u32 Z1575 32),Z5253,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R (R Z2343 u77 77) u110 110) u111 111),Z6292,(R (R (R Z2343 u77 77) u110 110) u111 111),(R (R (R Z2343 u77 77) u110 110) u111 111)⟩,⟨Z3333,(R Z7055 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u50 Z903 50),Z4618,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1843 u52 52),Z5526,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z6516 u89 89) u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3555,Z7171,Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41731 ok41731)
