import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s13897 : Store4 := (node (node (node (node (node (lf 1106053) (lf 2105529) (lf 69826572574799) (lf 9371873843126332932172)) (node (lf 112709673787531) (lf 5167996997) (lf 3440913) (lf 1157532866709061658)) (node (lf 14698143899) (lf 1761367) (lf 3244399) (lf 8559982879317617229832)) (node (lf 11745452171) (lf 1827037) (lf 8855364983772758523934) (lf 7305658340891777351716))) (node (node (lf 13355786375) (lf 8412670172895966150788) (lf 140753663541456) (lf 1157502079175065608)) (node (lf 1215997190170869775) (lf 52232104534087) (lf 3211559) (lf 1157518573862993958)) (node (lf 12819095695) (lf 8120901705) (lf 5829873768000938803216) (lf 115458250539022)) (node (lf 61026049777679) (lf 1876163) (lf 9372026945722454507560) (lf 945849391376580646))) (node (node (lf 110510650499207) (lf 40136939708425) (lf 9445854496202495295672) (lf 1157509776025010188)) (node (lf 82208726765350394861289480) (lf 8781587041621250719886) (lf 3440961) (lf 115460129767457)) (node (lf 11611185285) (lf 120410684874907) (lf 8855220860888101011472) (lf 134151424737300)) (node (lf 2007225) (lf 16040911047) (lf 7600959373956556062766) (lf 945864784808034346))) (node (node (lf 13624254603) (lf 8560262142083443769480) (lf 3350935) (lf 1157515273717448718)) (node (lf 14362542214) (lf 120410953392339) (lf 3391821) (lf 115462009790534)) (node (lf 89464347826477860678565896) (lf 6376087639) (lf 7600842270470639566876) (lf 945846092036341786)) (node (lf 1400987) (lf 9150666052579048063176) (lf 1144026463994478646) (lf 1400987)))) (node (node (node (lf 1597579) (lf 1630403) (lf 1648386740299874350) (lf 8855419053356566134862)) (node (lf 112711552835717) (lf 100344237589254090412032012) (lf 3424537) (lf 115459056738330)) (node (lf 85837127663781805736280076) (lf 1777879) (lf 3408249) (lf 945847190340026376)) (node (lf 3020251149) (lf 1826977) (lf 8043564134837543878696) (lf 8781397866791225835556))) (node (node (lf 1368199) (lf 179226167328839) (lf 1135043461982748884) (lf 765700456466169864)) (node (lf 113809185431687) (lf 61029271330887) (lf 3424553) (lf 141301338390566)) (node (lf 270365) (lf 14564384921) (lf 6346391609265000529936) (lf 945846091231035406)) (node (lf 131404458745999) (lf 128658297356482) (lf 8855220876281263800364) (lf 7453376409769309945894))) (node (node (lf 110511187370117) (lf 57730333745221) (lf 2072701) (lf 765688905285771276)) (node (lf 79724190736521) (lf 5436465229) (lf 3293509) (lf 1044928582843695146)) (node (lf 30239724216359) (lf 990912328639266970) (lf 7600959357463881646096) (lf 115460129767444)) (node (lf 170428463513655) (lf 15503777959) (lf 9371864819434403758126) (lf 134154512842794))) (node (node (lf 11476885643) (lf 181425459003467) (lf 3547567) (lf 882794047180668942)) (node (lf 10330573028833030774792) (lf 1744981) (lf 3318163) (lf 1157555959406379078)) (node (lf 828755251310133384) (lf 6375989279) (lf 9372026939125384740892) (lf 1098969578878582810)) (node (lf 4228309023) (lf 9150666052578913616040) (lf 1144046255204073526) (lf 4228309023)))) (node (node (node (lf 13221568645) (lf 178125984563269) (lf 9372026984762366017710) (lf 9372026966613175435342)) (node (lf 7527046280383705464964) (lf 114912724033677) (lf 3408159) (lf 141303619993626)) (node (lf 990879889489084556) (lf 14430134471) (lf 3539321) (lf 738667307118788620)) (node (lf 95119165653132) (lf 1777873) (lf 900812289283113000) (lf 1098971778572959780))) (node (node (lf 22541666230281) (lf 118211393151111) (lf 17047535830) (lf 1157533965012746248)) (node (lf 113811198697611) (lf 131405666967695) (lf 3244331) (lf 141303620091942)) (node (lf 1319069) (lf 16711884953) (lf 6420223621556246741008) (lf 134154512613390)) (node (lf 1071961176664260750) (lf 16443547845) (lf 9371864818334892130348) (lf 945866983562887206))) (node (node (lf 110512261243017) (lf 128106595147973) (lf 2105473) (lf 891801246301208588)) (node (lf 936836693155217544) (lf 7583965201) (lf 3227975) (lf 1157555957527330858)) (node (lf 127004935774343) (lf 8389369933) (lf 8855364976076177129488) (lf 1071965570347876372)) (node (lf 8120639529) (lf 62129453998121) (lf 9298086850338686091310) (lf 134155989565544))) (node (node (lf 24740957921293) (lf 129207314784459) (lf 3326217) (lf 115458251431950)) (node (lf 972878685320454280) (lf 119311307530437) (lf 3514795) (lf 141303217799278)) (node (lf 1400875) (lf 14967070879) (lf 8043564129339985739806) (lf 945864783734292506)) (node (lf 2089151) (lf 8389533773) (lf 9298077857433082495048) (lf 2089151)))) (node (node (node (lf 882795696314450053) (lf 117111747289221) (lf 9372022478413690945710) (lf 9372063014101892137072)) (node (lf 25840603766799) (lf 990906280989769868) (lf 3227941) (lf 1157552658589745188)) (node (lf 10551816850933027127310) (lf 5973401685) (lf 139651063988278) (lf 1098969577939058700)) (node (lf 1433647) (lf 1712289) (lf 9371846801737359360040) (lf 945866983428669476))) (node (node (lf 1188989885655154697) (lf 8486466154191170060422) (lf 13872528070709319761976) (lf 1071945231127920648)) (node (lf 7600842263877932630150) (lf 131405532717199) (lf 3506487) (lf 891806195512819754)) (node (lf 160531650773029) (lf 6107521051) (lf 7379481334988652527632) (lf 891802890870751252)) (node (lf 3288670225) (lf 1908967) (lf 9372026947921477763116) (lf 134154512810022))) (node (node (lf 7379454317793767399556) (lf 128107132035269) (lf 2105593) (lf 1071945231396356108)) (node (lf 14429708441) (lf 14027448465) (lf 3195211) (lf 1157533969039278148)) (node (lf 22542605918217) (lf 14832853149) (lf 9372026936926361485336) (lf 16376283156)) (node (lf 2039993) (lf 1621361843598065704) (lf 9372080992216517935150) (lf 2039993))) (node (node (lf 1207006483456327693) (lf 8634004080183119200394) (lf 3211535) (lf 93461307203604)) (node (lf 10671595675) (lf 134705007206597) (lf 3342697) (lf 141303620681838)) (node (lf 19998818347) (lf 17114587343) (lf 1144001175226859550) (lf 134154512711706)) (node (lf 1564857) (lf 200119438671948) (lf 9372026963314640552008) (lf 1564857))))) (node (node (node (node (lf 1138821) (lf 2105505) (lf 69826572574767) (lf 9372026965513663807564)) (node (lf 112711552835723) (lf 42336231399437) (lf 3457297) (lf 1157536165243994138)) (node (lf 14698111115) (lf 188022797303895) (lf 3342703) (lf 6125057697579801018376)) (node (lf 1053937981860438154) (lf 1827033) (lf 9371873817837565493278) (lf 7453232293481722200100))) (node (node (lf 1171591) (lf 1630279) (lf 140753663492304) (lf 725157614459142152)) (node (lf 1216014782356914191) (lf 61028197556295) (lf 3227943) (lf 1157533967026012198)) (node (lf 14966579343) (lf 8120901657) (lf 6198808649475800924176) (lf 6051225688587089690638)) (node (lf 61027123585039) (lf 1925351) (lf 9372062974519473537064) (lf 1098971778707177510))) (node (node (lf 110512261111943) (lf 57729796874311) (lf 1040509) (lf 738678858970333196)) (node (lf 82209907429036952849072140) (lf 8781650092566125297806) (lf 3178821) (lf 115460130742314)) (node (lf 15369347237) (lf 999920078253867210) (lf 9371729694952907980816) (lf 909818389160312852)) (node (lf 2007205) (lf 16040911015) (lf 8855337970971087274030) (lf 945866983831322666))) (node (node (lf 10403045515) (lf 8560262142083443753096) (lf 3416479) (lf 1157516373229092878)) (node (lf 14362591366) (lf 117661972979906) (lf 3391829) (lf 141301338652742)) (node (lf 92919941079177) (lf 6376087583) (lf 1144000075715231772) (lf 8560027925209495666714)) (node (lf 12752076954) (lf 9150666052579048063144) (lf 1144030862041055286) (lf 12752076954)))) (node (node (node (lf 106661890015364) (lf 1663171) (lf 140203907735787) (lf 9298140911126400680014)) (node (lf 112711552966797) (lf 114912724082885) (lf 3375389) (lf 141301338292250)) (node (lf 85837127663781805736230924) (lf 14967038163) (lf 3424633) (lf 1098969577670623240)) (node (lf 3020201997) (lf 1810641) (lf 8855220874082240544808) (lf 1098969579549671460))) (node (node (lf 1630343) (lf 127007486189767) (lf 17047683302) (lf 882794046778015752)) (node (lf 113811198713999) (lf 61028197523471) (lf 3457321) (lf 1157552658723962918)) (node (lf 270361) (lf 14564368585) (lf 7379409277394614468624) (lf 1098968478561632270)) (node (lf 855780147877691534) (lf 16443580645) (lf 1144008871808253996) (lf 945864784539598886))) (node (node (lf 92919001391241) (lf 57729259970569) (lf 17181941980) (lf 1157518572118163468)) (node (lf 114908697059465) (lf 5436465169) (lf 3342661) (lf 1157552658992398378)) (node (lf 161631296618535) (lf 999919527894007962) (lf 7600977371862391160848) (lf 115461874810900)) (node (lf 3825655833) (lf 1908841) (lf 8043708253324154880046) (lf 134154513055812))) (node (node (lf 13624369291) (lf 181425459019851) (lf 3383707) (lf 1157533965415399438)) (node (lf 12416393353) (lf 48933972254741) (lf 3408225) (lf 141301338685514)) (node (lf 1044936279962468516) (lf 14967070935) (lf 783713200205316126) (lf 945849390571274266)) (node (lf 4228243487) (lf 16040943819) (lf 1144050653250650166) (lf 4228243487)))) (node (node (node (lf 11074117765) (lf 178126521434181) (lf 8855513644349823500462) (lf 9372026969911710318676)) (node (lf 7527046286980976582794) (lf 121509793800333) (lf 3490079) (lf 765702099425329185)) (node (lf 120957017759884) (lf 1761491) (lf 3187075) (lf 115458116321292)) (node (lf 11611226276) (lf 2105561) (lf 1080956277062287400) (lf 945863684893736996))) (node (node (lf 40133852274697) (lf 127007486173319) (lf 2039929) (lf 115459526557704)) (node (lf 113811198828687) (lf 131405532717255) (lf 3309867) (lf 882798990016725025)) (node (lf 1319065) (lf 1794139) (lf 6420241635954756255760) (lf 747687700647411732)) (node (lf 1071961176664227982) (lf 16443547813) (lf 8043708252224643252268) (lf 8781559997477323096102))) (node (node (lf 6198790635083801870468) (lf 110514274869385) (lf 1056889) (lf 1157536164304470028)) (node (lf 221205) (lf 14027448525) (lf 3293511) (lf 134151827439649)) (node (lf 126455112851590) (lf 8389369885) (lf 9372026932528314974224) (lf 115462277513236)) (node (lf 8120639513) (lf 66527500509225) (lf 9371873826633658515502) (lf 134156392218734))) (node (node (lf 42333143965709) (lf 120410282221707) (lf 3178765) (lf 1157552657113350158)) (node (lf 1269787) (lf 121510330785989) (lf 3178857) (lf 1071984265468428392)) (node (lf 163830319906859) (lf 14967038159) (lf 8855220868584682405918) (lf 945866982757580826)) (node (lf 12819226783) (lf 8389533741) (lf 9371864833728054919240) (lf 12819226783)))) (node (node (node (lf 9597689991) (lf 8412670172896167502018) (lf 1974385) (lf 9372081028500401651824)) (node (lf 43432789811215) (lf 990906280989720716) (lf 3309861) (lf 1157555957124677668)) (node (lf 10551960982613844549658) (lf 8120901719) (lf 1144026468625399884) (lf 945849389631750156)) (node (lf 25841409253391) (lf 9445732885817342951584) (lf 9371864816135868874792) (lf 1044950573277577252))) (node (node (lf 1188989886728896521) (lf 8486466157489704943750) (lf 16712114409) (lf 1157555955245629448)) (node (lf 7600842271574514024582) (lf 131406606491791) (lf 3522871) (lf 1157533967294447658)) (node (lf 19596116005) (lf 121510733439179) (lf 7527055287578597376016) (lf 115459727065108)) (node (lf 7583703081) (lf 15638257863) (lf 9372080991117006307372) (lf 1099005863568146470))) (node (node (lf 9597722763) (lf 128107668906181) (lf 2105585) (lf 1157555955514064908)) (node (lf 14429659271) (lf 14027432137) (lf 3244363) (lf 1044942876494856260)) (node (lf 57727112241189) (lf 14832804045) (lf 6346391615862070296604) (lf 134156391399444)) (node (lf 16711622809) (lf 128108608430249) (lf 1080973869248479286) (lf 16711622809))) (node (node (lf 1207006484530069517) (lf 8634058123378647646346) (lf 3244303) (lf 14094180372)) (node (lf 120407194837147) (lf 990910679573217476) (lf 3195245) (lf 738665108095533064)) (node (lf 11745468587) (lf 14966972575) (lf 7600959365160463040542) (lf 1099005862762840090)) (node (lf 1564833) (lf 200118633070636) (lf 9372062992111659581512) (lf 1564833))))) (node (node (node (node (lf 1138823) (lf 140750240546976) (lf 69826438094895) (lf 9372062994310682837068)) (node (lf 95117487743109) (lf 5167996941) (lf 3522833) (lf 115459055951898)) (node (lf 981871590655615114) (lf 14564384979) (lf 3441009) (lf 945846090828382216)) (node (lf 1417261) (lf 1827025) (lf 9372026940224896368670) (lf 945847192219074596))) (node (node (lf 11208351879) (lf 179225630408775) (lf 16712114405) (lf 1157503178686709768)) (node (lf 1216014783430656015) (lf 43435743043599) (lf 3309863) (lf 1157536166049300518)) (node (lf 8191210140627843104910) (lf 14564384981) (lf 6420169578360718196752) (lf 945840593672814606)) (node (lf 105015105904783) (lf 1892547) (lf 7527055302971760164908) (lf 945863685027954726))) (node (node (lf 84122371432581) (lf 57730333745223) (lf 8523849819) (lf 1157515273583230988)) (node (lf 82209907429036952849072136) (lf 8781650092566125265038) (lf 3195205) (lf 115460130480170)) (node (lf 1026915284316102788) (lf 999920078253867162) (lf 900799095143579664) (lf 115459861299220)) (node (lf 16443187365) (lf 1892551) (lf 9150485876150976970798) (lf 1044950573680230442))) (node (node (lf 11476787339) (lf 1663051) (lf 3449251) (lf 765690004797399054)) (node (lf 1253401) (lf 119860996235458) (lf 3424599) (lf 1044943976006484038)) (node (lf 128104447402149) (lf 6376054863) (lf 9371864809538799108124) (lf 1098968479366938650)) (node (lf 8389107741) (lf 8855486620552901755048) (lf 1144031961552699446) (lf 8389107741)))) (node (node (node (lf 9463472261) (lf 1728707) (lf 140203773485263) (lf 9371927887421373104206)) (node (lf 6346382602072256233604) (lf 114912724082829) (lf 3391773) (lf 1157552657918656538)) (node (lf 121506572230797) (lf 14967038163) (lf 3449251) (lf 945849389363314696)) (node (lf 90671650296583557193433100) (lf 2105565) (lf 9297942731852075089960) (lf 7453250307880231714852))) (node (node (lf 13356032135) (lf 113812943986823) (lf 17047683286) (lf 1157532865501102088)) (node (lf 96217938911371) (lf 114912858300615) (lf 3162411) (lf 1071947981584711718)) (node (lf 270353) (lf 16711885013) (lf 7526983229984559317008) (lf 945847190742679566)) (node (lf 1071961176664260774) (lf 15638241477) (lf 7527172396562072010796) (lf 8781541983078813581350))) (node (node (lf 110511187435657) (lf 114912455614661) (lf 17114718399) (lf 882794047046451212)) (node (lf 936836693155233932) (lf 5436448785) (lf 3162439) (lf 1071950177184858145)) (node (lf 161631833489447) (lf 6241820749) (lf 9371864802941729341456) (lf 1071964470836232212)) (node (lf 8120639543) (lf 66528037642313) (lf 8855364992568851546158) (lf 134154513072198))) (node (node (lf 13624500363) (lf 120410416455883) (lf 3178761) (lf 1157536164438687758)) (node (lf 14563877001) (lf 51132995510293) (lf 3440993) (lf 1157555959674814538)) (node (lf 1044936279962468488) (lf 14967070927) (lf 7379481342685233922078) (lf 8781415875692177211418)) (node (lf 1564847) (lf 16040943787) (lf 1144052852273938486) (lf 1564847)))) (node (node (node (lf 13221601413) (lf 178126521466949) (lf 9372026984762365821102) (lf 9372026971011221946454)) (node (lf 7527046286980976582788) (lf 990906280989769924) (lf 3178789) (lf 1157518573728776228)) (node (lf 1302559) (lf 1827031) (lf 3219847) (lf 945840593538596876)) (node (lf 11611226252) (lf 1777825) (lf 1116985074618122280) (lf 7453376408669798318116))) (node (node (lf 40134926016521) (lf 7896134315035445444742) (lf 1693423836756377656) (lf 1044923633363648520)) (node (lf 6420178585566483398790) (lf 113813078204559) (lf 3326251) (lf 1157532867782803498)) (node (lf 1319057) (lf 6241869899) (lf 7600833256674315042832) (lf 765702099425329172)) (node (lf 3288719377) (lf 15369543845) (lf 8855364991469339918380) (lf 1098989370893484070))) (node (node (lf 7379454313395251101828) (lf 114912455614601) (lf 2105599) (lf 115459526590476)) (node (lf 5704491029) (lf 14027448521) (lf 3342663) (lf 141303620124714)) (node (lf 126455515504774) (lf 14832853205) (lf 1143997876691976216) (lf 127557442535444)) (node (lf 1515689) (lf 1621361844068098088) (lf 9150666020136072118318) (lf 1515689))) (node (node (lf 42334217707533) (lf 129207314800843) (lf 3326221) (lf 1157555955648282638)) (node (lf 2080612379) (lf 134704470319301) (lf 3211625) (lf 1157555961688080488)) (node (lf 163830319906859) (lf 17114587351) (lf 9371729702649489375262) (lf 1044950572606488602)) (node (lf 17114325151) (lf 7583932461) (lf 8855365006862502707272) (lf 17114325151)))) (node (node (node (lf 1122439) (lf 8412634141899923931268) (lf 7584211049) (lf 141296371245064)) (node (lf 43433863553039) (lf 1695823) (lf 3326245) (lf 765703198936973345)) (node (lf 10671579279) (lf 5973401625) (lf 1144046259834699888) (lf 134154512597004)) (node (lf 61026049810471) (lf 1892581) (lf 8855419032465845207080) (lf 1071972171041849380))) (node (node (lf 1188989886728962057) (lf 1646665) (lf 16712016089) (lf 141303619846152)) (node (lf 1187857) (lf 8781650092566125297862) (lf 3350935) (lf 909820588183601185)) (node (lf 19596148773) (lf 122610245066955) (lf 7600842263873569800208) (lf 1044925280483049492)) (node (lf 7583703057) (lf 15638257831) (lf 900815587817996334) (lf 1099009162103078950))) (node (node (lf 10403029131) (lf 8560262142083443769540) (lf 3187075) (lf 141303619878924)) (node (lf 10604445830) (lf 16174948557) (lf 3293515) (lf 1157552660737228868)) (node (lf 57727112241161) (lf 14832803997) (lf 7600770212876601507868) (lf 6125057707475405668378)) (node (lf 1564843) (lf 136904835899593) (lf 1117002666804314166) (lf 1564843))) (node (node (lf 1207006484530167821) (lf 8634058124478159274122) (lf 3293455) (lf 141302814277652)) (node (lf 10671579275) (lf 1098999269854716114) (lf 3244397) (lf 115457847885832)) (node (lf 96218878664843) (lf 17114587295) (lf 7600977379558972555294) (lf 6272640672762163413028)) (node (lf 2105535) (lf 200119438377004) (lf 8855365009061525962828) (lf 2105535))))) (node (node (node (node (lf 1597575) (lf 1614019) (lf 1648379043718479918) (lf 9372081008709192351820)) (node (lf 112711552868493) (lf 5167947789) (lf 3408153) (lf 115459526705178)) (node (lf 15944730714125) (lf 14564384979) (lf 3252619) (lf 1098968478158979080)) (node (lf 3020251173) (lf 2105567) (lf 7600842277067709333544) (lf 8560036937906308562980))) (node (node (lf 13355835527) (lf 179226167279687) (lf 16712114389) (lf 765686706262515720)) (node (lf 1216014783430770703) (lf 61028197556239) (lf 3326247) (lf 115459862306854)) (node (lf 270367) (lf 14564384969) (lf 7600761199080276983824) (lf 6125057700878335901710)) (node (lf 131403384971407) (lf 1925315) (lf 7600842279266732589100) (lf 1098986072358551590))) (node (node (lf 92919001325701) (lf 57729259986953) (lf 1040475) (lf 1157516373094875148)) (node (lf 82209907429036952849055752) (lf 8781650092016033906830) (lf 3227973) (lf 1044928579017981985)) (node (lf 1368103) (lf 999920078253801626) (lf 1143993478645465104) (lf 134151558971412)) (node (lf 16376070308) (lf 1892519) (lf 8855355985369596788782) (lf 1071972171444502570))) (node (node (lf 13624270987) (lf 181424653697099) (lf 3482023) (lf 1157518572252381198)) (node (lf 10330573028833030774804) (lf 119861130453186) (lf 3539287) (lf 1157552660871446598)) (node (lf 128104447385737) (lf 6376054815) (lf 8043708243428550230044) (lf 945847191547985946)) (node (lf 4228309039) (lf 9150666052579047833768) (lf 1117024657037197366) (lf 4228309039)))) (node (node (node (lf 11074084997) (lf 1613893) (lf 9372026984762366017742) (lf 9298239990318203011150)) (node (lf 7526974222789667537028) (lf 112713566560397) (lf 3359007) (lf 1157555956453589018)) (node (lf 120957017759898) (lf 14430134471) (lf 3473785) (lf 134154512564232)) (node (lf 95119232770189) (lf 1810593) (lf 9371729708147047514152) (lf 945849391242362916))) (node (node (lf 1122313) (lf 118210990497927) (lf 16644882646) (lf 891801246032773128)) (node (lf 113810124955787) (lf 114912858300559) (lf 3195179) (lf 1157555957258895398)) (node (lf 1319071) (lf 14564368537) (lf 8043492064049366286352) (lf 945849389765967886)) (node (lf 1071952929991475342) (lf 15638241445) (lf 7600977387255553949740) (lf 1098987171870195750))) (node (node (lf 110512261177481) (lf 119310502125765) (lf 1153061708313116862) (lf 1157532865769537548)) (node (lf 936836693155233928) (lf 5436416017) (lf 3211591) (lf 1071950180607967274)) (node (lf 96218610196615) (lf 8389369941) (lf 8043708236831480463376) (lf 115462009045012)) (node (lf 3825541145) (lf 66528037642281) (lf 9150512897748741242926) (lf 134154513104970))) (node (node (lf 1155085) (lf 113813212455051) (lf 3211529) (lf 115459526606862)) (node (lf 119309428007049) (lf 12544200349672429617172) (lf 3473761) (lf 141302815146088)) (node (lf 1044936279962452104) (lf 17114587355) (lf 7600842271570151194654) (lf 945863684222648346)) (node (lf 1564831) (lf 15772246187) (lf 8855355999663247949896) (lf 1564831)))) (node (node (node (lf 13221798021) (lf 117111747322053) (lf 9372026984762097385646) (lf 9372026973210245202010)) (node (lf 1171471) (lf 8117504253868195217548) (lf 3195173) (lf 1157533966891794468)) (node (lf 52228882915343) (lf 1761479) (lf 927848737299611694) (lf 945846091096817676)) (node (lf 11611177100) (lf 2105553) (lf 1144006672784998440) (lf 945864784405381156))) (node (node (lf 40134926082057) (lf 8486430125394151096454) (lf 13872528070709319761976) (lf 1157552656710696968)) (node (lf 7600770206283894702214) (lf 122609439694991) (lf 3391789) (lf 891806189405683745)) (node (lf 1351717) (lf 6376087627) (lf 783705503623921680) (lf 882795691481792532)) (node (lf 3288702993) (lf 16040927463) (lf 9371873825534146887724) (lf 1071972171176067110))) (node (node (lf 7379454317793767399558) (lf 128106595147913) (lf 2105597) (lf 1157552656979132428)) (node (lf 46731190542357) (lf 16174948559) (lf 3162443) (lf 891820489163980868)) (node (lf 1384489) (lf 14832853197) (lf 9371864807339775852568) (lf 130855977467924)) (node (lf 1515673) (lf 1621357445551554600) (lf 9372026949020989390894) (lf 1515673))) (node (node (lf 42334217805837) (lf 8043708269824413548682) (lf 3162383) (lf 141303619895310)) (node (lf 50029859676187) (lf 134704738771141) (lf 3309929) (lf 141303620632680)) (node (lf 19998801963) (lf 14967038111) (lf 900806791724974110) (lf 1071972170370760730)) (node (lf 96718788214909369626001440) (lf 8389238829) (lf 9371873840927309676616) (lf 96718788214909369626001440)))) (node (node (node (lf 11208302727) (lf 8412670170696942895236) (lf 111225898279995991730552880) (lf 725156514947497992)) (node (lf 43433863667727) (lf 44535523139655) (lf 3162407) (lf 765703206922960934)) (node (lf 122606218076303) (lf 8120901717) (lf 6420151563962208682000) (lf 738668406630416398)) (node (lf 61026049810447) (lf 1925349) (lf 9298239969427482083368) (lf 134154512793636))) (node (node (lf 92918464454791) (lf 57729259987013) (lf 16712016057) (lf 1157503178955145228)) (node (lf 9346855575561) (lf 8191291231262545068174) (lf 3408193) (lf 1157536166317735978)) (node (lf 11611218085) (lf 122610245066907) (lf 8043564121643404345360) (lf 1071946878649925652)) (node (lf 1515685) (lf 1958119) (lf 927837185984872494) (lf 945863685296390186))) (node (node (lf 11476770955) (lf 7969930299079227113608) (lf 3252619) (lf 1157509776159227918)) (node (lf 14362591384) (lf 14027432081) (lf 3342667) (lf 1157536168196784198)) (node (lf 57727112224777) (lf 14832738461) (lf 7527055294175667142684) (lf 7305649328194964455450)) (node (lf 1564827) (lf 128108474212521) (lf 1144024264971190326) (lf 1564827))) (node (node (lf 95117487743115) (lf 1679437) (lf 3408145) (lf 765696601867165722)) (node (lf 120407194820747) (lf 1098999269854716100) (lf 3211631) (lf 945840593270161416)) (node (lf 15772000427) (lf 106390194915959185433296928) (lf 8043708244528061857822) (lf 7231871364596804927524)) (node (lf 1515681) (lf 1957999) (lf 9298086866831360507980) (lf 1515681))))))
set_option maxRecDepth 524288 in
private def p13897 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5840d183e9032e115428d820102de05ac00f800d0015058622a84570c0e116c30185790386050c0b0818f08b21154302845b0c06165c2cd83cf0dee05941f183b70a8d125602e810e82c3116422a860508b6180c0b083cf0b2e166a021c3970726080402188288347115422d860308ae15e430341618b2e158c22d83af08b20f8c1db84550c0a166c0e883e702ca04dc22a84570c0e0e3410181130aca07940948393040212ac2a68161005e12520b0c45b08aa180c16881bb08a207f40b084a908ca12042608505018a07dc20f8097034606cc2ec44ab88b6115430181bb08b21814228839704060344017804d02c2155c255832308ce143c21c459788aa115c303845b0c0604fc2bcc3f30b6105961d7845b08b20ef40b283e28ac7070c37b45558a9a125601884948a8f1be436a845503fa06b4358819d0b9114662e4809d0c0112560788556804b00940674141892a05040068196892b0e5c101800b07d204fc02a807f019a01940ca43e9832e017c0c943e787d20e741f343218c6218b411f863682cf08040b5816d001e1f9a08bc1670289022e41d800a809f115422d85e908ae17b422c85eb009e177c1e683f10bc20fcc2d583210a320e4c1018201092a01bc043808b0106151c2b1811703a6155224ac45508b617a422b85ed07e217841f985ab0a320e5c1c9838d040608040cb8195053201b424a85558aaa206c0784495826e115422d85e908b217ac02785df079a0c8422881d30872143c09f84670b2e12ac0dd803702c1013e22a845b0bd2115c2f6804f10950d3e18880e0809f115422d85e9069e165c027802f08ae17b41c9820304020fcc42085aa869f013c017845508b617a422b85ed072e0e4c1c683f3107e16ac24a8547069e0a5414d826304be0184037808901160f2c2b1811708aa11642f5851906361794117800a822f115c22a85ed03ca0d4c22d85e905a206f409684590bd6114410184390a12142c2318465091a1204276810901860dfc0798117012e20c42bc434f88aa116c2f484570bda0fcc2d5883f009e00bc22c85eb08a20e4c1c682030402083c10b85e3063e0d3c31e83cb0872142423184e305de03c42aa80d7108518f622b84550bda116c2f4804f005e0fcc2d582011059013e22a84590bd6116c2f484570bda080431e83cb079e165c027816f07e604fc2d5404f88aa116c2f484590bd618f41e78597009e151c028855510a621444238848909b01ac005484988ae11542f6845b0bd20fcc2d5813f032d211e22a845b0bd20b4422c85eb064604ac03780c709021194244c48901d118f622a84590bd6116c2f484570bda14641cb838d07e60fc42d585e1107e18f442682950536018403780870116151c2b1812d037a0d4c0f2884708fe118c24681090216212419185551036213a41fc45508b217ac1c982030402074c429883e8c7b116422b885b0c6e18f41d5842890b7115422c85eb0bc60c7c22b85ed08a210e428784670956142c232848108b617a41f885e107e616ac4288847032e04dc0b0813f0b2d211e03780870a8e04b44234859844e215e109885589861332429c1d103a6165c028855490a306ec0de8597009e151a427c39304060804078484d88aa116c2f484570bda085c425c3f10bc12126079845508b217ac22d85e908ae17b42288397071a080c08785630872041c28583f307e211942d585e109020a6c0438547037a211e16880c6908b0ce437548438ac6022c0894841892a151c018883f81e2155224ac3970406021c0684215907e085222ec45d092a04f241fc4cb093a04f2401c803029920f624d84c989d2132220bc0630fd9105620b83a3082920ee1c98203040200740784839823a041241bc05d001520d61cb8393002a0034131446d8a2611b2419c063001503f60f780fd02490d86229831b06c20dfa11dc209047520ae1c38455105520c60fe8387024920be19582fc849f081c16a836d0af6093c1cd826d06560882327c14f02d11936326864f0409108e22d84228af70d541ab8220849f0b54127839a8adb15ec04e809b0ad915ee2bd80990b81087e103821e905b04fc0b7424f849e0afa116c209045a002a415c2bf058a0fac208482982da00b41304645875a087a321c6450c8608120c8c13f03211a7e34f86a10409209e13387fb8ff605da412c47b09a1208e1f68821877e0ea240fc4a308f7141c23d481d84160fbc13e45d988b6115c22a85d90bae0fc42e4481b872e0e3400e800b0022003414d44d390220892258c4e909a5117e22f84b09033066c0bc4817829604ec401c7ff093d12d602d880288c3118425a4815896a084423084ca902709ac3fd81788fe71fcc11244a788c2129a23cc51508f1204626984e90949179e22d845907a20f4c2f3480f80221f9a26dc50709b51276230849c901b082c00a828f0441202e3ff84ac90130074005480782b604ea402c23f0449200e00a800a90030bd421447ff8a261252239c51308e51ff6064801b00b602e23fdc4b309bb13a426e47f985461fde13587f584521fce3ef84d88987144c26147f182ae052a3f7c05b0fdb008c00547eb801a0e9c3f4c05b0fcf006c00547e580b6002a3f1c28104291f863eb81788fbf145426744b1896205da3eec50709611f6e30684030c111f6618882e68faf12bc250c51509411f5622c84550859) (ReplayFast.packedGroup 6 0x116c1cb8203006a03442a9803108c6138424684570c3607941a98129071a0e1c024820f042e009403982cd02120a240798265068e11a2024c393071a010e0e182fe8063115c22a845b0c3604a401a84590c3211441cb83930406121c28480430ab20c8c0e980e901ce00bc06b80d10c26154c01880330b4217e4025813f0b7201340248262809b085c1fb802480971144100816f00930f2c21c40438a1200d422a845908b6186422883970406013430a831b0086154c0688049009616840e884368087115422c845b0c32013430a808b0086074406285a08087115422d804d0c2a12fc094845708aa116c30d81e508a2142422c86190636022c0fb84eb0726080c10080f1018a013c0218438809f20ec1018201072603c405e845508b6147402a800b08aa116422d86190636115c30d8353025200d42288397070e013c2c2836703d60dfc2eb82cd059612ac3088273016209bc12982be809f116c22a83870406013c0f385d7015a03f2062c20304020e4c078802f1076115422c845b0c320c6c275847f08ae186c1a981290a3a114402880470bf20b3c1bf8361018a0d9c30b80970b0a20c407f800a811700d422d84550a3a0e4c1018201037206dc0da85a10b72175c0c8817d01e2011c045404d88aa116c25f84570c36079409484590c32114406c80db0b0a013c0e681e903ee115422d8491025200d422c8619072e0e4c101820101e201340a785530096033402483e7012e19f432b81070231053e01a845b08aa14740dc81b7036a16842dc85d7008e06440be800a809b116c22a804d00a2154c0dc85a08093012c02682d08087012402382d0806b115422d838d040600d4021851d00160174087856900c2053c2c2806f06c5054622c84571001053e063804308aa116c28e800b006b004c10081c70386010c22c832108ae0e4c1c68201001a00540a7816f075610a401a834f05f5053e00a800d0642116c22c83970726021441a825f07760eac1f140c78406016c0dd40c380ba078a060c3ad07c1024622d845503fa025c0cd81ab0bad010e0218023072e080c00e80ce80870074060845508b6154c1908559072e080401580430bf200cc16780230122031c0b68161029e054441580c2818f116c22c845504020edc1f0839f075e193c20840918c4a18c422d8455072e0e1c162863b05561842021c02308b603040158393072e097c02183db000a00041c3820103fa107c06182bf10560a3c0a781ab0122063c0b440c38182115422d855308b218641908559064604ac03784570c36114430880c70bae105404e81b50cea19ac06182a90546120c3368467051e13bc012835106fd031e22d845503fa053c0d581b307da103a060c45508b6154c002800106421564095806f0b4200c40dc801d010a11ac2328481018e030416580970c2208b420f446b8062115422c845b0c32074c191812b091111a619c8616883f115422d83970406033c2a98393070e0b2c16782cd0c2217e401282bf051e097a190c83b06410ef623484ba86430ef4037845b08aa1474101800b00b601740308321106215a42c2836386c6013a1f8c19f0d5d0d8e22b845508b6186c0f2835302520e341c381e9083e0424245846b091e046c1b183f0883f115422d838d070e03dc1f8c3470c2d0ef61c98203040200340784321871a080c24a427388b611541cb838d04060a5c139806700d609bc30b80cd022220c430885530ad2161404d80f70cbd042e0f2810a82c3058419086d9048e1b72168c45b08aa0b441e683bc85a3116c22a82d10bf106ee02e883082c30c841258160807f116c22b8455007e06ec30d41bd832e00fc0de43e980da06521efc06100150ef61e985a085a30f3c2cc41bd88ae115422d861b032e06ee1fa85ba807f116c22a803e82c30904373408588b611641f384550c3215642d085f907a600dc31b403f87e20fdc2dc403588b611641cb8393040205a412f83bd07c100961ef84ab00de00d41e5816108b21154302845b0c0611441cb8387040200fc41d855702560c8c21c850b08ca12042828085004a15340de82d1018e030c20f802f012e0ffc0b4802d029e0b1428c408582c2116401a845708b61154301859b037618141e583df08a200fc41d8557064610e42858465098204ac30383f30b62064c1c68203009e05ec0f085c9021e079c2b281e503ed00fe0b0845508b6180c22b860707e616c41f480850a36002a012c3970406080401f802502d10f7e22c84550c0a073402741a38052002a0bfc21102cb20f409d408582c2115422b860708b6180c2548165006a0f2c22c84550c0a115c303845b0c0611441c98203040201bc006861d01e20fcc2ab85b10646074c04284390a9a14440de82d1018e11a4242416588aa115c303845b0c0612ac0b2845504060804017839301e2155c01a81610346166c0b483bd08ae181c22d8603006617cc1ef83f30b6205840c984550a3605fc1d444ab82c2115422b860708b6180c254c1970af1068e0178455072e0e4c1018201034603442aa41a388aa00bc22b860708b6180c1c98203040203c42ab803102cb15340428578806b058422c84550c0a116c30181a3032e05942cd83cf095220d400680850be618dc01a854c8953116422a860508b6180c0b2859b079e058434c81a307d2146c00580290d56056400e863682cb)) (q (ReplayFast.packedGroup 6 0x3da061c02301e502b61df80ad0cce07f41e381ad03fa030a062c45b08ae0524201859f088a1672061c0c503c502b61e380ac8063116422a803105a2030c1e885fa815b0efc05680db03fa06b40624103879e0f442e2407f8dce08a42678515095e01fc0b940ff88ae11542c7858d088a162207bc5d50b160f4c2e140db8cea198c0ce83b90ce61f8406d814a818b009408e8023018a012a079c11d01c503a622d845901d2179c2ed83cf0bb903a622d84590b2616541e6859081cf004440440db804a0e940ad815d0cc2189406bc00f101103161d280250016080c1c9820101ba011407840c388b2115416885a28183008c08e80ba817b145427f4081804a0e941cb839304ba203c130407f830a0e740c481870cae1a6402cc013028901260068808806b0e941ce80150439009601a809703fa009402c81b10182012422d8397071a020402e806b0ca602f4376819f00fe0a642ec81890b5210042d34059806a025c01281fd01ae0162060c035012e0094024845708aa07f413280c100b206c4040805d01ce01fc06d80c3018a067c2e985d1088a172a061c455018616da073c1030101030e1cb8265071a0a6422d85af0b6a169c20180c281b7020402e839704ca0e3414c8035012e07f401280590362012415380db018603140cd85a481b70a9c15286af07921ba206bc06b03c503060128265017a018c05640bd872e0e1c02c82c2806b030401a8025017a19b2063c23f042100d60608034818b062432d40c3850a196a060c063010100d6012804900fe099402c81fd036219d40618265072e0e3401a82990c7e06740c482850b4901fe03f805d01030094056407f804a0652034c53b0a96027c2964035872e0e3414c83870c7e19b433183c307920a1416186750cd60a8c0404025877e01b41c68069070e0d1c10180651062017c0888397019a07f416180250d0619b43768035078e06ca01ac45b08aa00d41e386a50342150429e84010a8500d622d8455006a026c04e8573080215d2012c06d071a01a41c3834704060194418805f072e03340fe802500fe0a9c152868f0dd20ce41e481b3018214bc04f853e8183026c04e857080ff19d415183c50cd50096036838700ca0e5c161838d00d20d1c101883100be044406680250d1e196c33a83390ace153c2bf8071013216cc0bd85ca804b01b41c68069070e0d1c0124035806a02642b080f70b9500d622d84550b061604201856e804b017c036806900fe0ce43458025006a1a42012c3390c82115c1cb838d052e1a041418025088a17fa03fc45b08aa182430684030302172a024c3bf00fe031400180bd0da2065432583a5073a0e5c1c683870d7e0a64142821d0092020411582bc8103009422d8457010217f2024c6d101820a8c36580490d75020620085af07e617fa03fc397070e07f4030805b0d7e199c02c86d1058606c4153807f083a0ee4365407f818e116c22b85cd0b02183c04c8551010201fc2fe83f70b6901661d18397070e0162062c3a3072e0e1c062806100b6035c02cc05907820afa06bc0c500b6199c03086bf07721b2c35a845b08aa0e5c1c9838703fa1b4416181b1054e0f1435d825d047e17042fb84030be903161dc86b5072e0e3432580bd0d7e0a5c1418195078a1b2c35a845b08ae0e5c1c986bb04ba08fc2f885ad07e617ba060c45b004a07f4368841d0546101435d85c7079206b205ec06b015902c62b68548815b07f40f1405988b611540fe8415081e0f0c0d5405780b2000402b409183de0372045c2db06ae0e6a042c1310225015607180df003a075c078404d87020e1414c404b804602d2024c45b08b20eec12880c080830a3c030808e807f0eac1dc83a8806b0ec40a8403384121f62018c45b08aa0e3410180350062044c2b44031808200fc0188463006a116c22a851d072e0e3410081fd032e0a6c14c85b90092190c0c3864b00da206c02580330c26085c2fc404988aa116c01a803f032e16e41c6839700820a6428e820300e206240c585530d2a0344036881a808300fc01a81bd004900fe0268049001e00c423184e308ae115422d861b06a600d428e84590c320e5c1c6803f05360a641078217076a184c18f82ef01ae1564028881b07d2051201fc049009a0094007845508b600d428e8397040600fc0ca805500e6154c066804100ca002a02ac03503861972026c04d010a0124007803508b6115428e84590c320e5c10182d107ce195c00e810700aa1a3441980cc810b012400781370062118c25b845508b600d428e813f02c616e4045801b007e12ac042800a8117115c22a845b0c36079401a8397040603342a98071036e191c0c6863f02e20242042c035072e0e340338298809b01241cb8203006a115422d84570c360d4c094803108c61234085804d0aa6033400d851d0282115422d80490036003c01a851d072e0e3401f84ab0532013e033800a809b116c22a80bd00e216e4007813f00aa20ec02c404988b6115401884630096184c024845508b6080c100839301e20e5c01a80d10aa617e40428033027e01c42dc404b88aa116c1cb8203006a03442a984e3091a115c30d83530252116430c838d063e012c08582ef00e6083c14d84aa8097116c22a83930406080406b804a8067115422d8397040600d40688553072608043108033009703c42ac404988aa) (q (ReplayFast.packedGroup 6 0xe8c1ce828b03220b540c6448b86de0502244c06102a111c618980e888130ae423842e585ca1022243c2f502cd0a561cc838f0416081c14a41d1875610ec1f041b5836a0744181448581a61cea241c1d7065e03c2220c3ed0825109e1f7844085f30764213814e85ef0bdc17c839a890305bc16a823a88ff0544169816288fb0624142846688ef000c41c41a5834a081211bc015046d11d6147816088430b4c06780e90842059a0d1c2f1034511c61f5816288df00343f44279877209e2049c13502620e641c782950126064c09a81310026023a235c023016d11a61cc838f04f20a6a233c7fb04d111963ff813a88c7000421c42d9849608fc31740ab85b202aa22dc1d502a51166155880483df0074071412583de04941bec30d06e203a201ac28f006907d6195832502dd063e1f582b9031903360fa837d024901660c783f500b102ae05580cc86cf0e0414d4217802e0ed410b815106ce0cac1b6835505aa0e6a012c36b0049115e141821080b3016410244558332060a229c3ed03050d7e1af808488a306e42628212889f0d74042444b88e611da222c24b042101660ea805886ef0ddc0924443862e0382220c06d0319074e0e984ca864f09041084025864e0092083c479020d10e6097813301b90e5e1e28396886f089425884f6886b007441b4421864a107e1b9839a881f00043ef81b9044e00f418080e501c1101614082668807016c064800d021e023a200c3b705510fe6189817a832f0fbc0cb818286630cc40ed80f0872f00ac1cb43f78662053a1fac05f03da060a067c35706b6059a045c0cf011d0096012808a849f0094127439b804a0e6a102c025040903ce079822487e709fc14e818c83d707ac25c42e385c604f2012c459004a115421543f182ca084a1f4c189104d0f9e0ae814a8227018c089429983120a621f2c1bd07f50d3e00d834e87c70184147818c87b70ed41d881c687270a941c9402d805a05ba02cc18f00b10f4e0ad814a87a3130c25643cf894e13e214cc29904cd0f360d0814a878706740a5422d845a05da1e0c11d01690e5e18b823a87271fcc133438d83a61352056c23f01590e1e42a8224815b02b4112437f86aa0d1a1b3c01703210d8e0f9812486c308f41f241e583ca137a1a9c32901e10d46174817a869f083441943238d161a1c102414582ea06143f8814485bb0b742114321848e089218fc2a504cd0c6e125810885f7135c26187e285df004c3f2407b831201ea14cc29909bd0b9e1ce816885cb1184281409585d2059a049c0950006024a101c2a504050b8e22f849885a3034c39e420384060892167c0d30e6d0b36180822685970edc1d442c7864e05ea161c2f502f50b0620e83d685530eac1d4429988c205d214bc15902710a4e0cf817485130a8c114427d866609aa13dc3b704f3081c1d683a884ef061c0bb4273847e089a137c247044d098e133829d02d208f4084425d802e0ed40c2825d02ae051212ec27f07ea064411e83d684a30a943fa8266847304740254237852605f211ac241044d08b640581388443066420d8412843b081c005421b8892106c1fc4217876a05f2101c267047a09fc0c84201850a099a0fec2a5045100c6035803083ef114c21a41eb89e2124a0f2c4bd08e9074e25e847083a3143427241bd8a0e13f20ddc51509e906e628a846e836f144c27941b589da0dfa0d9c2070969046e093811a8083005402041b1840e15ea07ec12f01f9068e103864481a304d406840cf826a033a087c131021d0646103821c819b04d4066418d841609e20c0c45b084105f6103822082f708341714173840e086a0b7c209047105ae104823482d3082411b4167841a0b920b1c20b04f903c609980f082c3082c13b4151841609ea0a7c45908810496097812482831154227413f88ae112a08cc06d1039044e08e80b68223009c11d40c180c60302085c2c7070a0b02084c2810421041e26c826a820702240d140ff84d60ccc074c20d05cd036e42a822681af215c11240ad90aa0842040c3ef0101025e00688368103082c1d4407f89d211f2012c081004900c61a0827c804b0f141e38031077e0ee405681030faa0c0407f807f004a1a8c15586ae804b0e9401280970d761b9c3f0814b02ba056c31880d70d2d025e0188025074a0aac36886f50fc2052c0ae815b0c76035c34d407f8062040c04b81fd03660e1c1cb82c508b611642e685cf0b0e0f3c03f86ca815b00c404b81fd077e06cc1c38397058a00941c681e1068a207406d81070159036e07480db0dd102b61c3838d068a02b42e541078d52068437841038206066c0d086d082070fc435040ff804a0e94100816b01ae05b2079c7df095d03a615382ab0dbd036e15286ec80630f1c1e28030815b21143454031815a078401840c58452101c07b84d0806302b4079803101030c4c3ea40318dc60e1c1c68345077202041d2802502ce0efc06280db00621bc415186ea81b70e9401280230746080c1c98201103a09ec059881b01e20372018c397070e0af437784570062111c221860a818b116437886ef018a03fc08180da818b00c407480c50d5103de283850081e702b41cb838d070e07f433583bf036619d416281e10cbe03cc3ea8345073a116422b82e1085219da079c025074a0e8c22d845504fa19b415183390fb6172a06dc45b08b2) (ReplayFast.packedGroup 6 0xdc01240b1806e107a052c03709d5028601b842080b300dc02c409f806e0bda04cc0370349024e01b821680ab00dc02a408f806e093a046c0370735022e01b8204800b0a2c002800303190016126828b031a064400282e68113019c2044087810e0342038c0370022094c188816b02de0e74038821f0066033c16982f109d101ce186833f01d101c61ce822b0321013e008804e80d3003c087404380ce063a01bc12f09ea00dc0f080428097056409d404383fe07ec19180d30cf500de01b812f026204cc06e8005020a067a01bc135025e07ec256808f006e008c033804b011202da01bc12f09ea04cc097820f08c612b435384ad011e04cc097850501be0c5c06e81fb03560014021866f006e18a4317806904520a74049809e80d313443ee8818806f12b40478133072a04bc28280df062e03740fd81ab000a010c3378135073201a435c8651033602fc01b853904be09841dc807104f214ec13a819500e500de09a81fb035604cc28f8005008607fc11e808b006e02340b6853080d312b40478133025e01a428280df062e03740fd81ab000a010c33780990452089c14e82ab047a022c1238093011a1bca04cc133025e023c0fd84ad0356037c18b850501ba0014021813509aa129c32a80bf013208f40458247011a1b240cd814b006e147a04cc4d108f613342368135026202fc01c803b039e052405080a50a4a0da40f480f5023607ac0e44069895a023c09781330872110c28280690cdd024e1cc83eb077e06342098469084501a60fd81ab000a010c1ca83990126097c13083b904f201c41f58275032a050c03481030cb1024e0fd81ab0126022c0588191013209b41df814302060a543564143826a04bc0ba40b183fe0f6a04cc20b075209c40c8408d87720eb4038819081170014021820b01160b640588275011a0ea2049c135025e15142de80990aed02360ff803f075e071a045c09305b20f441dc8071032a01a2038c27108d1010e1058395026a04c41cc804101160234021825f032609b413881430cd2024c1d483b905b101a609a812f026201cc03483890b4a01c42af4389813202742be408f87120e3c04783428817137c1fcc4611031023e09784f4808704d4098808d0086023a10cc21902cd0a66052881f029508ce0ac814a813f188c155863881370bd41fc4077877e10ac20583e080eb0a140cd829880e704d4097823300e601d403b8529013e14ca03ac135025e04c4292809f0a4101ce097813100ea026c039855a846711ac039823288d704d4098853500ee149a1e8c1ff03f6187c32882410c990b661e882d90dad0f4616c86db048e18aa14ac19b0d9d08ce09781310ac202642ae420f8602037a0cfc1fb03c505d62df8537013615aa081c1ff03f6067c0d0869e81630e241cc8233077e0b12049c135025e02c2027c20b009d022615c81ac8107066c0a540438112020c14a88090326040c041820f052a02240c2827f072a0e3c0ba80930086059a049c20f012607ec1a081e282eb11ac00586c300561a9c33786330dc2066c19383d102e911ae1078093026a04bc28482b908d5142609a812f03f606b4025410381060a5408142d985b218d412086e4816315b40588539013e14aa058c135025e02c2221c02b0885013e00d804e89ff07c40f1435b86b60bf2197c35309fd0ca61a08166822f0ca4197817a821f0ebc08b40fb86b203ec087450780460382282c01d01b9140e105884c83cb09a40f280788a03056440b44ff8052037220fc491083d13f603683ef030513e61ab834689eb0fe418981ef0906037a279c3bf088113b6276834889e300a4277c1d701b913b61a28357084d11960ac846489d705ec00083b1004910861d1842102a1107e192841e804b087c0be802502cd13a61b6839a89cb0a3c0c844e38336067c3db4429875610a212bc3bb04ad122e1e2848a895b00a421c42dd8536058215ac39d034e0ae422082dd084d044615a811082af138c3ef84a1044a055c0a54361847e0d8425884c9095911760c2845c88ab0fac4104429887610a21b0c49b094a11520abc15706c1138e20d8406837b067c0bc4139837a04e2270c3750281133e3da83eb0f7913061ae808a828b06740a244bf867209a225ec39d062e10ba25dc3bd0a210bee17d840488ab056c22a44b98192023a25bc4b9075e12da25cc76307561d9225bc3b30ef512d61b281b4895f06240bb444988921e7c1d787d088930ecc1d5879a870f09041c3413d889204f2256c22507e6031a062c19f0556031222ac13908aa0f4a255c825014512a60ad82c0870f0e1c19343fb848208920dec1bd07f512661c0838b05790f961f284c682bf056c0af870882c7058c0c6836b06ae0d120a7c1d9029d02360988135011912560c6836d06890ff61c582c4827b04f41fe81bd837a126220fc16308fe107a17fc17b01d20d5417f43dd87ba10ba249c241042512461aa835b02a1123e120885888ab061422a44218842058a12bc02104ae05ba245c317005605ba171c18705c50e5e219842e85670acc1cb43f1848205641f8419780da065a10bc217031910d6006843483a30ee40e841a384b6068a23ac06108e90fde0c4817480630834018434b87de0d2a196c1f109150be619682f8805b0f2401641db83b60fda246c24b04250d2e036815086930d2c1c0834885ab)))) (q (q (ReplayFast.packedGroup 6 0x16189800481fb131427d80fc82470a0409182e9042902f605e815680df0bd403782c302e60dac27c427b82ce05ec19983010ff1043e151819d021e05e422382e484ef0a0418f416583c607e40e340c782b6059406340d184f20ee40688275887609d2068c12901a1076e18b81db015d09d621f81c684bf097c21841f183e200143b9425f86de0dfa002c0e902f6001427a41f186261dca068c42b03e2034427f424b8496097a126c051096d05d611f817481ef03dc07440518ec20c4c1e580e902f60be402841f7854606740c8411f823e02da0f4c1f7097607220c8c24709a60f9a0b7c3c7005100161be837e800709341568005000605ba0c6c1e9067a059a0b7c39f032105a6157816e80070004001818d074605a2139c38107060bf2089c023022509c6008834e8173008c05c425f883a097a118c2f102a50876008821c845f018400a800b046208bc1f1839f025909b6046849103d109a60ea81e484cf0bcc11b425f87ce0f3c09e402d80ce00b2050c06b0682028210fc287043d095e38b878f04ae062412a425987d6082c1544257850e1c5a12ac3e50421094e1f382210279054e19e8152849f1d2c11dc0d30edd08ae37f80d30df9087e40a83f682bf057c09d413d82ba0f5a082c3eb04f502fe05f8104824704f421440c1843e0d6c0c840bb80ce010c04482b906ae030405d81230689086e2658217893a201a107c3d908660b3421741eb80da05b20edc44303b612f201cc4d5007107960ee808a83a7052c098418f801a063a05dc023017507460ea812e83270cb427984fe831f082c1ef418189220cac0b7c2b7011905060f8814082d706041f041538676023207ec2810fc60844174823d01f901de1cf8076810f0fb4043413184161152096c01509c904a621783750855049e0c58296820f0dcc1ba841881ff02dc15d80fe81eb061c07a40ff8562023207ec4290436074207dc4df08c209da07bc313065a02c2076c3c7026102c6074817b00a210c41dc82f8815f00ac10483c503d60ea2051c1c1011501ee1008285017e135c239807a810f069c0328183010e02e2042c2ab079a068425180f7080d01e60018037876200da038c77f0f0e08fc3c04029805204c2028c42f085a0efc1964049867a0e141c080e906e60b72002c2ad0009011e217842b03e21382022c39d084a10ba01cc23f031e09ca016c2af0319009602486c102f6009411e80710d6600b4313812b025a0ba41074025804a1adc01586c100e21acc0168627009204ac096816f077605ec36382e9049612340e98038805b012401286b70d8204a4096802104ae1b1c0f780e1005a1a7403c816b00a200cc0078047008a1a4c0ad80fb0a4501e602486c1004a1adc010807903de0954019817b06e20d540464051804a1adc02486c1004207bc106837b001602bc07e402d80420f24016805102a501c601286b70d8202140108070810b0214360804902f5021602480250d6e00ac24180e080df0ec417a81730432087a024c0250d6e0c44360402580921af4360812d024e02140128665014608ac23c830109b203fa012c0250c4e01bc32486c1041a11ba042c0250c4e012435e806f0c921b0410682a508de1992012c6c1004a1acc095812d0109012601286b30d8204ac09680490c4e02161208039037211b426284cd03250126360806f0c920184106804880f30c1c07680e080df08ec360810701620b8403c866500de083409a835d010902c636080250d66059c3608129025a0ccc0584107804a1acc3608129025a03a419981070cfe02c61a086bd0506079203cc23b049e009435980790d7a1b040968127068201ac074830101620fac36682ab042d093e01286b300f21af412986c080f304a4096812705060a9403c844b014508ee33f810781a619e2012c107049e0044360823b0049041e083823b87621b4a083c1070c92093c00a80250d81041e31386c1020e08f4127817b060208ea083c06f0d820834096812704b21af412f82f30cf2034c33f810701d20c040428665054a12ac0fe4085810a04d2083c67901a619fc360812d024e0ccc17080c30cca0a94083425f8d8204a4096817304fe01e423984d702ce0ccc13442598d82093c129c67901a60ca433f424f8d820bd4369423b825604b4113838d007108ae0968127042f028c4128228820f041c051409380c2024a0d9c0230365084e0708331085d083e2288038840b030c1a980dc83ff034c3a441fb86e207ec1a2834900ce02cc1ab818c83f70dc41b141f5878a0c3c074817b047612041b6835503ea02320f5c3c5047610c41bc81f1081a05020f4c16702f60cec182808c81e70a4c15580f2839f0a1c19341a5854e0a0c133419f900604ea0c9c227031f0c041a8821282ff09040ac817e82eb0a041c941558962132411283f3042100ee0dc87df048e00ec112414b8682052c07440db847e036c063414b873e0d040358154813b052c01dc09d007505b607481558162059a0a4c0df024b049427a4143803a140a09cc7dd095d04d623b8416810f0b7c04341338e5a138c3d0413182aa116c097c1ed0115046e0c58285083a04e2049c3eb051e024a087c2a3033a204a052c2f50149041615581a10531040e08e80dc82030cac16340f583121c4206fc4f50626040407440d187da0502067c259032100de17a802582f6) (q (ReplayFast.packedGroup 6 0xc041cb405b87720292029c01b00a50036006805a8017002c38f800b0e52034c06f87228017052400580a10f2d002e0a4816f01ea1e1400f82230016099403f80c503c21e3c0c084dd01d901fe15283b1090a1d840f0878f03360604258807f09ba07f405382030602045400080e280171e64092800a827b10040054125876e096207ac1490f3d03b63c982770f3103a60ef808a8073132c01c4095850a0fa203dc2a500f501e6152820080e701cc0464031812a01e401840d18962034201fc03f0f8901e614e8078812b0d0404a849280f301e4262406b854a01aa01dc03b092d034615583fa806b0e8c01a40cf8e1e09043e5404f809e1cfa057c0d30ef1014e064800d00a502961c8843d04b605aa027c0a5004e0ffc00f8739009e037c052c3ff0112028605781728113007c3cb4083876208dc09f8428803f03dc00f4043841a010a03ac291019d01c61a5811908fe0d9c162406b85020e1a02fc4ed0231007e00f873b01a607843b0405186da0ff41a2401f81ee1e74062878f003e1e4c02f805104ca05bc3c2819d00d61ca411684350e2e102c0d2405f8f3a1e3c02882650112017c028870500e20a8c1fd84d10fba06f43944071810601ae03584d1048a0a22035c7dd02f206743c2405f803e1e4a028c22302de014200fc0710f3a007c3c7805f00d61e4200fc01f00e3017c12f401f80e2017c0508089003e1e1403187290546081c21a80750e2d007e00f80ec814305bc03887050f0a07dc019879a811312140914083823a030c278832e80e3017c3cc406b81a21e3202fc16f04460994028c00b00670ee413a80468017002c019879500a21e5a022c313008901461f5816d04361d7a027c0d30ebd00ce005803304be1e62021c0670fd900ce019879b07d605b4038403380661e141f5816d04c500ce03580330086013c03580c4809f013c0288217059e08fc1f5820b024a019c237815501a612cc07a817680a3082c0a482b51045013e3b2824d0261010e019806b018a01440a4808900860ae413f80a1048e014402784c9088a0b3a027c4a509ee0f9c09e81990836064a019c06b07d603a4019805f009e052202fc3eb029605840ae808300be0224021828b0462063202fc05f0e55020e40c87d7010500ce1f580e902ce00cc052876482cf021c1f5814901d1058602f87068297017c3c8406b87d605b40a58793047e0fac0b6806b041607843c783bf02c2059c394846f05721c5c12b8221043d059e0aa818082c308fc1f5870502aa129427b818104a60ae4394414b87d605b4074c05f0f3d025e011811d09de0812005c0e90016037c3cb87990f361e7404b872902961e4c22c84d507f205820a5c729055606840c8870500d6039a04bc79b02961e4c11f80970e0a05740f0818f0f1d025e0a58793047e082c00d80970e2e07843c7819d043d052e0278705029605860f0878e82970574123818e81d303dc062c4850ec1029606987408143034c37d407185a21d8a005c7830f12098c3c2806b04161e1c3c080a10682052c040816701d21df41748301064a10740628727014a002c038821905e605a40b040718f0201c442c877e814b006c381826f099a130c246878b014a1dfa07bc31301ed098e131875c83eb048c3bb405b80b60d5c1ac84b8804f052401381f484f7034c3a3426b867211f2131c0d30e6505b61a0806b02d900ae0158502828b1294259814484c30a0c25f4035802a00d2057c3bb015d097e06f8004849b0ecc126422f841208ba0f5c3ef03d5000e1458002831f063c1e1425189ee094a031c0630485091618080c28487081c407422d84460ffc15581af0216145a073c20701cd089616b82be83df07bc0668430843b034c3a9421b81a61ce210bc0d30e69021e0118086842b091c09e40878572021c02141db848205520c0c4b310310276123840e811f05641fd8241013900d60c0839d006a005414783e3011e12220c0c061073a00d440683e305aa06020c9c1930829071e0698754831f127c0db82c083170e1414d40218042063a0c3c01d031d060e03281a708a5048e0f88005024600443b08183030e0f1c3b341878eea056c15186890d0a04ec24b849b0fbe1374144822504d6090c1228335066e06d20c1c0050ee205ee1e2801082af0f4c0ed849e82470ee4008411b87f6119426640d185ea09ea037c24100dd021625884dd040501e63ef83fa80530c04128401180520042037c22501ae134417484db04fa059a008c011000a1d9a02fc2070762208201bc4ef038d00ce052807904390046068805f017a00cc00880050ef1004610381f107620ea400887750ee2056c01b806f0ee2056c20e811b010a0a4c38a40378762081c37f8247006e01be3bb88230ed6061c1164037854610dc1604011876200dc24382c3002201bc185830504c20e2c1a3403382ae1de4187803304be05ea07ec0650fd90346068805e817b00143b040918122078a02fc05f000a1dba02fc1f100be00143b08775050202f40638770817b0a0405e86ff0042085c10d84df04c502f610d831a80bf07c40028761015e1dc410a876b0ef20eac09180fd030a062c38a80bd00be1dda05ec3ed07ea028a02fc05f05020a8c05e83870332068437f818305271fac39240af862e122c1ee80ae842b061c091877883b71ffc403417383b6055e18b8045015d) (ReplayFast.packedGroup 6 0x1d6c013809b0ea200e43a6405980a20004027815b0276125c0dd815703ce068407b872100ca107425483d5086601643a582430dfa08543a783c5008d01660e6824903d100360e1800c80a7021c004808480a305bc0ee80a30019005e03683ef03c20ec40284005800a005a00ac01500e90146406828f09220172022c7df0376083a015c02b011100c61f780b303f60462015c061001500760558196802f024c0fa401181260292007c06d07de01c4028842709da0d5c0c5400d8f72004401387af041a005c3d380590f160074385800f069e10d40a180a90e32003414182a5015a0c7c3dd84d700d211cc0c2807d0e8e035417d401d803a02a4011811d0245007601387af002e1e9c029801d001a133c018401d804e1ebc00b87a7054a01ba00bc0590f1600ac3d18207002e09ec3b487b9004e00743d7800d00ce1c2c0228719082e01ec054404584f61da402c878b002e081c02280590f160ed43dc826704f61da400b807f034601d4039407f80b21e2c3dc802700ce00ac00e800d0f5e0a9438587a30f76091c1908393099a13440db87dd04ba05da033c27b0ed2001c01587b9003a003401387af04f61da413880a9054a1e8c04a871880b300ac17187a280a70ffc07b87b8808b105c054402b83c2004200ec27b0ed20d04238401184f61da2006c00d0f61001e0038434801b01fc06f81f0801311bc003c20d02de00340008007038a1ee2003c00700120044064801d01da022a00ec011003a00ac0f683a1074e003402c816f035900761d083a7001a016400e401187420e9c0068059000205bc104820b015201140d7801101750116097808b04120e9c10583a5089a10c420c8411020e0892015c2090416042c0648499000e002405a837b057a0b4c1e08402803b05bc003800901921ff405b81f30359004600887a9054e1eb2008c2ab054a1eca006c00d0022011400e40118056082c1d2800d0022079401a820d03fd01160eb81d500a500ae10583a5001a0044106816f00cd0036015800d041a05bc10587b0801b08340b7802b040e1e94106816f005608243d5800d041a05bc01580a9054a002c0f080450f4102ee10682090416042c0998516808b03ec2024041889a028a015c03503c208340ef80a30f9100360068009008900360f0820d02de002410581df01d206ac0d6800d1072077c0b781e1035606b40158009021a03e402080ef03a2014a054c1490e5900760fc801d01d603841bb80dc81270efc008408d84d2040408b8056810b069c0cb407f81a61d0a035c1e10205019e069874480c3069c05d405d892a054202dc30504d900d60508034808b032411c4035808a00d417180010f2d0116171800100b609941058147003e0fac09e8001008a002a02dc2e304be016c0008485017a0704074405b80021e7a026c02301c6030c09081e2801b0d24006802b068501160b88037806e0592021c0bd0002121201bc023023a00da020c01b011a032c07f4035806a097c07b8045022900d612f80f7000205c40e9816480570174064801b0576047a010c71b05061f0a000c1c30001000e0e387748003000c000801383c21de406987588007070c00087c90386000c026802101420184009820b101200043e6870f026e0184105802b0fa60674125844900021f4c00987ef0e6203440a2402b87d604c41df81db089212940c080670e610086050804d004200043ac800f0002050c05740218002000c3e6870f0e3a06240e7845f098d000e026804300820084000801300061d2c015823a8007018400983b5101a000c1178035051e04b4417811109810106021804d00021f2c009820b00020ed44068093025a09cc417838b03620d7423a8041058a02a4177404380021d640b3804d0296013400080430eb2000405780010f96005c015404380021d6402180010f99010e0b38001009a1c3c03583af0002082c3e58155002e1c743e9805b037e062406080f1047a010c079873080d700043e587d1076a04c4123815d031e1f4a026c1c3010a070c0508001009a036c3e780010eb200043e587cd00fe06fc0358069030a022c14080f503be1de2035c0010f96033c000870f00fe0ee403581090e6213143ef823500460c04109407f8002043c3e9807f0fa20a040ba80ad0e620a7406980c902261de203fc7d10e1e08fc084807f0989036e00087cf01b604fc02680010f961f34067871d08ae04e426340db800201343ac80010f961f3438e87d1047e0a0c057839301b60914398407f8fbe06ec03f404d838601320b4c0d30ee10136026800101421f32026c1c3009a021600087c8809b070c0268001010a1f3a0b3c001015d0216042800103661cc2026c1c300990586069876a809b000402687c88207034c38a4085802e0ed4042404d800201340818135843a07c2081c71d04d61de2026c10300020ed400b804d02c2081c09a87cf002e0ed400080850e61040e00b83b5020505860d88342810b02140c0404d84e601340be4103889e0d7c0be40438046040a000c001001e010a000c043000203dc18983bf0425010e12f8043029105561f582ca8297003c0a1413f832a01a2091c31301c504561f5820d1041019e120806703b60ae412840f58672119a053c0a708b103b60d481210169031614e841b0881029e40883cc814b048c3b6407f877e0574123826f07b2))) (q (ReplayFast.packedGroup 5 0x6e4250803d0466053418e81cb03ce0c0c0e483bd09cd007600c82410446014400080118056002c00f8799034e0efc0c18185050209540628386800f0064003878f000205bc3d04007803204dc003801d00221cbc01b802100c60582010c04d06120704011809701e20242003c007002b028401640078032001c3e28019026e1f2421d83b9006601042154007803205bc02387bf000e1c6c14380c68023004400c81370f7e028401680150f8a00cc00c80150f8a001c3e48019077210ec092842f004200a43e14015803205bc023815b047e029c40387c7092e0efc0224011803205bc02380070e361f241d880a1005a00440ad81570276068424d87c709ba04c403c87c280230064050802d026e081c003871b0f8a00fc21d803300ee041411e87c3050a0e4a003c019000e1f241d880110f8a0054041843b077204a404f40118032012400c816f008e056c008872f005e0284016815f0076055a008c1b3000f006402987bf014200b43a480190f8604dc362802500aa1c34003801080ab05bc023846502360fc412084cd053e0a8417682eb036a089a029c0190f7e1b140b78047004a02840c3802d0e1a1d24232811b07e209040bf84cd05920bb417584b5044d012638687490032034c003876a808f006402882e30f4100b60168035003205bc3d5402d803200b43e04031801e0efc1d88080805b00643a781e102d1009e00c8061001d008600c8020803b1d2400cc01902920c4c026401181a6004200dc1e101a6001200cc25f00a2000400780530291003e00b800f004e07840ee80a30ef1003e00b81e1001e03dc3b8400f83c2003c02c80f700320144000801f03ca07640eb80230036141c277829d060200c411484fd08ba133200dc06d07de04640b1832d0859006602883ef00da0064000822300360e0c0198315029e0154066842c80370b1402f401987160a3402e401781a600e2007c059002e014400082230036003c0f08197041602640188051000203f401180dd01d60062007c1e1001d006e0a480510072034c00b806d009205041f7816d0002007c00d801d005a0abc16f80b903320264023850102ae1c0200ec3ef00da016c058401b87de09a4036801b003a0e4401680cb055e0bfc16d80b701b2015a00ec1eb06760144000829b02a6109c00e808c802f005c0f0803901ee02ba00bc039002e0fbc0f0809b00a2000400f806d0416034c3bb80e70dfe056409380bf092e1c9413c80fd013a1dd200bc09b002e01aa023c3b9087e011a01cc0f70072014400080330ea901660e081e4809f02843a7403980a20004027815b033e0144000804f02b604ec24e80590eae) (q (ReplayFast.packedGroup 3 0xc00f80510002002c00481e1000a034c01c801d0306117426b400b80a200040f08005002e00640f08135077e014400081e1000a002c15283390fee0c040f7400b8032034c390400380a20004013800b002a00b403683ef06c2004c0f0800f0032000a007c125001d004e00c8012803f078400c822a8023004400340158566003a008c0110029007600c875304c21c4a008c01900a2000411182410022014408d8051003a125c025401d8482014400e801f04220d3416481590fbe06e42508227011e00f4180831906ca039409581b50032141c338401f89961274025401d8482014400e848f02b2124c06b84c506ca) (ReplayFast.packedGroup 2 0x605bc023816f000a00040064005803205bc3c28003806a001c0288001000a000c10380310762208c00d8038800b004c00340038032001c00181e1049d000e00380110006001400c80510002078402140058006001401680090032013a004c0510002034c0f0817a800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13897 : (runProg 6 (evenMask 217) (s13897,get4 s13897 0) p13897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h57 h61 h74 h75 h88 h89 h118 h121 h123 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u91 := (R u123 (R u89 (R u75 Z1402 75) 89) 123)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u58 := (R u61 (R u57 (R u49 Z2898 49) 57) 61)
  have u59 := (R u61 (R u57 (R u49 Z2904 49) 57) 61)
  have u41 := (R u61 (R u57 (R u49 Z2910 49) 57) 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u90 := (R (R (R u89 (R (R Z1304 u73 73) u81 81) 89) u91 91) u121 121)
  have u93 := (R (R (R u89 (R (R Z1306 u73 73) u81 81) 89) u91 91) u121 121)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u96 (R u93 (R u90 Z1546 90) 93) 96)
  have good : Claims4 f s13897 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1654 96),Z2795,Z5795⟩,⟨Z277,(R u54 Z1930 54),Z3394,Z6312⟩,⟨(R u93 Z660 93),Z2189,Z3821,Z6787⟩,⟨(R u93 Z1082 93),(R u112 Z2472 112),Z5288,Z7492⟩⟩,⟨⟨(R u65 Z118 65),Z1763,(R (R Z2890 u88 88) u118 118),Z5956⟩,⟨(R (R Z321 u3 3) u5 5),Z1988,Z3500,Z6404⟩,⟨(R u75 Z767 75),(R u48 Z2259 48),Z4751,(R (R Z7046 u41 41) u74 74)⟩,⟨Z1167,(R u113 Z2509 113),Z5414,(R Z7571 u41 41)⟩⟩,⟨⟨Z174,Z1822,Z3104,Z6044⟩,⟨Z374,Z2026,Z3616,(R Z6465 u41 41)⟩,⟨(R u90 Z926 90),Z2339,Z4822,(R (R Z7212 u58 58) u74 74)⟩,⟨(R u90 (R u89 Z1337 89) 90),(R u113 Z2613 113),Z5543,(R Z7653 u41 41)⟩⟩,⟨⟨(R u65 Z227 65),Z1869,Z3328,Z6116⟩,⟨(R (R u75 (R Z562 u73 73) 75) u91 91),Z2110,Z3672,(R Z6574 u41 41)⟩,⟨Z1015,(R u48 Z2402 48),Z5107,(R Z7404 u41 41)⟩,⟨(R u93 (R u89 Z1509 89) 93),Z2675,(R Z5679 u91 91),(R u93 (R u89 Z1509 89) 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 (R u65 Z1701 65) 113),(R (R Z2813 u51 51) u53 53),Z5828⟩,⟨Z292,Z1946,Z3434,(R Z6323 u41 41)⟩,⟨Z695,(R u123 (R u75 Z2225 75) 123),Z3859,(R Z6811 u41 41)⟩,⟨(R u54 Z1105 54),(R u112 Z2476 112),Z5335,Z7497⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z2993 u121 121),Z5982⟩,⟨Z333,Z1994,Z3510,(R Z6424 u41 41)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2275 112),Z4769,(R Z7088 u41 41)⟩,⟨Z1194,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z5427,Z7597⟩⟩,⟨⟨Z182,Z1832,Z3158,Z6053⟩,⟨Z380,(R u48 Z2032 48),Z3639,Z6470⟩,⟨Z941,(R Z2346 u125 125),Z4860,(R (R Z7231 u41 41) u74 74)⟩,⟨(R (R (R Z1383 u11 11) u25 25) u59 59),(R u113 Z2617 113),Z5558,(R (R Z7670 u41 41) u58 58)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3339,Z6130⟩,⟨(R Z590 u11 11),Z2136,Z3756,Z6588⟩,⟨(R Z1036 u88 88),(R u48 Z2410 48),Z5189,(R Z7420 u58 58)⟩,⟨(R u32 Z1578 32),Z2680,(R Z5704 u91 91),(R u32 Z1578 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1735 u2 2) u33 33) u50 50),Z2835,Z5834⟩,⟨Z296,Z1963,Z3462,(R Z6340 u58 58)⟩,⟨(R Z721 u94 94),(R u75 Z2230 75),Z3864,(R Z6903 u74 74)⟩,⟨(R (R Z1142 u88 88) u94 94),(R u112 Z2481 112),(R Z5353 u91 91),(R Z7509 u58 58)⟩⟩,⟨⟨Z158,Z1809,(R u123 (R (R Z3051 u91 91) u121 121) 123),Z5996⟩,⟨Z342,Z2013,Z3521,(R Z6440 u58 58)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2287 112),Z4785,(R (R Z7155 u41 41) u58 58)⟩,⟨(R Z1198 u88 88),(R u113 Z2556 113),Z5480,(R Z7605 u41 41)⟩⟩,⟨⟨Z187,Z1847,Z3264,Z6066⟩,⟨(R Z405 u88 88),(R u48 Z2050 48),Z3645,Z6480⟩,⟨Z972,(R u48 Z2362 48),Z4879,(R Z7261 u74 74)⟩,⟨(R u32 Z1431 32),Z2647,Z5564,(R (R Z7820 u41 41) u58 58)⟩⟩,⟨⟨Z261,Z1905,Z3359,(R Z6143 u41 41)⟩,⟨(R Z617 u74 74),Z2164,Z3763,(R Z6640 u41 41)⟩,⟨Z1042,(R u112 Z2431 112),Z5230,(R Z7454 u41 41)⟩,⟨(R u96 (R u93 Z1602 93) 96),(R u54 Z2748 54),Z5759,(R u96 (R u93 Z1602 93) 96)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1756,Z2839,Z5870⟩,⟨Z308,(R Z1974 u118 118),Z3491,Z6380⟩,⟨(R Z745 u11 11),(R u48 Z2243 48),(R Z4512 u91 91),(R Z6968 u58 58)⟩,⟨Z1148,(R u112 Z2485 112),Z5381,(R Z7539 u41 41)⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),Z1815,(R Z3078 u58 58),Z6014⟩,⟨Z349,Z2019,Z3578,Z6458⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u61 Z2315 61),Z4816,(R Z7206 u74 74)⟩,⟨(R u32 Z1218 32),(R u123 (R u113 Z2603 113) 123),Z5505,(R (R Z7615 u41 41) u58 58)⟩⟩,⟨⟨Z193,Z1856,(R u112 (R u96 Z3309 96) 112),Z6086⟩,⟨(R u75 Z545 75),(R u112 Z2065 112),Z3663,Z6536⟩,⟨Z992,(R u112 Z2378 112),Z5053,(R (R (R Z7275 u41 41) u58 58) u74 74)⟩,⟨(R u96 (R u90 Z1452 90) 96),(R (R Z2652 u50 50) u51 51),Z5586,(R u96 (R u90 Z1452 90) 96)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1920,Z3384,(R Z6185 u74 74)⟩,⟨(R u93 Z647 93),Z2179,Z3800,(R Z6692 u58 58)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u29 29) u53 53),(R u112 Z2435 112),(R Z5257 u91 91),(R (R Z7471 u41 41) u58 58)⟩,⟨(R u96 Z1644 96),(R u54 (R (R Z2755 u50 50) u53 53) 54),Z5785,(R u96 Z1644 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1657 96),Z2796,Z5813⟩,⟨Z283,Z1931,Z3395,Z6320⟩,⟨(R u93 Z664 93),(R (R (R Z2212 u11 11) u41 41) u59 59),Z3825,Z6793⟩,⟨(R Z1091 u81 81),(R u112 Z2473 112),Z5291,Z7493⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1765,(R (R Z2892 u88 88) u118 118),Z5958⟩,⟨(R (R Z322 u3 3) u5 5),Z1989,Z3501,Z6416⟩,⟨(R u75 Z768 75),(R u48 Z2261 48),Z4752,Z7068⟩,⟨Z1168,(R u113 Z2511 113),Z5416,(R Z7575 u58 58)⟩⟩,⟨⟨Z177,Z1824,(R u61 (R u57 Z3106 57) 61),Z6046⟩,⟨Z377,Z2027,Z3632,(R Z6466 u41 41)⟩,⟨(R u90 Z927 90),(R Z2342 u125 125),Z4825,(R Z7219 u74 74)⟩,⟨(R u90 (R u89 Z1342 89) 90),(R u113 Z2614 113),Z5547,(R Z7660 u41 41)⟩⟩,⟨⟨(R u65 Z231 65),Z1870,Z3331,Z6120⟩,⟨(R (R u75 (R Z564 u73 73) 75) u91 91),(R (R Z2133 u73 73) u121 121),Z3708,(R Z6576 u41 41)⟩,⟨Z1018,(R u48 Z2405 48),(R Z5137 u91 91),Z7405⟩,⟨(R (R (R u93 Z1516 93) u94 94) u125 125),Z2676,(R Z5692 u91 91),(R (R (R u93 Z1516 93) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R u113 (R u65 Z1704 65) 113),Z2815,Z5830⟩,⟨Z293,Z1951,Z3451,(R Z6324 u41 41)⟩,⟨Z697,(R u123 Z2227 123),Z3860,(R Z6815 u58 58)⟩,⟨(R u54 Z1114 54),(R u112 Z2478 112),Z5336,(R Z7498 u58 58)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1797,(R u123 (R (R Z3047 u91 91) u121 121) 123),Z5990⟩,⟨Z336,Z1996,Z3512,Z6428⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2279 112),Z4774,(R Z7092 u58 58)⟩,⟨(R Z1195 u88 88),(R u113 Z2550 113),(R Z5453 u91 91),(R Z7598 u41 41)⟩⟩,⟨⟨Z184,Z1834,(R (R (R Z3208 u94 94) u118 118) u125 125),Z6056⟩,⟨Z386,(R u48 Z2039 48),Z3641,Z6472⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z2347 u125 125),Z4868,(R (R Z7250 u41 41) u74 74)⟩,⟨(R u32 Z1419 32),Z2628,Z5561,(R (R Z7751 u41 41) u58 58)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3341,Z6136⟩,⟨(R u75 Z599 75),Z2151,Z3759,(R Z6604 u41 41)⟩,⟨(R Z1037 u88 88),(R u112 Z2428 112),(R Z5223 u91 91),(R Z7427 u41 41)⟩,⟨(R u32 Z1580 32),(R u113 Z2719 113),(R Z5706 u91 91),(R u32 Z1580 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1736 u2 2) u33 33) u50 50),Z2836,Z5849⟩,⟨Z297,Z1968,Z3465,Z6353⟩,⟨(R (R Z723 u74 74) u94 94),(R u123 (R u75 Z2231 75) 123),Z3866,(R (R Z6910 u41 41) u74 74)⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),(R u112 Z2482 112),(R Z5359 u91 91),(R Z7524 u41 41)⟩⟩,⟨⟨Z159,Z1810,Z3052,(R Z6002 u41 41)⟩,⟨Z346,Z2015,Z3524,Z6453⟩,⟨(R u112 (R u96 Z822 96) 112),Z2295,Z4799,(R Z7202 u74 74)⟩,⟨(R Z1199 u88 88),(R u113 Z2557 113),Z5483,Z7608⟩⟩,⟨⟨Z188,Z1848,(R u48 (R u32 Z3283 32) 48),Z6072⟩,⟨(R u9 (R u1 Z411 1) 9),(R u112 Z2058 112),Z3649,(R Z6481 u58 58)⟩,⟨(R (R Z986 u81 81) u91 91),(R u48 Z2364 48),Z4900,(R (R Z7265 u41 41) u74 74)⟩,⟨(R u32 Z1432 32),Z2648,Z5565,(R (R Z7827 u41 41) u58 58)⟩⟩,⟨⟨Z262,Z1906,Z3372,Z6148⟩,⟨Z618,Z2167,Z3793,Z6658⟩,⟨(R (R (R Z1064 u17 17) u29 29) u53 53),(R u112 Z2432 112),Z5231,(R Z7461 u41 41)⟩,⟨(R u96 Z1606 96),(R u54 Z2749 54),Z5760,(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1759,Z2840,Z5871⟩,⟨Z309,(R Z1976 u118 118),Z3495,Z6388⟩,⟨(R Z747 u11 11),(R u48 Z2248 48),Z4620,(R Z6975 u41 41)⟩,⟨Z1160,(R u112 Z2487 112),Z5389,(R Z7546 u41 41)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),Z1817,(R u123 Z3080 123),Z6016⟩,⟨Z352,Z2023,Z3579,Z6460⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50),Z2326,Z4817,(R (R Z7208 u41 41) u74 74)⟩,⟨(R u32 Z1219 32),(R u113 Z2604 113),Z5508,(R Z7620 u58 58)⟩⟩,⟨⟨(R u65 Z221 65),Z1858,(R u112 (R u96 Z3310 96) 112),Z6088⟩,⟨(R u75 Z547 75),(R u112 Z2067 112),Z3665,Z6546⟩,⟨Z993,(R u112 Z2385 112),Z5058,(R (R Z7287 u58 58) u74 74)⟩,⟨(R u96 Z1458 96),Z2664,(R Z5668 u91 91),(R u96 Z1458 96)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1922,Z3385,(R (R Z6206 u41 41) u74 74)⟩,⟨Z648,(R Z2184 u74 74),Z3811,(R Z6750 u74 74)⟩,⟨(R u93 Z1070 93),(R u112 Z2436 112),Z5269,(R Z7476 u58 58)⟩,⟨(R u96 Z1646 96),(R u54 (R (R Z2757 u50 50) u53 53) 54),Z5787,(R u96 Z1646 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 (R (R Z1658 u88 88) u94 94) 96),Z2807,Z5815⟩,⟨Z285,(R u54 Z1934 54),Z3399,(R Z6321 u41 41)⟩,⟨(R Z666 u73 73),(R u123 Z2218 123),Z3828,(R Z6799 u41 41)⟩,⟨Z1095,(R u112 Z2474 112),Z5309,(R Z7494 u41 41)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1788 u3 3) u33 33) u51 51),(R u90 Z2987 90),Z5960⟩,⟨(R (R Z323 u3 3) u5 5),Z1990,Z3505,Z6420⟩,⟨Z774,(R u112 Z2269 112),Z4754,(R Z7075 u41 41)⟩,⟨Z1188,(R u113 Z2513 113),Z5422,(R Z7590 u41 41)⟩⟩,⟨⟨Z178,Z1826,(R u61 Z3108 61),Z6048⟩,⟨Z378,Z2028,Z3633,(R Z6467 u41 41)⟩,⟨(R Z932 u81 81),(R Z2344 u125 125),(R Z4839 u91 91),(R (R Z7220 u41 41) u74 74)⟩,⟨(R u90 Z1348 90),(R u123 (R u113 Z2615 113) 123),Z5548,(R Z7667 u41 41)⟩⟩,⟨⟨(R u65 Z232 65),Z1871,Z3333,Z6121⟩,⟨Z565,(R (R Z2134 u73 73) u121 121),Z3719,Z6578⟩,⟨Z1019,(R u48 Z2406 48),Z5164,(R Z7408 u58 58)⟩,⟨(R u32 Z1535 32),Z2677,(R Z5697 u91 91),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 (R u65 Z1705 65) 113),Z2827,Z5831⟩,⟨Z294,Z1954,Z3452,Z6328⟩,⟨Z706,(R u75 Z2228 75),Z3861,(R Z6822 u41 41)⟩,⟨Z1116,(R u112 Z2479 112),Z5338,Z7504⟩⟩,⟨⟨(R u65 Z130 65),Z1798,(R u123 (R (R Z3048 u91 91) u121 121) 123),Z5992⟩,⟨Z340,Z2004,Z3517,Z6434⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2280 112),Z4775,(R Z7100 u41 41)⟩,⟨(R Z1196 u88 88),(R u113 Z2551 113),Z5464,Z7601⟩⟩,⟨⟨Z185,Z1845,(R u123 Z3255 123),Z6062⟩,⟨(R Z403 u88 88),(R u48 Z2045 48),Z3642,Z6477⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2359 48),Z4875,(R Z7253 u74 74)⟩,⟨(R u32 Z1420 32),Z2645,Z5562,(R (R Z7779 u41 41) u58 58)⟩⟩,⟨⟨(R u65 Z239 65),Z1899,Z3351,Z6140⟩,⟨(R u75 Z600 75),Z2154,Z3760,Z6616⟩,⟨(R Z1040 u88 88),(R u112 Z2429 112),Z5225,Z7430⟩,⟨(R u96 (R u93 Z1600 93) 96),(R u113 Z2720 113),(R Z5707 u91 91),(R u96 (R u93 Z1600 93) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1737 u2 2) u33 33) u50 50),Z2837,Z5859⟩,⟨Z299,(R Z1971 u118 118),Z3488,Z6356⟩,⟨Z724,(R u123 (R u75 Z2234 75) 123),Z3868,(R Z6939 u41 41)⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),(R u112 Z2483 112),(R Z5360 u91 91),Z7531⟩⟩,⟨⟨Z160,Z1813,(R (R Z3075 u58 58) u59 59),Z6006⟩,⟨Z347,Z2016,Z3525,Z6456⟩,⟨(R u112 (R u96 Z823 96) 112),(R u61 Z2303 61),Z4805,(R Z7203 u74 74)⟩,⟨(R u32 Z1209 32),(R u113 Z2558 113),Z5484,(R Z7609 u58 58)⟩⟩,⟨⟨Z190,Z1851,(R u112 (R u96 Z3300 96) 112),(R Z6074 u41 41)⟩,⟨(R u9 Z466 9),(R u112 Z2061 112),Z3651,(R Z6484 u58 58)⟩,⟨(R (R Z988 u81 81) u91 91),(R u112 Z2375 112),(R Z5001 u91 91),(R (R Z7272 u41 41) u74 74)⟩,⟨(R u96 (R u90 Z1450 90) 96),(R (R Z2650 u50 50) u51 51),Z5581,(R u96 (R u90 Z1450 90) 96)⟩⟩,⟨⟨Z263,Z1911,Z3380,Z6156⟩,⟨(R u9 Z619 9),Z2170,Z3794,Z6660⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2433 112),Z5234,(R Z7468 u41 41)⟩,⟨(R u96 Z1608 96),(R u54 Z2750 54),Z5764,(R u96 Z1608 96)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1761,(R u54 Z2841 54),Z5874⟩,⟨Z310,Z1977,Z3496,Z6401⟩,⟨(R u75 Z761 75),(R u48 Z2249 48),Z4720,(R (R Z7019 u41 41) u58 58)⟩,⟨Z1161,(R u113 Z2506 113),Z5408,(R Z7548 u41 41)⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),Z1818,(R u123 Z3086 123),(R Z6020 u58 58)⟩,⟨Z353,Z2024,Z3613,Z6461⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50),Z2332,Z4818,(R Z7209 u74 74)⟩,⟨(R u32 Z1221 32),(R u113 Z2605 113),(R Z5522 u91 91),(R Z7627 u58 58)⟩⟩,⟨⟨(R u65 Z225 65),Z1865,Z3318,(R Z6092 u58 58)⟩,⟨(R (R u75 (R Z559 u73 73) 75) u91 91),(R u112 Z2070 112),Z3668,Z6548⟩,⟨Z999,(R u112 Z2387 112),Z5065,Z7398⟩,⟨(R u93 (R u89 Z1503 89) 93),Z2668,(R Z5669 u91 91),(R u93 (R u89 Z1503 89) 93)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1923,Z3388,(R Z6212 u74 74)⟩,⟨(R u93 Z658 93),(R Z2185 u74 74),Z3813,(R (R Z6757 u41 41) u74 74)⟩,⟨Z1071,(R u112 Z2437 112),Z5277,Z7489⟩,⟨(R u96 Z1647 96),(R u54 (R (R Z2759 u50 50) u53 53) 54),Z5792,(R u96 Z1647 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u113 (R u65 Z1695 65) 113),(R (R Z2810 u51 51) u53 53),Z5816⟩,⟨Z289,(R u54 Z1943 54),Z3433,(R Z6322 u41 41)⟩,⟨Z676,(R u75 Z2219 75),Z3854,(R Z6803 u58 58)⟩,⟨(R u54 Z1102 54),(R u112 Z2475 112),Z5332,Z7495⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1789 u3 3) u33 33) u51 51),(R u90 Z2988 90),Z5981⟩,⟨(R (R Z326 u3 3) u5 5),Z1993,Z3506,(R Z6422 u41 41)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2273 112),Z4760,Z7082⟩,⟨Z1190,(R u113 Z2516 113),Z5423,(R Z7594 u58 58)⟩⟩,⟨⟨Z181,Z1828,(R u61 (R u57 Z3117 57) 61),Z6052⟩,⟨Z379,Z2029,Z3635,Z6469⟩,⟨Z936,(R Z2345 u125 125),(R Z4848 u91 91),(R (R Z7224 u58 58) u74 74)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R u123 (R u113 Z2616 113) 123),Z5555,(R Z7669 u41 41)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3335,Z6124⟩,⟨(R Z588 u11 11),(R (R Z2135 u73 73) u121 121),Z3724,Z6580⟩,⟨Z1031,(R u48 Z2408 48),Z5167,(R Z7416 u41 41)⟩,⟨(R u32 Z1577 32),Z2679,(R Z5702 u91 91),(R u32 Z1577 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1712,Z2834,Z5833⟩,⟨Z295,Z1957,Z3460,Z6336⟩,⟨(R (R Z720 u74 74) u94 94),(R u123 Z2229 123),Z3862,(R (R Z6866 u41 41) u58 58)⟩,⟨Z1127,(R u112 Z2480 112),Z5339,(R Z7505 u41 41)⟩⟩,⟨⟨Z141,Z1800,(R u123 (R (R Z3049 u91 91) u121 121) 123),Z5994⟩,⟨Z341,Z2007,Z3519,Z6436⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2281 112),Z4779,(R Z7111 u41 41)⟩,⟨(R Z1197 u88 88),(R u113 Z2552 113),Z5473,(R Z7602 u58 58)⟩⟩,⟨⟨Z186,Z1846,(R Z3261 u125 125),Z6064⟩,⟨(R Z404 u88 88),(R u48 Z2048 48),Z3644,Z6478⟩,⟨Z968,(R u48 Z2360 48),Z4878,(R (R Z7258 u41 41) u74 74)⟩,⟨(R u32 Z1430 32),Z2646,Z5563,(R (R Z7800 u41 41) u58 58)⟩⟩,⟨⟨Z247,Z1901,Z3352,(R Z6142 u41 41)⟩,⟨Z611,(R Z2162 u58 58),Z3761,(R Z6632 u41 41)⟩,⟨(R Z1041 u88 88),(R u112 Z2430 112),Z5227,(R Z7446 u41 41)⟩,⟨(R u96 (R u93 Z1601 93) 96),(R u113 Z2726 113),Z5757,(R u96 (R u93 Z1601 93) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1749,Z2838,Z5865⟩,⟨Z300,Z1972,Z3489,Z6368⟩,⟨Z739,(R u123 (R u75 Z2235 75) 123),Z4392,(R Z6952 u41 41)⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R u112 Z2484 112),(R Z5362 u91 91),(R Z7532 u41 41)⟩⟩,⟨⟨Z161,Z1814,(R Z3077 u59 59),Z6008⟩,⟨Z348,Z2018,Z3528,Z6457⟩,⟨Z883,(R u61 Z2309 61),(R Z4814 u91 91),(R Z7205 u74 74)⟩,⟨(R u32 Z1215 32),(R u113 Z2602 113),Z5487,(R Z7614 u41 41)⟩⟩,⟨⟨Z192,Z1854,(R u112 (R u96 Z3306 96) 112),Z6080⟩,⟨Z472,(R u112 Z2064 112),Z3661,Z6534⟩,⟨Z989,(R u112 Z2376 112),Z5028,(R (R Z7274 u41 41) u74 74)⟩,⟨(R u96 (R u90 Z1451 90) 96),(R (R Z2651 u50 50) u51 51),Z5583,(R u96 (R u90 Z1451 90) 96)⟩⟩,⟨⟨Z267,Z1919,Z3382,(R Z6160 u58 58)⟩,⟨Z622,Z2176,Z3799,(R Z6664 u58 58)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u29 29) u53 53),(R u112 Z2434 112),(R Z5248 u91 91),(R Z7470 u41 41)⟩,⟨(R u32 Z1642 32),(R u54 Z2754 54),Z5767,(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1762,Z2865,Z5954⟩,⟨Z320,Z1978,Z3498,Z6402⟩,⟨Z765,(R u48 Z2254 48),Z4737,(R Z7039 u74 74)⟩,⟨Z1164,(R u113 Z2507 113),Z5413,(R (R Z7549 u41 41) u58 58)⟩⟩,⟨⟨Z173,Z1821,(R u123 Z3087 123),Z6032⟩,⟨Z354,Z2025,Z3615,Z6464⟩,⟨(R u90 Z920 90),Z2334,Z4821,(R Z7211 u74 74)⟩,⟨(R u90 (R u89 Z1335 89) 90),(R u123 (R u113 Z2612 113) 123),(R Z5524 u91 91),(R Z7645 u41 41)⟩⟩,⟨⟨(R u65 Z226 65),Z1866,Z3322,Z6112⟩,⟨(R (R u75 (R Z561 u73 73) 75) u91 91),(R u112 Z2071 112),Z3670,Z6572⟩,⟨Z1005,(R u112 Z2389 112),Z5106,Z7402⟩,⟨(R u93 (R u89 Z1504 89) 93),Z2670,(R Z5671 u91 91),(R u93 (R u89 Z1504 89) 93)⟩⟩,⟨⟨Z276,Z1924,Z3393,Z6301⟩,⟨Z659,(R Z2188 u74 74),Z3820,(R Z6786 u41 41)⟩,⟨(R u93 Z1077 93),(R u48 Z2471 48),Z5287,Z7491⟩,⟨(R u96 Z1653 96),Z2787,Z5794,(R u96 Z1653 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13897 ok13897)
