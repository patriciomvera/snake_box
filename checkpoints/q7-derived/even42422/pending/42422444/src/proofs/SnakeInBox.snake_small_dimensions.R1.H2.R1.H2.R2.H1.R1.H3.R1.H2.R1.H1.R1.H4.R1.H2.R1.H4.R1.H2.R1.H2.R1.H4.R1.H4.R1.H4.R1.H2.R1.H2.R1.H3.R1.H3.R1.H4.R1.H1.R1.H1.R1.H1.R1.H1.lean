import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s41673 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3391789) (lf 891803990382428198) (lf 1335435)) (node (lf 8560118009301034123400) (lf 878297596391964716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614601) (lf 8043564129339985739806) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551554600) (lf 8657453098) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113810124972175) (lf 3473755) (lf 16509747250) (lf 113810124972175)) (node (lf 63225610018867) (lf 963870386754863158) (lf 63225610018867) (lf 63225610018867)) (node (lf 12322848423588720623630) (lf 7527091331768779194412) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 13724936103172250681428) (lf 630578717978099720) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14563877001) (lf 878285499884830736) (lf 14563877001) (lf 14563877001)) (node (lf 33539064487979) (lf 1135024764781297750) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568621101254) (lf 9372026953419035902006) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732002875) (lf 6124958620587021942796) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270353) (lf 900827138327379996) (lf 270353) (lf 270353)) (node (lf 516153) (lf 7600770210677578252312) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 747686058225090572) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 747682203357724698) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109961364504713) (lf 3359035) (lf 9076689888258703278118) (lf 109961364504713)) (node (lf 11068316686594672508940) (lf 1080958479508570156) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8560262142083443753096) (lf 9150566932148176764958) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16174915757) (lf 1318962) (lf 16174915757) (lf 16174915757))) (node (node (lf 44531361898505) (lf 3178857) (lf 9002920943954426413126) (lf 44531361898505)) (node (lf 12416622757) (lf 981886984287633466) (lf 12416622757) (lf 12416622757)) (node (lf 1712209) (lf 9372062976718496792620) (lf 1712209) (lf 1712209)) (node (lf 1135041812513849524) (lf 9076437670186895654920) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 102815008792731) (lf 927848735286345744) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004373065261210) (lf 1144050655733727352) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 9150539933640156676168) (lf 14564368585) (lf 14564368585)) (node (lf 140204578857179) (lf 1125976880844193804) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 98967322140834) (lf 1144003926019784732) (lf 98967322140834) (lf 98967322140834)) (node (lf 1548465) (lf 7379508360984463310872) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 882794047180668942) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 1125984577425653786) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1206988891270283277) (lf 3162439) (lf 135247849472042) (lf 1206988891270283277)) (node (lf 97318524477583) (lf 1116988376039227438) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 6863008542915004121128) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 909835981346619425) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850316) (lf 3309941) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544570728486) (lf 1117002669690388552) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16174948557) (lf 9371783757939645825076) (lf 16174948557) (lf 16174948557)) (node (lf 140204310421687) (lf 7231871349203642138632) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164998020239958042) (lf 756694357796782104) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107357) (lf 7600770206279531741200) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 9372081014206750490710) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598973) (lf 9076491716680959082510) (lf 16980598973) (lf 16980598973))) (node (node (lf 22542605918217) (lf 963859941058854942) (lf 22542605918217) (lf 22542605918217)) (node (lf 178126521434181) (lf 6862900449926877265948) (lf 178126521434181) (lf 178126521434181)) (node (lf 729169) (lf 1157533966220705818) (lf 729169) (lf 729169)) (node (lf 3391773) (lf 747687700915863588) (lf 3391773) (lf 3391773)))) (node (node (node (lf 918828891648401546) (lf 3457357) (lf 891820483057057842) (lf 918828891648401546)) (node (lf 3288670225) (lf 981883685752750132) (lf 3288670225) (lf 3288670225)) (node (lf 121509793849485) (lf 9371873823335123632168) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986913395) (lf 15570575464) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905055) (lf 3342715) (lf 14429905055) (lf 14429905055)) (node (lf 8120639541) (lf 1080977171206242382) (lf 8120639541) (lf 8120639541)) (node (lf 16443482325) (lf 7527109351664846848054) (lf 16443482325) (lf 16443482325)) (node (lf 136905775456473) (lf 1098953083654127624) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551960982613844549646) (lf 1080953530968047640) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341879) (lf 5829873772398985314328) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 88519813185544) (lf 8389369947) (lf 8389369947)) (node (lf 17114783935) (lf 1125977980355887118) (lf 17114783935) (lf 17114783935))) (node (node (lf 97318121824393) (lf 878304193193394216) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661167575234) (lf 9298086840443081441308) (lf 117661167575234) (lf 117661167575234)) (node (lf 2105553) (lf 11006148641) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 1125990074983792676) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 22541666230281) (lf 3162419) (lf 891803990382493734) (lf 22541666230281)) (node (lf 58827831877675) (lf 837764099630121004) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107132035269) (lf 8043618172535514284062) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 141300532297770) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198697611) (lf 3408225) (lf 1126034055449444402) (lf 113811198697611)) (node (lf 3959873587) (lf 1116992774085738550) (lf 3959873587) (lf 3959873587)) (node (lf 14027448519) (lf 7379535393577343860780) (lf 14027448519) (lf 14027448519)) (node (lf 139104933028083) (lf 8559919828922833928200) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 774708755769425936) (lf 1269787) (lf 1269787)) (node (lf 67624193450027) (lf 1080983770423492698) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901719) (lf 9298059835337991585850) (lf 8120901719) (lf 8120901719)) (node (lf 69827243630651) (lf 693631311247785996) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1319057) (lf 927848736091652124) (lf 1319057) (lf 1319057)) (node (lf 499745) (lf 9371657641756916432920) (lf 499745) (lf 499745)) (node (lf 6376087639) (lf 1157532865769537548) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 9224119719063502241818) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597722763) (lf 3375425) (lf 127554489745446) (lf 9597722763)) (node (lf 103915460010125) (lf 810743601377476654) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486237360290627659) (lf 9372026940224896368670) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16107798700) (lf 135247849472033) (lf 16107798700) (lf 16107798700))) (node (node (lf 82209907429036952849055752) (lf 3342697) (lf 137452242026566) (lf 82209907429036952849055752)) (node (lf 134702859460773) (lf 1135009371618508858) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436465169) (lf 9298086850338686091310) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 8559982879317617229832) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073885339) (lf 981874338628845584) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124085) (lf 5756068777307456864272) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 9372081006510169096264) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663316666) (lf 107761535320076) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1324087980348211239) (lf 783715955963707422) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1515681) (lf 9371756720948718764056) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 17248141326) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 8560181047596826542106) (lf 3408145) (lf 3408145)))) (node (node (node (lf 86321394720907) (lf 3293511) (lf 1044942872669356074) (lf 86321394720907)) (node (lf 12819226791) (lf 819754099167117364) (lf 12819226791) (lf 12819226791)) (node (lf 51132458688525) (lf 9371765736944066543656) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161131920359472) (lf 1044943976006484038) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12147990681) (lf 3252619) (lf 12147990681) (lf 12147990681)) (node (lf 12819292327) (lf 1144024267454660680) (lf 12819292327) (lf 12819292327)) (node (lf 16174948497) (lf 9371846808334429126708) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371822262) (lf 9002758780282980319240) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 12684861595) (lf 783715955561054232) (lf 12684861595) (lf 12684861595)) (node (lf 16980091061) (lf 6420223621556246741008) (lf 16980091061) (lf 16980091061)) (node (lf 122610245001371) (lf 9372063014101892137072) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 738668407570071566) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999399) (lf 1116982328389730334) (lf 57728185999399) (lf 57728185999399)) (node (lf 112163609419970) (lf 9371657643955939688476) (lf 112163609419970) (lf 112163609419970)) (node (lf 1827037) (lf 10805788698) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 91270471270436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 25840603766799) (lf 3457359) (lf 1107993268392067122) (lf 25840603766799)) (node (lf 11879702697) (lf 1116991674574110772) (lf 11879702697) (lf 11879702697)) (node (lf 14832738501) (lf 8043744278822639026216) (lf 14832738501) (lf 14832738501)) (node (lf 7986896947) (lf 16509747233) (lf 7986896947) (lf 7986896947))) (node (node (lf 14362787992) (lf 3441021) (lf 14362787992) (lf 14362787992)) (node (lf 12416639157) (lf 1144027565989544014) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254343) (lf 9371783759039157452854) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641238713) (lf 108860778528776) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014032031887) (lf 1144003925751349272) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325111) (lf 7379400274593406222360) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 10805641224) (lf 6241820701) (lf 6241820701)) (node (lf 1056895) (lf 8560181040999756775438) (lf 1056895) (lf 1056895))) (node (node (lf 128104447402121) (lf 918841537642201128) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 9150566931048665137180) (lf 48933166964805) (lf 48933166964805)) (node (lf 23757471850) (lf 1157559255659610148) (lf 23757471850) (lf 23757471850)) (node (lf 3260711) (lf 7453376408669798318116) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1188989885655154697) (lf 3326259) (lf 1098969576328544294) (lf 1188989885655154697)) (node (lf 1342130966965370923) (lf 918828892922937388) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 128106595131529) (lf 8043699237328807100446) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033337000) (lf 1056810) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 927837190414786698) (lf 3514795) (lf 9224281871739832057924) (lf 927837190414786698)) (node (lf 11289920815357227335731) (lf 1144021519950659638) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 113813078204559) (lf 9371846803936382615596) (lf 113813078204559) (lf 113813078204559)) (node (lf 134706483601589) (lf 639585916695986184) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3959660571) (lf 819744752043212816) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949019) (lf 1144034163059310682) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 9371864826031473524794) (lf 5973385241) (lf 5973385241)) (node (lf 114248065300118170422165562) (lf 90169349013516) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 29140078370853) (lf 963877533110681628) (lf 29140078370853) (lf 29140078370853)) (node (lf 401441) (lf 7895963151853741735960) (lf 401441) (lf 401441)) (node (lf 6376054863) (lf 1157552656979132428) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 10335109146) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624270987) (lf 3506497) (lf 9076843010646034153510) (lf 13624270987)) (node (lf 846773498580074636) (lf 918829992434565166) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 7379481348182792060968) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114734767) (lf 891820487016497220) (lf 17114734767) (lf 17114734767))) (node (node (lf 97316511015049) (lf 3441009) (lf 135253487173706) (lf 97316511015049)) (node (lf 1499191) (lf 918844288233209928) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 9298122879135705120814) (lf 7583965257) (lf 7583965257)) (node (lf 13798732086666477846614) (lf 7231862342004387381256) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 837756402579759242) (lf 1134996725959720976) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094074925) (lf 6641512492847125954576) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 9371909873022863589454) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619420) (lf 127552744914956) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 100617059377319) (lf 878304192522305566) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 9371783742546483036184) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 1157560353694859278) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 9224281848650087874586) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112710479093899) (lf 3539273) (lf 1098987168514752554) (lf 112710479093899)) (node (lf 1450033) (lf 900827139937992756) (lf 1450033) (lf 1450033)) (node (lf 12249052440094493409292) (lf 9371846801737359360040) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1974449) (lf 13557309514) (lf 1974449) (lf 1974449))) (node (node (lf 12080873624) (lf 3424633) (lf 12080873624) (lf 12080873624)) (node (lf 1107989974287311014) (lf 1080976071694614604) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1531274456747122756) (lf 9371900851529957670964) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 2039929) (lf 891787497708011528) (lf 2039929) (lf 2039929))) (node (node (lf 12684861581) (lf 837759151089598488) (lf 12684861581) (lf 12684861581)) (node (lf 9298010295745849426076) (lf 9150368766067990708240) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 999920078253801626) (lf 141302814277665) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 14093889002893308837950) (lf 8560036925811680657422) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 57727649128457) (lf 774711505823563816) (lf 57727649128457) (lf 57727649128457)) (node (lf 47834058006599) (lf 9297942725255005323292) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 747687700647411745) (lf 1826977) (lf 1826977)) (node (lf 3473695) (lf 1044925280483098660) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1215997190170869775) (lf 3359063) (lf 1044943972181000242) (lf 1215997190170869775)) (node (lf 11879686289) (lf 1144021519816441908) (lf 11879686289) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 9372062974519473537064) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846348531) (lf 17249026170) (lf 16846348531) (lf 16846348531))) (node (node (lf 1261056276323049480) (lf 3359103) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12416622761) (lf 1080980469741125716) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822150) (lf 9371864823832450269238) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445854497302812229816) (lf 127552476479496) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14966579343) (lf 783715955829489692) (lf 14966579343) (lf 14966579343)) (node (lf 12819292335) (lf 8043483061248158040088) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 1157552656710696968) (lf 14832853205) (lf 14832853205)) (node (lf 2105599) (lf 134149948997646) (lf 2105599) (lf 2105599))) (node (node (lf 128105521160357) (lf 963862690173468712) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 9372062967922403770396) (lf 57729796874309) (lf 57729796874309)) (node (lf 16241934498) (lf 882796797234806822) (lf 16241934498) (lf 16241934498)) (node (lf 3457321) (lf 9076707901557701165092) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 110511187435657) (lf 3473717) (lf 8560172046994641551398) (lf 110511187435657)) (node (lf 24741897609229) (lf 954870334929666092) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 8043744273325080887326) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255266859) (lf 137447141097505) (lf 8255266859) (lf 8255266859))) (node (node (lf 9346855575561) (lf 3228003) (lf 137452107808836) (lf 9346855575561)) (node (lf 64324987412517) (lf 918841538850160698) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609439662223) (lf 8043735273822407524396) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664330421) (lf 7453124191697502322696) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6107160603) (lf 900827137522073616) (lf 6107160603) (lf 6107160603)) (node (lf 138001394393243) (lf 1135039060579942512) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 9298140900131284402234) (lf 14564384981) (lf 14564384981)) (node (lf 140204713140411) (lf 76969169731596) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 160532187676709) (lf 1080971123422527516) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564849) (lf 7895981166252251250712) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 1157509776159227918) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 909811792090644506) (lf 3244301) (lf 3244301)))) (node (node (node (lf 24740957921293) (lf 3195205) (lf 111055640870954) (lf 24740957921293)) (node (lf 34637770743847) (lf 963865988708352046) (lf 34637770743847) (lf 34637770743847)) (node (lf 981897982156300482) (lf 7379508369780556333096) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 17047617710) (lf 1157552660737228868) (lf 17047617710) (lf 17047617710))) (node (node (lf 114908697043081) (lf 3539313) (lf 137454523727976) (lf 114908697043081)) (node (lf 65424633258023) (lf 963880282359513160) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448521) (lf 7379517383576880857140) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672215) (lf 8560027915313891016712) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983952621706) (lf 734172511369134104) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107757) (lf 6346391609265000529936) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195803) (lf 9372026969911710318676) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025498824769596) (lf 6051225688587089690638) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 100067236438178) (lf 918841536971112478) (lf 100067236438178) (lf 100067236438178)) (node (lf 1663171) (lf 9372062965723380514840) (lf 1663171) (lf 1663171)) (node (lf 778273) (lf 84671052791834) (lf 778273) (lf 778273)) (node (lf 3473689) (lf 137449289236506) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112711552868493) (lf 3293515) (lf 16375513130) (lf 112711552868493)) (node (lf 7583703087) (lf 927848737702264884) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849541) (lf 8043699242826365239336) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175145169) (lf 1098989370558283850) (lf 16175145169) (lf 16175145169))) (node (node (lf 14228553884) (lf 3187075) (lf 14228553884) (lf 14228553884)) (node (lf 3825655833) (lf 1144026466477916236) (lf 3825655833) (lf 3825655833)) (node (lf 14564368581) (lf 9372026952319524274228) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955257345633878072) (lf 882780298319118344) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1302559) (lf 927831143637172248) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 9371846788543219826704) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967331803290) (lf 1157502079175065608) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17114816735) (lf 1044913185855193102) (lf 17114816735) (lf 17114816735))) (node (node (lf 97318121824421) (lf 878300894658461736) (lf 97318121824421) (lf 97318121824421)) (node (lf 179226167328839) (lf 9371783744745506291740) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810593) (lf 90168610930724) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 11006263332) (lf 3195173) (lf 3195173)))) (node (node (node (lf 87420906365067) (lf 3539287) (lf 1044946171204288562) (lf 87420906365067)) (node (lf 16174686353) (lf 918834390481076278) (lf 16174686353) (lf 16174686353)) (node (lf 52232104534087) (lf 7527082324569524437036) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727597867093) (lf 1108019656671526945) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253513) (lf 3473791) (lf 1253513) (lf 1253513)) (node (lf 16711622825) (lf 1144030864524427348) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 9371900852629469298742) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979499) (lf 9003056017858387312648) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1318945) (lf 878301993364799516) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 6641539518842936737816) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 725157614727577612) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 738675004102967322) (lf 3187075) (lf 3187075))) (node (node (lf 6789194545579406164104) (lf 1116985077504344104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125765) (lf 8043537107742221467678) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129453998121) (lf 11141390374) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244331) (lf 137449960325156) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1597579) (lf 3457325) (lf 11140415526) (lf 1597579)) (node (lf 8560118009301034107016) (lf 810742501865848876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906183) (lf 8043591150937750011934) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361843598065704) (lf 17247387690) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198713999) (lf 3539291) (lf 16778215474) (lf 113811198713999)) (node (lf 3959857203) (lf 981884785264377910) (lf 3959857203) (lf 3959857203)) (node (lf 12322848423588720590862) (lf 7822239236948668891180) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13724936103172250681396) (lf 7231754255613330292744) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14564139161) (lf 734172510832263184) (lf 14564139161) (lf 14564139161)) (node (lf 34638576115755) (lf 1135024766928781398) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 9372062982216054931510) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 639588116256112652) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319071) (lf 918823944650850332) (lf 1319071) (lf 1319071)) (node (lf 516145) (lf 8043492068447412797464) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 88520081621004) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 747682203894595610) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109962438246537) (lf 3391803) (lf 9224263840848648126502) (lf 109962438246537)) (node (lf 97318390243469) (lf 1116987276527599660) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9298140884738121613342) (lf 1663051) (lf 1663051)) (node (lf 16980222125) (lf 2105394) (lf 16980222125) (lf 16980222125))) (node (node (lf 82209907356971112272592904) (lf 3211625) (lf 127556637229126) (lf 82209907356971112272592904)) (node (lf 134702591025317) (lf 981891933633462330) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436465229) (lf 9372080991117006307372) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982617780) (lf 693629112224530440) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120407194837147) (lf 954852740864573456) (lf 120407194837147) (lf 120407194837147)) (node (lf 137451571470490) (lf 1144050657881211000) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885013) (lf 9372026963314640552008) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 909804095509250060) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 98967590576290) (lf 1144021518205829148) (lf 98967590576290) (lf 98967590576290)) (node (lf 1548449) (lf 7527082313574408159256) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 1157532865903755278) (lf 14967070879) (lf 14967070879)) (node (lf 3293455) (lf 107762474844186) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1207006483456327693) (lf 3211591) (lf 137447141163050) (lf 1207006483456327693)) (node (lf 11879702695) (lf 1135002774548742190) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921925) (lf 7379517376979811090472) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657395039200673872) (lf 909835987185123398) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 7674638256168252850312) (lf 3342709) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639143) (lf 1117002671837872200) (lf 12416639143) (lf 12416639143)) (node (lf 14027432081) (lf 7896107282434980642868) (lf 14027432081) (lf 14027432081)) (node (lf 135805995245751) (lf 7305658325498614562824) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663781805736280076) (lf 878294296514854936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 7822131135164449013776) (lf 16980091067) (lf 16980091067)) (node (lf 121510733373595) (lf 9372026973210245202010) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980549853) (lf 9224065669270903930894) (lf 16980549853) (lf 16980549853))) (node (node (lf 57727112241189) (lf 981874339568369694) (lf 57727112241189) (lf 57727112241189)) (node (lf 178126521466949) (lf 7600770212876601507868) (lf 178126521466949) (lf 178126521466949)) (node (lf 729121) (lf 909811792090505242) (lf 729121) (lf 729121)) (node (lf 3440925) (lf 747687701452734500) (lf 3440925) (lf 3440925)))) (node (node (node (lf 918828892453707914) (lf 3490125) (lf 909834881834975282) (lf 918828892453707914)) (node (lf 7583703081) (lf 981891933230809140) (lf 7583703081) (lf 7583703081)) (node (lf 13758980237) (lf 7896161319033439420456) (lf 13758980237) (lf 13758980237)) (node (lf 8255348851) (lf 17248878696) (lf 8255348851) (lf 8255348851))) (node (node (lf 12215107736) (lf 3375485) (lf 12215107736) (lf 12215107736)) (node (lf 3825541145) (lf 1117005968225271886) (lf 3825541145) (lf 3825541145)) (node (lf 16443416773) (lf 7822257256844736544822) (lf 16443416773) (lf 16443416773)) (node (lf 136905775456441) (lf 1107960283043086344) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10671579279) (lf 1116982327987077144) (lf 10671579279) (lf 10671579279)) (node (lf 4228243487) (lf 6346382606463792283672) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 891801246032773128) (lf 6241869853) (lf 6241869853)) (node (lf 17114587327) (lf 107761669537806) (lf 17114587327) (lf 17114587327))) (node (node (lf 128104984289447) (lf 900812295390167080) (lf 128104984289447) (lf 128104984289447)) (node (lf 117661570228418) (lf 9298113862040845713436) (lf 117661570228418) (lf 117661570228418)) (node (lf 1712289) (lf 11006910500) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 7305793448880598712356) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 40133852274697) (lf 3195187) (lf 909818389160411174) (lf 40133852274697)) (node (lf 1342104577880981547) (lf 878304193461829676) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912455598217) (lf 9371783745845017919518) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 111061479538730) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198828687) (lf 3440993) (lf 108864805060676) (lf 113811198828687)) (node (lf 63225878470707) (lf 1135007172595253302) (lf 63225878470707) (lf 63225878470707)) (node (lf 14027448463) (lf 7527109346167288709164) (lf 14027448463) (lf 14027448463)) (node (lf 136905641320661) (lf 5682236760618164142088) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080612379) (lf 783715955024183312) (lf 2080612379) (lf 2080612379)) (node (lf 67624193450011) (lf 1117012565295038554) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401625) (lf 9371846811632964010042) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 693631311784656908) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1351843) (lf 954852741669879836) (lf 1351843) (lf 1351843)) (node (lf 466993) (lf 6420223625954293252120) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 891801246301208588) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 84665751126042) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403029131) (lf 3408193) (lf 134151559610406) (lf 10403029131)) (node (lf 12684992677) (lf 837765199141748782) (lf 12684992677) (lf 12684992677)) (node (lf 1486246156383649867) (lf 9372062969021915398174) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 138554572898476) (lf 137447141163041) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 79724190736521) (lf 3285391) (lf 9076843028238220197958) (lf 79724190736521)) (node (lf 16443220149) (lf 1135014320964337722) (lf 16443220149) (lf 16443220149)) (node (lf 5436448841) (lf 9371873826633658515502) (lf 5436448841) (lf 5436448841)) (node (lf 66528440148023) (lf 6125057697579801018376) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008776331) (lf 981891930814890000) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124077) (lf 5829855753602429288464) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 9298113888429124780108) (lf 16711884953) (lf 16711884953)) (node (lf 1135045111048782010) (lf 9224254819355742208012) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 161631296618535) (lf 810737553727979550) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105529) (lf 7896026202248525037592) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 1044923633766301710) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 9224263834251578359834) (lf 3440913) (lf 3440913)))) (node (node (node (lf 95117487743115) (lf 3342663) (lf 1126007667169984554) (lf 95117487743115)) (node (lf 11745419407) (lf 837768497676632116) (lf 11745419407) (lf 11745419407)) (node (lf 44535388872717) (lf 7379535391378320605224) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161131920359472) (lf 1157559257941311558) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14295474329) (lf 3277175) (lf 14295474329) (lf 14295474329)) (node (lf 135802505322663) (lf 1144024269602144328) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855378520966094717072) (lf 7896125296833490157620) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1117028513516011702) (lf 9224119709167897591816) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14832345243) (lf 878297595049787416) (lf 14832345243) (lf 14832345243)) (node (lf 12684992669) (lf 7379454313390888255504) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356763) (lf 9372081028500401651824) (lf 138003676356763) (lf 138003676356763)) (node (lf 14093889002893577470014) (lf 90169483231246) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 57727112241161) (lf 1134996726899245086) (lf 57727112241161) (lf 57727112241161)) (node (lf 116561655931074) (lf 9371702679952213475356) (lf 116561655931074) (lf 116561655931074)) (node (lf 1827033) (lf 10335821850) (lf 1827033) (lf 1827033)) (node (lf 3359007) (lf 90163309264932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 43432789811215) (lf 3391829) (lf 1126007667169984562) (lf 43432789811215)) (node (lf 11879702673) (lf 1135006073083625524) (lf 11879702673) (lf 11879702673)) (node (lf 121509793800333) (lf 9371909852132142661672) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255332403) (lf 16510099574) (lf 8255332403) (lf 8255332403))) (node (node (lf 14362787998) (lf 3473789) (lf 14362787998) (lf 14362787998)) (node (lf 12416639145) (lf 963886879429279828) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907527) (lf 7896107283534492270646) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905641107641) (lf 8560181037701221892104) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122606218076303) (lf 734173611149213724) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 7526974227183351070744) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 9127862280) (lf 8389369933) (lf 8389369933)) (node (lf 1056893) (lf 9224263827654508593166) (lf 1056893) (lf 1056893))) (node (node (lf 97318121808009) (lf 927833893154439208) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259987013) (lf 9298140883638609985564) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 1107975676205760545) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 108862657576996) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1188989886728896521) (lf 3375413) (lf 1107976775717503014) (lf 1188989886728896521)) (node (lf 1417261) (lf 918841537910636588) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 8043708244528061857822) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355079848104) (lf 2105386) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 927837191354318991) (lf 3539297) (lf 127556503011396) (lf 927837191354318991)) (node (lf 1482805) (lf 900822190994817082) (lf 1482805) (lf 1482805)) (node (lf 14966972619) (lf 7896125292435443646508) (lf 14966972619) (lf 14966972619)) (node (lf 139104933028053) (lf 639585917232857096) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107144219) (lf 837759150552727568) (lf 6107144219) (lf 6107144219)) (node (lf 67623924883483) (lf 1144034165206794330) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901705) (lf 9371900854828492554298) (lf 8120901705) (lf 8120901705)) (node (lf 114248139087094465260372026) (lf 747674507313201164) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1315079681447624741) (lf 981874339434151964) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 9371702677753190219800) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 1157559254048997388) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 1125984577425588250) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624369291) (lf 3522881) (lf 9224416963235979001894) (lf 13624369291)) (node (lf 1433647) (lf 918841538044854318) (lf 1433647) (lf 1433647)) (node (lf 113813212455051) (lf 7527055300772736909352) (lf 113813212455051) (lf 113813212455051)) (node (lf 16174932143) (lf 13154656324) (lf 16174932143) (lf 16174932143))) (node (node (lf 114908697059465) (lf 3457393) (lf 137452510462026) (lf 114908697059465)) (node (lf 31339772796967) (lf 927851485340483656) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 9371909855430677545006) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086666477846582) (lf 7305649318299359805448) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 981871590655615114) (lf 1135014318145765392) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4094074909) (lf 6862873421732043227152) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 9372026966613175435342) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025499227619388) (lf 134149814779916) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 819750800968704162) (lf 900809546275553310) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 9445588753034933305504) (lf 7896107267041817853976) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 738675003700289562) (lf 778329) (lf 778329)) (node (lf 3375385) (lf 127553684439066) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112711552835723) (lf 3162443) (lf 1126008766681628714) (lf 112711552835723)) (node (lf 3288719405) (lf 918833290969448500) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 7600977385056530694184) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145169) (lf 13557047370) (lf 16175145169) (lf 16175145169))) (node (node (lf 14228357272) (lf 3449251) (lf 14228357272) (lf 14228357272)) (node (lf 1515577) (lf 1117004868713644108) (lf 1515577) (lf 1515577)) (node (lf 1531287651155116117) (lf 8043744285419708792884) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 66528440393833) (lf 9127149576) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14832345229) (lf 878304192119652376) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 8855247882485865283600) (lf 1564735) (lf 1564735)) (node (lf 1126021967399051418) (lf 141303619682337) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 17114816759) (lf 882783596853936142) (lf 17114816759) (lf 17114816759))) (node (node (lf 89462576903014139050622984) (lf 783718705078321192) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1468220762757857351) (lf 9297978754052024352796) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 747687708901818404) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 1125990074983727140) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1216014782356914191) (lf 3408215) (lf 1107994367903711282) (lf 1216014782356914191)) (node (lf 16174686381) (lf 837769597188259894) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 9372080988917983051816) (lf 1695823) (lf 1695823)) (node (lf 137455464251635) (lf 1157559260223012968) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 1261056277933719577) (lf 3383707) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12416622745) (lf 1117009266760155220) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 7822347328837284118582) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 134149546344456) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14966841503) (lf 810737553593761820) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 6198817661073102192664) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 1157559253780561928) (lf 14832853197) (lf 14832853197)) (node (lf 2105597) (lf 135249460641806) (lf 2105597) (lf 2105597))) (node (node (lf 128104447385737) (lf 981877088682983464) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 9372080982320913285148) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 891803996489564198) (lf 1908841) (lf 1908841)) (node (lf 3522857) (lf 127554355527716) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 110512261177481) (lf 3359031) (lf 9076680881059448520742) (lf 110512261177481)) (node (lf 33538124898317) (lf 963864889196724268) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560226109437932765320) (lf 9298122870339612098590) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7181262891) (lf 141304022384682) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854093) (lf 3260771) (lf 9076843027138708570180) (lf 26939175854093)) (node (lf 11363464596172608782372) (lf 927843788759089210) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 13893165199) (lf 9371900847131911159852) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982863572) (lf 78074452492296) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 50031738740763) (lf 918823943845543952) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528610971) (lf 1144046257687216240) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 9371927876426256826426) (lf 14564384969) (lf 14564384969)) (node (lf 139105067229403) (lf 882782497342308364) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 99517413531813) (lf 1116982328255512604) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 7600842268271616311320) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 738678859104550926) (lf 8523603999) (lf 8523603999)) (node (lf 3293453) (lf 10335174682) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42333143965709) (lf 3227973) (lf 409642) (lf 42333143965709)) (node (lf 25841409253391) (lf 981880387217866798) (lf 25841409253391) (lf 25841409253391)) (node (lf 927853687049044106) (lf 7527082322370501181480) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16107815086) (lf 1157559257807093828) (lf 16107815086) (lf 16107815086))) (node (node (lf 114910844559501) (lf 3178869) (lf 135256305746036) (lf 114910844559501)) (node (lf 65425170161703) (lf 981894680869027912) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948559) (lf 9371765743541136310324) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 9076536749378697986056) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1286173) (lf 878287699444989976) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 6641539514444890226704) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 9372081013107238862932) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599029) (lf 6125012664882062114830) (lf 16980599029) (lf 16980599029))) (node (node (lf 1384489) (lf 927831144039825438) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 9372080980121890029592) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 141297579343898) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 9076843004048964386842) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552966797) (lf 3342667) (lf 16509747242) (lf 112711552966797)) (node (lf 3288703017) (lf 954862087988478004) (lf 3288703017) (lf 3288703017)) (node (lf 13758980293) (lf 9371864816135868874792) (lf 13758980293) (lf 13758980293)) (node (lf 16175145137) (lf 1157559258209747018) (lf 16175145137) (lf 16175145137))) (node (node (lf 12282224793) (lf 3219847) (lf 12282224793) (lf 12282224793)) (node (lf 8120639543) (lf 963883580894396494) (lf 8120639543) (lf 8120639543)) (node (lf 16443449557) (lf 9372062981116543303732) (lf 16443449557) (lf 16443449557)) (node (lf 136905775554793) (lf 891787497708077064) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960966121102983182) (lf 954852741401444376) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 8523341883) (lf 9372026932528314974224) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 1157509775756574728) (lf 1810525) (lf 1810525)) (node (lf 17114816703) (lf 909805195020877838) (lf 17114816703) (lf 17114816703))) (node (node (lf 101716168335525) (lf 819747502097350696) (lf 101716168335525) (lf 101716168335525)) (node (lf 118211393167559) (lf 7822338307344378200092) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 891802890870751265) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 1044925280483164196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 96216999387275) (lf 3359067) (lf 1126010965704917042) (lf 96216999387275)) (node (lf 8855234388183685070992) (lf 918841538581725238) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 43435743043599) (lf 7896017206044386557996) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 1157562559563251828) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1515673) (lf 3506559) (lf 1515673) (lf 1515673)) (node (lf 16711622809) (lf 981902377450422358) (lf 16711622809) (lf 16711622809)) (node (lf 14967038151) (lf 8043744286519220420662) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979483) (lf 9076842994153359736840) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270367) (lf 837759151358033948) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 6862900447727854010392) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 693631310643806220) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 738675004639838234) (lf 3219847) (lf 3219847))) (node (node (lf 8560118009301034123428) (lf 1134999476013858856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 9297915704756752678942) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 11141128230) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309867) (lf 9076843009546522525732) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 13020446858) (lf 3506477) (lf 1044926379994726438) (lf 13020446858)) (node (lf 32438747504683) (lf 878300894926897196) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125705) (lf 7822239229252087496734) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803273) (lf 141300398063658) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938911371) (lf 3318163) (lf 1108013059601662002) (lf 96217938911371)) (node (lf 63225878454323) (lf 981891933365026870) (lf 63225878454323) (lf 63225878454323)) (node (lf 114912858300615) (lf 8043600165833586163756) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724918087124272185396) (lf 7305541231908302716936) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 12416393353) (lf 734173610343907344) (lf 12416393353) (lf 12416393353)) (node (lf 67624193450035) (lf 1144031964036055126) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401685) (lf 9372080996614564446262) (lf 5973401685) (lf 5973401685)) (node (lf 69827243696219) (lf 78074720927756) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1319069) (lf 918841536836894748) (lf 1319069) (lf 1319069)) (node (lf 516129) (lf 8855148807692109463576) (lf 516129) (lf 516129)) (node (lf 9298154428528259072156) (lf 76969169657868) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3449251) (lf 91269800181786) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109962438312073) (lf 3506491) (lf 111061815083046) (lf 109962438312073)) (node (lf 11879686309) (lf 1135001675037114412) (lf 11879686309) (lf 11879686309)) (node (lf 50033081294923) (lf 9371927861033094037534) (lf 50033081294923) (lf 50033081294923)) (node (lf 16913400012) (lf 141302814277682) (lf 16913400012) (lf 16913400012))) (node (node (lf 82209907429036952849072140) (lf 3260777) (lf 134153707094086) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 1080966176089964602) (lf 16443187381) (lf 16443187381)) (node (lf 5436465225) (lf 7822239238048180518958) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 7305604282303086018568) (lf 2023543) (lf 2023543))) (node (node (lf 102814874558603) (lf 963859940119330832) (lf 102814874558603) (lf 102814874558603)) (node (lf 137451705688218) (lf 1144052854756982908) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564368537) (lf 9298276015816687157320) (lf 14564368537) (lf 14564368537)) (node (lf 1144052860663513306) (lf 9395650572) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1368103) (lf 756694358199435294) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 7822230218754297856024) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 909815644944941070) (lf 14967038159) (lf 14967038159)) (node (lf 3326223) (lf 9224254827052323602458) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1207006484530069517) (lf 3227975) (lf 891820483057057834) (lf 1207006484530069517)) (node (lf 11879702671) (lf 1135014320159031342) (lf 11879702671) (lf 11879702671)) (node (lf 51132458688581) (lf 7896026211044618059816) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200673840) (lf 13288874054) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 7674638256168252833928) (lf 3162487) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 1135017068199903304) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948553) (lf 8855337974269622157364) (lf 16174948553) (lf 16174948553)) (node (lf 140204310192311) (lf 91268592222216) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020239958028) (lf 774708756306296856) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685058221) (lf 8043492064049366286352) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139035) (lf 9372063002007264231514) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980549821) (lf 6125057700878335901710) (lf 16980549821) (lf 16980549821))) (node (node (lf 26940786663433) (lf 981891931754414110) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747322053) (lf 8043492070646436053020) (lf 117111747322053) (lf 117111747322053)) (node (lf 663585) (lf 909815645750247450) (lf 663585) (lf 663585)) (node (lf 3473693) (lf 7231871364596804927524) (lf 3473693) (lf 3473693)))) (node (node (node (lf 918828892453732493) (lf 3359055) (lf 13153894450) (lf 918828892453732493)) (node (lf 7583703057) (lf 1080962877555081268) (lf 7583703057) (lf 7583703057)) (node (lf 14027432133) (lf 8043735271623384268840) (lf 14027432133) (lf 14027432133)) (node (lf 7852679219) (lf 16375881844) (lf 7852679219) (lf 7852679219))) (node (node (lf 14362591384) (lf 3391869) (lf 14362591384) (lf 14362591384)) (node (lf 8120639529) (lf 1135020366734786638) (lf 8120639529) (lf 8120639529)) (node (lf 1098999269854716100) (lf 7896044233139708969014) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775325369) (lf 107761266884616) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12819095707) (lf 1134996726496591896) (lf 12819095707) (lf 12819095707)) (node (lf 8523341871) (lf 6420169582758764707864) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 909815644542287880) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099733975230) (lf 9224254820455253835790) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101716168335497) (lf 900827139132686376) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 9371900838335818137628) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 1044925280483049505) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 107763145932836) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 40134926016521) (lf 3227955) (lf 11140481062) (lf 40134926016521)) (node (lf 1342130966160048171) (lf 900814494413422636) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 128107668906181) (lf 8043681222930297585694) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355549880520) (lf 344097) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 783713206245908618) (lf 3473761) (lf 8560181070686570725444) (lf 783713206245908618)) (node (lf 7717969971) (lf 1135014320695902262) (lf 7717969971) (lf 7717969971)) (node (lf 122609439695047) (lf 9371783753541599313964) (lf 122609439695047) (lf 122609439695047)) (node (lf 136905641320629) (lf 6051171642093026263048) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 32437673631771) (lf 878297594512916496) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 1135026963804553306) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 7896125300132025040954) (lf 5973385289) (lf 5973385289)) (node (lf 67627683373115) (lf 84671790792716) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 1368227) (lf 954870333855924252) (lf 1368227) (lf 1368227)) (node (lf 466977) (lf 6715371531134182948888) (lf 466977) (lf 466977)) (node (lf 8523604059) (lf 10805673996) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 882790193923702810) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624254603) (lf 3440961) (lf 135251071254566) (lf 13624254603)) (node (lf 11611185293) (lf 900815593925050414) (lf 11611185293) (lf 11611185293)) (node (lf 1486246157188956235) (lf 9372080983420424912926) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16913105068) (lf 141304022384690) (lf 16913105068) (lf 16913105068))) (node (node (lf 97316511015053) (lf 3375473) (lf 127556905664586) (lf 97316511015053)) (node (lf 16443154597) (lf 1144016570873266234) (lf 16443154597) (lf 16443154597)) (node (lf 7583965261) (lf 9298113871936450363438) (lf 7583965261) (lf 7583965261)) (node (lf 65428660084791) (lf 738665108498317320) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 120407194820747) (lf 1080953530431176720) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094124061) (lf 6346364587667236257808) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 9372081008709192351820) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1144052310303523002) (lf 108861046964236) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 161631833489447) (lf 819744752982736926) (lf 161631833489447) (lf 161631833489447)) (node (lf 1450145) (lf 9371765728147973521432) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 1157552657113350158) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 111061009776666) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112709673787531) (lf 3457353) (lf 13288128554) (lf 112709673787531)) (node (lf 12819226767) (lf 878304193998700596) (lf 12819226767) (lf 12819226767)) (node (lf 51132458639373) (lf 7600959370658021179432) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974505) (lf 1157562556476244038) (lf 1974505) (lf 1974505))) (node (node (lf 14295670937) (lf 3375481) (lf 14295670937) (lf 14295670937)) (node (lf 16577454263) (lf 981896879892283468) (lf 16577454263) (lf 16577454263)) (node (lf 1744981) (lf 9150503893848021368884) (lf 1744981) (lf 1744981)) (node (lf 1144050661371592886) (lf 74770146476040) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 103914386186381) (lf 810737553325326360) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091053) (lf 7600815242275805528080) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 9372081032898448162936) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 8560027918612425900046) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26940786647049) (lf 1135014319085289502) (lf 26940786647049) (lf 26940786647049)) (node (lf 116561924366530) (lf 7600842270470639566876) (lf 116561924366530) (lf 116561924366530)) (node (lf 1827025) (lf 17248239642) (lf 1827025) (lf 1827025)) (node (lf 3408159) (lf 891802890870800420) (lf 3408159) (lf 3408159)))) (node (node (node (lf 43433863553039) (lf 3424597) (lf 909835981346619442) (lf 43433863553039)) (node (lf 16174686383) (lf 1135014320561684532) (lf 16174686383) (lf 16174686383)) (node (lf 13758931085) (lf 9371927866530652176424) (lf 13758931085) (lf 13758931085)) (node (lf 16577896691) (lf 16509837430) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 981901277938794580) (lf 12416639129) (lf 12416639129)) (node (lf 1540282755513507910) (lf 8043681236124437119030) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 9445854497302812360920) (lf 111059801817096) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 122608365592731) (lf 756694358065217564) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 7600761203478323494936) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 17248092168) (lf 6241755165) (lf 6241755165)) (node (lf 1056889) (lf 111060204470286) (lf 1056889) (lf 1056889))) (node (node (lf 128104984289445) (lf 954855490918711336) (lf 128104984289445) (lf 128104984289445)) (node (lf 40136939708425) (lf 9371927859933582409756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 91270269976614) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 8560181053094384680996) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1188989886728962057) (lf 3391797) (lf 1125991174495420454) (lf 1188989886728962057)) (node (lf 26941055131685) (lf 927836092177694764) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906121) (lf 9371873817837565493278) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621220008) (lf 127554154201130) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 927837191354310794) (lf 3162467) (lf 134153572876356) (lf 927837191354310794)) (node (lf 33538661834789) (lf 900827140340645946) (lf 33538661834789) (lf 33538661834789)) (node (lf 13893197967) (lf 9371864818334892130348) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028021) (lf 7231763262812585050120) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738724379) (lf 878304191582781456) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 1117024659922944112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 8043744288718243676218) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140467) (lf 7231871351402665394188) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 160531650773029) (lf 981891931620196380) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564861) (lf 6715389545532692463640) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1157560353560641548) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 882790193923768346) (lf 3326217) (lf 3326217)))) (node (node (node (lf 909811796654784651) (lf 3547567) (lf 107756703334442) (lf 909811796654784651)) (node (lf 26941189349415) (lf 927837191689322542) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410282221707) (lf 7822203205952626606120) (lf 120410282221707) (lf 120410282221707)) (node (lf 17114456239) (lf 13154394180) (lf 17114456239) (lf 17114456239))) (node (node (lf 114910844559503) (lf 3482023) (lf 134155988795496) (lf 114910844559503)) (node (lf 34638307680295) (lf 927851487487967304) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965201) (lf 9372080992216517935150) (lf 7583965201) (lf 7583965201)) (node (lf 13798705064518622036022) (lf 7453223270889304653832) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 981886983952629915) (lf 1144003925214478352) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107765) (lf 7379382255796850196496) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195851) (lf 9372062995410194464846) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792889672658288700) (lf 135249326424076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 95668787273890) (lf 900827138461597726) (lf 95668787273890) (lf 95668787273890)) (node (lf 1614019) (lf 8043681219631762702360) (lf 1614019) (lf 1614019)) (node (lf 778321) (lf 747686059164614682) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 134150754304026) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95118293082253) (lf 3195211) (lf 13556596778) (lf 95118293082253)) (node (lf 3288719401) (lf 918841538447507508) (lf 3288719401) (lf 3288719401)) (node (lf 14027432139) (lf 7822338313941447966760) (lf 14027432139) (lf 14027432139)) (node (lf 16175145137) (lf 17248632906) (lf 16175145137) (lf 16175145137))) (node (node (lf 116560313417880) (lf 3473785) (lf 116560313417880) (lf 116560313417880)) (node (lf 3825655861) (lf 1135019267223158860) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230532) (lf 9371909858729212428340) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955258445950812216) (lf 1044909887320309768) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14832607389) (lf 900809545872900120) (lf 14832607389) (lf 14832607389)) (node (lf 4228341815) (lf 9297969740255699828752) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 725156514947497992) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889951) (lf 891790796242894862) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 89464347826477860678582280) (lf 878297596123529256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 179225630408775) (lf 9371765730346996776988) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810641) (lf 90170758348836) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 891802890870865956) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1216014783430656015) (lf 3424599) (lf 1126008766681628722) (lf 1216014783430656015)) (node (lf 11879653521) (lf 900819991971561526) (lf 11879653521) (lf 11879653521)) (node (lf 44535523139655) (lf 7379481350381815316524) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 1108013059601661985) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028833030774792) (lf 3408255) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622837) (lf 1135023665269669972) (lf 16711622837) (lf 16711622837)) (node (lf 14564384967) (lf 9298086854736732602422) (lf 14564384967) (lf 14564384967)) (node (lf 9445854496202495295672) (lf 135249057988616) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 122608365592719) (lf 878300893853155356) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325175) (lf 6346391613663047041048) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 1107960283781840904) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 137448483930126) (lf 2105593) (lf 2105593))) (node (node (lf 128104984289417) (lf 981891932425502760) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 7379454321087469649950) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 909818394999078950) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 134151425392676) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 110512261243017) (lf 3424567) (lf 9224254833649393369126) (lf 110512261243017)) (node (lf 26941055082509) (lf 981879287706239020) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262138234951729288) (lf 9371909846634584522782) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980517069) (lf 111055640870945) (lf 16980517069) (lf 16980517069))) (node (node (lf 44531361898509) (lf 3309923) (lf 9224416979728653418564) (lf 44531361898509)) (node (lf 11363716799950966136882) (lf 954865386523361338) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14966972559) (lf 8043744281021662281772) (lf 14966972559) (lf 14966972559)) (node (lf 1135043461982863540) (lf 8559928836122088685576) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 6107389979) (lf 918841536031588368) (lf 6107389979) (lf 6107389979)) (node (lf 104466222637210) (lf 1144046259834699888) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885015) (lf 9372026955618059157562) (lf 16711885015) (lf 16711885015)) (node (lf 139105067229371) (lf 891789696731267084) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 810742502202319010) (lf 1134996726765027356) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 2105535) (lf 6715425574329711493144) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 88520215838734) (lf 14967070935) (lf 14967070935)) (node (lf 3326221) (lf 1098962979258777626) (lf 3326221) (lf 3326221)))) (node (node (node (lf 42334217707533) (lf 3293509) (lf 127550328553514) (lf 42334217707533)) (node (lf 34637770743823) (lf 981891932828155950) (lf 34637770743823) (lf 34637770743823)) (node (lf 981896882577490058) (lf 8043591156435308150824) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 139654084542638) (lf 1107993268392067105) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 6493974569610265067656) (lf 3195253) (lf 137455329034356) (lf 6493974569610265067656)) (node (lf 93696104730989123407855654) (lf 1080973872671359048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027448465) (lf 7379535397975390371892) (lf 14027448465) (lf 14027448465)) (node (lf 136905775308983) (lf 9224110701968642834440) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478020867438799962124) (lf 734173610880778264) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12685107381) (lf 6862900443329807499280) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844770185242) (lf 9372026971011221946454) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 139105067245789) (lf 693632411296284686) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 26940786663461) (lf 954852741804097566) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 6346391615862070296604) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 1157532866709061658) (lf 761937) (lf 761937)) (node (lf 3522841) (lf 9224416956638909235226) (lf 3522841) (lf 3522841)))) (node (node (node (lf 774704907479523466) (lf 3391821) (lf 16778215466) (lf 774704907479523466)) (node (lf 3288702993) (lf 954870335466537012) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 7822347321140702724136) (lf 112713566560397) (lf 112713566560397)) (node (lf 16174948529) (lf 1107996569813041226) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429708441) (lf 3244411) (lf 14429708441) (lf 14429708441)) (node (lf 3825639465) (lf 981897979403911246) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206597) (lf 9372080995515052818484) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554777) (lf 9127215112) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10551960982613844549658) (lf 963859940656201752) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228309039) (lf 9372062961325334003728) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 738665108095639560) (lf 6241869909) (lf 6241869909)) (node (lf 140204578693311) (lf 9529868302) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 92919941079177) (lf 878301994170105896) (lf 92919941079177) (lf 92919941079177)) (node (lf 963883583378350274) (lf 8043699236229295472668) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105561) (lf 891802896977936420) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 1098968476816916516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 113809185431691) (lf 3391835) (lf 15570108466) (lf 113809185431691)) (node (lf 32439284441139) (lf 927841589735833654) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534031) (lf 9371756731943835041836) (lf 52232104534031) (lf 52232104534031)) (node (lf 66528305913909) (lf 6051162634893771505672) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1777817) (lf 3539327) (lf 1777817) (lf 1777817)) (node (lf 9150418326558640242840) (lf 1080981569252753494) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16577716439) (lf 9371909859828724056118) (lf 16577716439) (lf 16577716439)) (node (lf 69827377979451) (lf 9224416946743304585224) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270365) (lf 878304192388087836) (lf 270365) (lf 270365)) (node (lf 9371806279240076607646) (lf 7379409281792660979736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832803997) (lf 738678858970333196) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 90170288537626) (lf 3252619) (lf 3252619))) (node (node (lf 8560081976655523119240) (lf 1144006675268616232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 110514274869385) (lf 6862963501421172195358) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361844068098120) (lf 1044926379994693665) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3326251) (lf 91262820892710) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 1122313) (lf 3457327) (lf 1107976775717437478) (lf 1122313)) (node (lf 58827026571307) (lf 819749701120606252) (lf 58827026571307) (lf 58827026571307)) (node (lf 128106595147913) (lf 8043600158137004769310) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 108862456250410) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124955787) (lf 3375457) (lf 1126027458379579442) (lf 113810124955787)) (node (lf 7717953587) (lf 1080963977066709046) (lf 7717953587) (lf 7717953587)) (node (lf 14027448523) (lf 9371765739143089799212) (lf 14027448523) (lf 14027448523)) (node (lf 13724936101522781667380) (lf 76974940848136) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14563877001) (lf 756694357259911184) (lf 14563877001) (lf 14563877001)) (node (lf 34638576050203) (lf 1080983768276009050) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401673) (lf 7896107285733515526202) (lf 5973401673) (lf 5973401673)) (node (lf 69827243630683) (lf 9076437672385918910476) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1319065) (lf 927831143905607708) (lf 1319065) (lf 1319065)) (node (lf 1056831) (lf 9297870665461944008728) (lf 1056831) (lf 1056831)) (node (lf 1826911) (lf 76974471397388) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 9076545766473557393434) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294652559497) (lf 3350935) (lf 9002920926362240368678) (lf 900812294652559497)) (node (lf 11879686285) (lf 1144008874291871788) (lf 11879686285) (lf 11879686285)) (node (lf 58829174317131) (lf 9298239963929923944478) (lf 58829174317131) (lf 58829174317131)) (node (lf 16913399980) (lf 134151224066098) (lf 16913399980) (lf 16913399980))) (node (node (lf 82209907429036952849072136) (lf 3309929) (lf 135253218738246) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 1116994973108994106) (lf 12685058213) (lf 12685058213)) (node (lf 7583965263) (lf 7600977388355065577518) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511255) (lf 84671522357256) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120407060603019) (lf 963877532305375248) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548349) (lf 1144052856904466556) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 9372062992111659581512) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663513274) (lf 1125976880844259340) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 30239724216359) (lf 774708756708950046) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515697) (lf 7896017195049270280216) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 10805690382) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 108861986488346) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1207006484530167821) (lf 3260743) (lf 13153894442) (lf 1207006484530167821)) (node (lf 105015105872015) (lf 1144009973803499566) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 9297978760649094119464) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200477232) (lf 17248600134) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 417819) (lf 3211639) (lf 417819) (lf 417819)) (node (lf 16577405111) (lf 1135017070347386952) (lf 16577405111) (lf 16577405111)) (node (lf 14027399313) (lf 9150485879449511854132) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371822294) (lf 8560036922513145774088) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10537361549) (lf 878296495538143256) (lf 10537361549) (lf 10537361549)) (node (lf 12685058205) (lf 9297870661063897497616) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356811) (lf 9372081016405773746266) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345000124) (lf 738668407033200654) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727649128487) (lf 1080953531370700830) (lf 57727649128487) (lf 57727649128487)) (node (lf 954875284611965122) (lf 9297870667660967264284) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 106390194915959185433296928) (lf 10335035418) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490077) (lf 7453232293481722200100) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1171471) (lf 3408207) (lf 1044942872669356082) (lf 1171471)) (node (lf 11879702701) (lf 1080971125033140276) (lf 11879702701) (lf 11879702701)) (node (lf 14027432077) (lf 9371900844932887904296) (lf 14027432077) (lf 14027432077)) (node (lf 8255365235) (lf 17248977012) (lf 8255365235) (lf 8255365235))) (node (node (lf 117659959279768) (lf 3416479) (lf 117659959279768) (lf 117659959279768)) (node (lf 8120639513) (lf 1135020368882270286) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 8043618185729653817398) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 8560172030501967134728) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14966579355) (lf 1135014318682636312) (lf 14966579355) (lf 14966579355)) (node (lf 8523341855) (lf 6862891440528599253016) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 9127075848) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 108861181181966) (lf 2105473) (lf 2105473))) (node (node (lf 128105521160359) (lf 918826693899681832) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 8855419025868775440412) (lf 44535120453701) (lf 44535120453701)) (node (lf 942187) (lf 1157552658589745188) (lf 942187) (lf 942187)) (node (lf 3227943) (lf 8560172045895129923620) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 40134926082057) (lf 3309875) (lf 1044926379994791974) (lf 40134926082057)) (node (lf 1342130966965354539) (lf 900827139401121836) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 119310502109321) (lf 7600977379558972555294) (lf 119310502109321) (lf 119310502109321)) (node (lf 136355549880488) (lf 1318954) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 927828394321764490) (lf 3490145) (lf 111063828348996) (lf 927828394321764490)) (node (lf 7718002739) (lf 1144014371850010678) (lf 7718002739) (lf 7718002739)) (node (lf 13893198023) (lf 7896107278036934131756) (lf 13893198023) (lf 13893198023)) (node (lf 139104664576213) (lf 6124958618387998687240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50029859676187) (lf 810737552788455440) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924949035) (lf 1135026965952036954) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901717) (lf 8043699252721969889338) (lf 8120901717) (lf 8120901717)) (node (lf 67627146502203) (lf 9224065668171392303116) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1351717) (lf 963859940924637212) (lf 1351717) (lf 1351717)) (node (lf 1056825) (lf 7600815246673852039192) (lf 1056825) (lf 1056825)) (node (lf 6376087583) (lf 17248124940) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 891797393312661530) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10403045515) (lf 3473729) (lf 137450094542886) (lf 10403045515)) (node (lf 12684992653) (lf 900827139535339566) (lf 12684992653) (lf 12684992653)) (node (lf 1486246157188972619) (lf 7895981175048344272936) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 17114734799) (lf 891820483057057825) (lf 17114734799) (lf 17114734799))) (node (node (lf 114908697059469) (lf 3408241) (lf 134153975529546) (lf 114908697059469)) (node (lf 1098981675520925860) (lf 918844286085726280) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436448785) (lf 9371900848231422787630) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 738665109035188232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073901723) (lf 1116982327450206224) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107771) (lf 6420151563962208682000) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 111060070252556) (lf 2072701) (lf 2072701))) (node (node (lf 161631833538599) (lf 837759151492251678) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105521) (lf 7896044216647034552344) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 1157559254183215118) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 9076707896060143026202) (lf 3490065) (lf 3490065)))) (node (node (node (lf 95118293049483) (lf 3490121) (lf 1044943972181000234) (lf 95118293049483)) (node (lf 855780697969049742) (lf 900818892459933748) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12249052440094493458444) (lf 7896107275837910876200) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1974481) (lf 13556596769) (lf 1974481) (lf 1974481))) (node (node (lf 14295670941) (lf 3408249) (lf 14295670941) (lf 14295670941)) (node (lf 16577388711) (lf 981896882039767116) (lf 16577388711) (lf 16577388711)) (node (lf 64327403610181) (lf 9371864822732938641460) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050111280234678) (lf 882780298319052808) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 121506572230797) (lf 819744752580083736) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091037) (lf 7600842263873569800208) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967399051466) (lf 88520082333708) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 14093889002893577273406) (lf 91268994875406) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 57727112224777) (lf 1144003926154002462) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 7822203199355556839452) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 1157562553523453978) (lf 2105567) (lf 2105567)) (node (lf 3440927) (lf 11006197796) (lf 3440927) (lf 3440927)))) (node (node (node (lf 43433863667727) (lf 3539285) (lf 13288128562) (lf 43433863667727)) (node (lf 11879686313) (lf 1144013272338382900) (lf 11879686313) (lf 11879686313)) (node (lf 14832738445) (lf 9372026945722454507560) (lf 14832738445) (lf 14832738445)) (node (lf 16846332147) (lf 17248993398) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261038684137005064) (lf 3539325) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 16711622839) (lf 981901280086278228) (lf 16711622839) (lf 16711622839)) (node (lf 1540295950055702615) (lf 9371846809433940754486) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 9445854497302812360888) (lf 8560199052099731406856) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12819095695) (lf 774708756574732316) (lf 12819095695) (lf 12819095695)) (node (lf 17114325179) (lf 7895909108658213191704) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 1044909887320236040) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 127552879132686) (lf 1056881) (lf 1056881))) (node (node (lf 101716168319113) (lf 954870334661230632) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 9372026939125384740892) (lf 57729259986953) (lf 57729259986953)) (node (lf 1597603) (lf 141298384584742) (lf 1597603) (lf 1597603)) (node (lf 3424553) (lf 111061680865316) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 92919001391241) (lf 3424565) (lf 107763280150566) (lf 92919001391241)) (node (lf 33538124898341) (lf 954857689941966892) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 8043735266125826129950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255266891) (lf 141302814277674) (lf 8255266891) (lf 8255266891))) (node (node (lf 1187857) (lf 3195235) (lf 135253084520516) (lf 1187857)) (node (lf 64325524299827) (lf 918836589504331834) (lf 64325524299827) (lf 64325524299827)) (node (lf 14966972615) (lf 7896161321232462676012) (lf 14966972615) (lf 14966972615)) (node (lf 136905641074869) (lf 7305550239107557474312) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3959676955) (lf 900809545336029200) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 1135039058432458864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901657) (lf 9150566947541339553850) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140443) (lf 91268860657676) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 160532187643941) (lf 1080953531236483100) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564857) (lf 7822194189957278826520) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 725164211931660302) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 891797393312727066) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155085) (lf 3178821) (lf 108856349179946) (lf 1155085)) (node (lf 26941189316623) (lf 954858789453594670) (lf 26941189316623) (lf 26941189316623)) (node (lf 120410416439435) (lf 9297942731852075089960) (lf 120410416439435) (lf 120410416439435)) (node (lf 17047617742) (lf 17248583748) (lf 17047617742) (lf 17047617742))) (node (node (lf 97316510998665) (lf 3506545) (lf 135255500439656) (lf 97316510998665)) (node (lf 65425170161715) (lf 954873083104755784) (lf 65425170161715) (lf 65425170161715)) (node (lf 14027448525) (lf 6863008549512073887796) (lf 14027448525) (lf 14027448525)) (node (lf 13798732086116386258998) (lf 90169080578056) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 981886983818403978) (lf 1144021517400522768) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4094009373) (lf 7600761199080276983824) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 9372081009808703979598) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020102025499227422780) (lf 137448349712396) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 100066833784994) (lf 918823944785068062) (lf 100066833784994) (lf 100066833784994)) (node (lf 1630403) (lf 9372026936926361485336) (lf 1630403) (lf 1630403)) (node (lf 1056863) (lf 141297579278362) (lf 1056863) (lf 1056863)) (node (lf 3424537) (lf 135250265948186) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112710479126669) (lf 3244363) (lf 15570108458) (lf 112710479126669)) (node (lf 3288719377) (lf 927840490224205876) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 7896125290236420390952) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 1044946175029739594) (lf 16174948529) (lf 16174948529))) (node (node (lf 14228553880) (lf 3506553) (lf 14228553880) (lf 14228553880)) (node (lf 3825655849) (lf 1135019269370642508) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771141) (lf 9371927873127721943092) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445145505848) (lf 1125974681820938248) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939724) (lf 918823944382414872) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 9371765723749927010320) (lf 4228341807) (lf 4228341807)) (node (lf 1126020867820175514) (lf 630578723279699976) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 140204578889919) (lf 9529802766) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 89464347826477860678565896) (lf 810740302842593320) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 179226167279687) (lf 8043618171436002656284) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105565) (lf 90163309215777) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 909817289648783396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1216014783430770703) (lf 3473751) (lf 13556596786) (lf 1216014783430770703)) (node (lf 16174686377) (lf 900827140072210486) (lf 16174686377) (lf 16174686377)) (node (lf 44535523106831) (lf 7379508371979579588652) (lf 44535523106831) (lf 44535523106831)) (node (lf 64329148440629) (lf 1157562558757945448) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10330573028833030774792) (lf 3441023) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 1135023667417153620) (lf 12416524441) (lf 12416524441)) (node (lf 16577667287) (lf 9371873831031705026614) (lf 16577667287) (lf 16577667287)) (node (lf 2056315) (lf 137448081276936) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 819744752848519196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 6420178589958019465240) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 1157560353292206088) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 9076842997451894620174) (lf 2105585) (lf 2105585))) (node (node (lf 128105521160329) (lf 1080956280485314600) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 7822176178857304195102) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 11140382753) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195179) (lf 135250937036836) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 92369178460297) (lf 3522871) (lf 108862791794726) (lf 92369178460297)) (node (lf 33538124849165) (lf 981891932693938220) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769480) (lf 8855419026968287068190) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16980517037) (lf 111061479538738) (lf 16980517037) (lf 16980517037))) (node (node (lf 26939175854089) (lf 3342691) (lf 111063962566726) (lf 26939175854089)) (node (lf 11363716799950966136868) (lf 963872585778118714) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8191291231262545068174) (lf 9372026947921477763116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117027414004367540) (lf 9002650693891923230728) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 87421711769739) (lf 927831143100301328) (lf 87421711769739) (lf 87421711769739)) (node (lf 137451705696443) (lf 1135043456478969976) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 9372080998813587701818) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 9395585036) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 94569275629730) (lf 1135014318951071772) (lf 94569275629730) (lf 94569275629730)) (node (lf 1548473) (lf 6862999526919656341528) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 88520215904270) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 1107970178647736346) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42334217805837) (lf 3342661) (lf 134148203626538) (lf 42334217805837)) (node (lf 11142112670088899641358) (lf 1080959579020197934) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 981897982089117834) (lf 9371756729744811786280) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17047339182) (lf 1157562556342026308) (lf 17047339182) (lf 17047339182))) (node (node (lf 7674566190327676371080) (lf 3277173) (lf 137455463252086) (lf 7674566190327676371080)) (node (lf 11437512784544570728498) (lf 1080973874818842696) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14027432137) (lf 7896044232040197341236) (lf 14027432137) (lf 14027432137)) (node (lf 140204310421719) (lf 747672308289945608) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164982626875817996) (lf 878288798956634136) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12685107373) (lf 7526983229984559317008) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 9372062999808240975958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 84671925010446) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31338833174565) (lf 954870333990141982) (lf 31338833174565) (lf 31338833174565)) (node (lf 178125984563269) (lf 6420178592157042720796) (lf 178125984563269) (lf 178125984563269)) (node (lf 761889) (lf 891801247240732698) (lf 761889) (lf 761889)) (node (lf 3375389) (lf 9224470999834437779482) (lf 3375389) (lf 3375389)))) (node (node (node (lf 918820095555379338) (lf 3440973) (lf 1108013059601661994) (lf 918820095555379338)) (node (lf 7583703085) (lf 963869287243235380) (lf 7583703085) (lf 7583703085)) (node (lf 14832738507) (lf 9298086847040151207976) (lf 14832738507) (lf 14832738507)) (node (lf 1990771) (lf 1126010965704917025) (lf 1990771) (lf 1990771))) (node (node (lf 14429905049) (lf 3277179) (lf 14429905049) (lf 14429905049)) (node (lf 3825639449) (lf 981897981551394894) (lf 3825639449) (lf 3825639449)) (node (lf 14832804037) (lf 7379535399074901999670) (lf 14832804037) (lf 14832804037)) (node (lf 136905775554745) (lf 1044909887320375304) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86441664369572614550798350) (lf 981874339165716504) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 9372080975723843518480) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 747672307484598280) (lf 6241869901) (lf 6241869901)) (node (lf 17114783967) (lf 1098956382189010958) (lf 17114783967) (lf 17114783967))) (node (node (lf 128104447402149) (lf 837761900606865448) (lf 128104447402149) (lf 128104447402149)) (node (lf 113263121064130) (lf 9298077833243826683932) (lf 113263121064130) (lf 113263121064130)) (node (lf 1777825) (lf 909817295487451172) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 1107975676205875236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 96217938927759) (lf 3440987) (lf 16375513138) (lf 96217938927759)) (node (lf 3691421747) (lf 954863187500105782) (lf 3691421747) (lf 3691421747)) (node (lf 52232104501263) (lf 7379517379178834346028) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727329169461) (lf 6124949611188743929864) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416393353) (lf 734170311808974864) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 1117010366271782998) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 9371927874227233570870) (lf 16577650887) (lf 16577650887)) (node (lf 68727732002907) (lf 6051171644292049518604) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 270361) (lf 900809546141335580) (lf 270361) (lf 270361)) (node (lf 516157) (lf 7526983234382605828120) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1157515273583230988) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 9224110711864247484442) (lf 3318163) (lf 3318163))) (node (node (lf 8560118005452542083208) (lf 783720904101576748) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035271) (lf 8043555122140730982430) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098088) (lf 1157559255793827878) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375405) (lf 882796790993469478) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p41673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x175c2e788d10cea19e433d8cf91976139406680cf08b62eb45ea817f0ade0cec62487830f8223940a087370212154467f91d78a763952624c7710eea340c173817f0f6a03ca468c3050ee21dd468187771a021dcc68287670bc20ec41d788d117aa05f42b7833b23ae1ce41c582e505ce23944768c49175a1e0c3c488af0f8e192c0a284b1096a00dc6778b57003a0312468c7770ee6189431383050ee21dd46818d010ece476436c88cf11a2235c3c187850f12239445887bb23ba2eb40bf80f7000e473c5ab91df84ca12d432551dd8ee61dc468287670196032467c8cbb0ace476e19a8738a3b30b9c1708bad019232ea8ebc33b0ade1b6439c91d5919e474e47388e4a3a3435410751cf8bc20ec41d780590189473633c850f0ace1b642699163119d472e1e191c9907e1f840cc51c7a23206b28e2c7df19d3221441e481591a623a23dec78b0f790c1618287710eee34043ba8d030bea33bc2fb8c490ee634143b383ab0c4e18948a48cbb0cf60cd440a83bb078a33e428785670e7223a43c2886d09a920563b887751a061ddc68085f519de17dc62485f30bc217742eb84e50842007406b43058ee22a3c54891c5060a17c2399c19b03f50c163b887751a061ddc68085f519de17dc62485e10be61774210801d175a145c173801b16ae12d41328181000e19d43b98d050ece175c1d883a5238e1a4465d833501ee1ed43db87830f0a205447287ab105a0a7439c873301520e4c2b78561006e0c145ea8cff19d204a40ab51c78ee21dd4681851705ce060433a87731a0a33e42b380f70f6a1e0c43584d2918b20dc46c88c4a38b1ddc3b986250c4e1dc468087751a0617d467785f7189217cc3b385dd0bae173c1d783ab0776116c1e2869b0d4633e4336866f0336153c1018cff00360ff45ab8501030212d48b38cfca3870efc8e0c5e9106e46fe46c8894a37b15bc19d814123771f1c3c488ed0e7139ee38187291cf546e60178138a36f00a40a391b582c604ca8d9c02b000943be22390eea3630fb48d7c1ab221b004c3f1878f91b21e3a3f6c7ed221a0f5a8d6c02f000946ae3bb87730c4946a63b885ab0bc9469e2bb812702ad46961b6812b02ed468e30386f4a343158c2c49198a30345ec8c0519f8a121db416d835d0d560e4c36b919da2da20b28cdc3b707c5463625f918ca33345ac0a24f1b8ee218e278acf1b04763c528cbc39d0b9e05da092c125000945962e3916509a9464e2e391930e9946562e391292327456c443518b830a15dc8c548f191e223cc4715191830a0d041b483b2a18f0e9c1cb90c6a31f01b40358b76a31b0f1420c518b8b3e17928bcc3b50972167c8c391790bca10c429083cca3130f142bc8470a30f15c42b983cca30b10c424f4b9b970201a45cd518390560e4a869c5e921a608328bcc4b922f217928c0c1b903f145fe1da83caa2bb45741c9517d8336080a8bdc18b031a07e28bcc3f9093d45de1db8004a2eb00ac02e51738ce21b1a8b8c7690eda2ee28b7c78b112531c63b4876d18e145b63c288d0a2d7171c3e088e71111459e2ae91669003239c40051678b12459a14dc355053545a60c2858100b6055a8b3c5050b8e134626891659112458e473886a911f1e2444785c6a2c3172c24f48639122218a8afc2d50d5e0e4c894915d9052456e47988f0a2af10c42a8429b86520b5413e839322ae0a6a8acc8e71029455e40a88e71055455629386f2a2a70c4481a4d7f8c161bd26bec26f068a066c6bf8d7d076545461378345033608c28a7c145053e1f0c8a6c8d3102d452e33885f0a293066c8a3c345055d45161a2826f0765450e25f83c5084145063e383930f1220c289fc249227b1d6c31f4def8eb618e26f6cded1bde0eca89dc369063944e60c582a103b6068289bc42b21db43b410747e58bd21f940d5513580ee44ce3d08844a24f0cec893513180ee44be3f387a191921e8221fc3b9087d1d463b485930ea144b63a986ce904323cc41043dd876e0f72895c7690b2e1d42894c7690ea1449e3b5856f07260514415912591ce1f02891c76f22431924885c393116622d441748dd91922372438c8f310e1219647988648e0f17841d883af00b2030237fc7730ee21bfc38087090e1e351a37fc7730ee21c1c68d86ff1a3d1c1e38386f91a31212688583d48ff32214424477d8efa1fe288fc23b042144760d5911b832e446687d87e2a22f03e406947818f021ff288ac61b085e444e8768210a1d343a41ea51118f021fb2887c7ed07b244363c0884a8f3f236c3cf510b909222143f551098bae173c2a850f3a1e617a242bc8c910ad441e0638e228fc31e043f050ff8eee1dcc87f51058332440e87d87f4a20317a43f2c7e511b6225a87fc45b0c4943f60e181969017433440550fb91b21f5a87cc8d90f2d43ae875842ca1a3434442b50f7815643d60148090a1e72274878c859085d43be21690e3a1c60efa876c7fb10b3221442c50eb90b217a43bf889ca1d3210c42a50e7885a43961e190e390a6438646c88368ef71fdc3bd87e50355437e0148004a1bb433c10850db912e210e46d88428ff31fe410750d98bd2434c10850d791921fe244cc8990bd143562f490d38ff243464648898a19f1fdc866c8db0fc9432e3328e22a193031c6e650c7831a093a862c4b104c617e432450c3836207ea860c3db082d) (ReplayFast.packedGroup 6 0xec401492249ab71bdc2a98d429aa746741c94d458eee3c6a69fc7710c6d34d60bf91d89a671edc46987aa8f1305fc46b87892409349e69c80cf19b1340e01b87770ee22c6c3b98d4b163a1d9c0028b5d17de05f42b7833b0c2a1f1c3c488ed0e722fc63b987710eee352c3ba8d490cf219ec69c80cd19b1207e3c5881e903723cc40d4b5d8ee61ddc028804f0c552d668b5814295971ddc3b885e10bae0ec41d783a508e210d401880330866350c0608157232e34cc5ad8bef185201ac0878d98907b235c41bc8910f751dfe01880048ef317e490847078316001230ac33b0289134633d91da88f31dd43b985e10bba13348d5847909a219e438384190c2a1a8c9048cdb0c96328473146158bba178420c87770ee20ebc1d58d731c76392c1f68d230ef218546289209040518563bb8775037617dc30a8e728ef31dc45658ac90eee1dcc00288370c4e066c8f28ca11ce51c1e268867908f246ac22084cd0eee1dcc3b885e10bba1de420b87071ce638ec7258ca107d62b2456580050efe37a441b819b0c4d20de2f085d7074a03640d1805b16ba45a23bfc7710eee348c0dd8567099a1d9c1df883d0efe1f7c0cb8195052648bc06b84b5002e2d62383c7750ee617842eb92270d36336c2f680f900421c1c0558bf08ef31dd43b985dd0b9e0eac1ce91fb0ef21a6c33692228ef3110471d8e4b23f637fc6a985f30eee1dd4306860f07ca06ec0f98de9077e20dc41e87790efe1f8c42087df035a06ac1eb8197032a094c19a919e99b71ddc3b9862699431ddc3b88ca10bea4862650c7770ee24854691464b875e0eac8be44d188f213443254b238f2e221a325d1ab0c962c8a615c0ab093d2c8e3b8877516462c8426685e10bae2fc623885d707620e948f080d29773171c435c7b711a6222a325c7750ee22c8c59091ab1a06133406944d189a21dd43b88b23164211e48d585670bc2175c1d8864b17e20cec002886b185603e45dc847100a601348ba8029232d2d76019847090d71dd43b885e10bae0ec41d78cdb000e3284238803310d610cc0188d991a6a03040358b5c99431dc43ba87771a9200dc029804d028a32845ae87c504be12d405487878f0e1eb266dc7710eea1ddc6a487670bc217742eb85cf0832349c28684b1177211c401b80292332127c2cc8d3497731dd43b885dd0bc21064693803310d636f46e083ed1ab5220e3c5888290d704243ba8771076210d40188d45232e043c615464b8eea1dc45918b210bc2175c1d883a5000a0144238803302ad13463ba877102fa05fc5f88bb9242603246a9867f19b511e68d584cd0eea1dc42f083b1075e0ed423683cb08f213440bf818117722d7400c80c489a31dd43b88479076a13341e591ab08da13442d985c10a0a144469f8bb910d604243b887750eee35243b385e10bba0ec41d780f901be0374062841f060a30ac5ae85f306be192a435c77108f21dd426885051a7e14445dc85c10b660ed426683cb235611b422d85d70b9e0ec41d2815717e215443ba87711a8a1dc43ba87771a921d9c2f085dd07620ebc07c80df01ba031420f830518562d742f9835f021e192e132864b02ba22b43cbc8f30f9513463ba877108f22c843bb8d492356116c1dd83b50ace1d9c2f085cf09a221ac3cb85c690d746ac1da83bb08b611e423685d707620e942da8e5b02ae21aa72dc7750ee22c842f085cf1cb6351491a8c2b0b3234d48d6849ea46b04b40024e5b8eea1dc459085e10b9e162c2c78d351856127c043800490d71dd43b885d70b9e21ac2a88d44902b2054436486b899a1dd43b8876722ce163c69f8c2b01ba034a3cbc4a7096a34d45ae849f00fa0012268c56709a11e362e388870f1a1f2c0ae4479899a46ac236845b077611042b387770eea1dcc3b383af074a19e428784d510d621b43c18785111223a439c873107120cec19c84790d460ab4118862688f31d9c7258e5b1b26185c23c842b10a61de43cb804688f311d423c85c6a4670ed41e6523181f22eea917c25f06721ce44728783115e191a916c0f723d60512463c8db118d48a61d881b901c60214914522b8762466c07280872453047c8cb52278eea1dcc2f5869a918b23141e052258056465a911c50105a2488607c80e8a43f012c0025207876a481a90ec7770eea183290dc02d000947168e283c0a43317ec63752178316068290ac5f718a1484e3ba8773019603243515211801a35c2907c7730ee21dd46a687771a9617842ee84211a5217d40058d70a41b1dd43b987711a9a1aac6a0520b8d3a033c34d52098eee1dd42f085dd08321832903c4e3079948163dd80f2a40747f41df520188220f228ffc3c323fb47140cb51fb8eee1dd40f4860ea3f3436c2f4514f82fa453a8fbc51701ed47d615681a2a3e71ddc3ba81df0c1d47c615a9122a1a317a4868842aa3df0efc8f6d1c5032947ae3e088e70f6947a63c388b2a3cf235445a884ca3cb1ddc3ba819b0c29473e0bf91cf1161478e3c587f2a3c3055c8eec0330009476605487ab239f1e143db80f49a0701440024b57878223468708840860b0c143b887751a061ddc68087731a0a1d9c2ee85d70c4e189446885bb0b82143c289851719f233bc5d683c509ca19d40658bd506761ce447280f90f06473c4578b571893099432548d18eee1dcc31287710eea340c68287670bba)) (q (ReplayFast.packedGroup 6 0xe745ad841f23e6093c6a24b5b827a1dc43b985e1075e0ec407a80c316be1dd46a6809b1a5217d490e8dad1ae202646c8413d8ee61dc45928b27027a37a4616413d8ee61dc45928b2724361dcc3b88b5b17e600dc04d85e1075e0ec407a80c316be12d413285cf093e34dc883813c90a31174016805e8f631ec441a885096b71dcc3b88b25164e2d7207ac7710ee6026c3ba8d4d01ea17d469485f718e6006c5af801d17e2001c04d84b50ee61dc43ba8d4d1776145c173817f0ece1e1607b87bb112222dc32340f58ee61dc43ba8d4d01ea1e1407a8ca10ee21dcc6518b5f0302001c5ad88910f761dd46a68cd918e600748fb8bba99b306ec40b4b5b81ea16f45f8809b0ece2d6a651c0f5000e1dcc3b887751a9a0ec42f083af0182006c00c8c7317760b943b887731a3634b43ba8d4d0a2e00dc5928b27000a01240258bf3194615b466c4d1b8ee61dc45928b270f4d340e2b48e3a8b7b001c3b987710eea353404d83b10bc20ebc2e085bd096a12b45af8d2d0182006c00c805900ae00dc6398bbb19462fcc1728cd9866e38ea650c0f517e2026c3b987710ece0ec42f085dd0b9e0ebc20b8ca10c9212d425384ad16be34dc69680c108ba127a650c0070ee61dc445988b524621ee46a887730ee21dd46a68c9f85ce47da5f8c09b0ee61dc4131826518e6006c5af40f58ee61dc491887730ee21dd46a6876705ce34a4289800702fe03d43dd8891013612c445b864297df1dc43bb863c97db22dc3d7c8910f5d2f6613284b501492c7646b88910f761f2e0bf80f48f4f0134002478585ca0b9c639801d177510d666d87a723561dcc3b88b25164e17842eb87cb09c611c400287730ee20ec42eb85cf074a0e74018843500660c740bb81571a3e1ca43c28bf28f971e9c3ba8773075e0e9435182ad04611eb633685f08f4f46ac0298b1c86ff138c069413d830201ac2cc80a50f4e1eb447988b50f961f140af837f02792ede4488b5b916e192258ec7730ee22c9459380048ef3026c3b987710bc217741d783ab0406107c63987791a5118560be833b0ade46ec30a4acb82fa46f2472c3b707fa0f2241ec17f05ce145c079883d0db120ae47687c791221f1a40bc7770eea183a23cc47917da2f6408d8bc888f311e4605810f1a3514e629c881706220c4c70148179c360c3471647c38ee61dc439447c191de057c3c5c78b0fa91e163b884790a7336dc6e7830f1b7511e608a810d18490286189820e81371ddc3b885e10bae0ec41d783a5163a2c6c681809b17de055c0508539242646ac23c8005005e2b2c060878387fa008223ccd030ee21ddc29c91ab16361dcc6a58b1d000a2b2c27184791a7114e61d28d030bae0ec43b8877701362fbc3c1815716361dcc6a58b1d000a04948d38d1d1cf6350a050c7831a0614e48d58d030ee21ddc58d8773163a1dd43c286a309c602823c2c3a51a060ebc156823119b514e629c8d928f071dc43bb809b17de1dcc6a587751a9219e433d8d268a731dc43bb85e1075e0ec468180c516b6175c1d2809b17de055c58d8b1d1ae602648d68dae87170e941d78231060b1ddc3b9862a81371dcc3b887771a960cec2b7817d0eea35243b385dd0bae026c3c187c111ca1ce439b86750cf234e40a0830521fe1392182c1090dee1ddc3b885d70b9e15548eb8d4281432b2c002409f867615bc04ec17d0289026e3b8877702fa1dd46a487b501362edc28b82e701e5026e68187710eee17841d883af01362d6c07c80c481371dc43ba87771a9214e469e850911121f343b98d4b0ade05f4681876701360e0416d830501b603e461485950b8e0584050809d1ab1026e46787710eee026c66c87751a9214e469e8509013e222441587cd0ee6352c19d856f02fa340c3b383a5073a0e4c5f880f90daa1aac18280db185216541ac85c71a3a0c74084878502b602846ac409f8eee1dc41c5826104ba31bc64f87710eea1ddc6a4876717e203e404f86d88a731dc43bb809b19b2233c41587731a960cec0be8d030eea35243b385e107620ebc06e80df18520c1416d835f07262fc407c80cd018a34e45ad850f04c2097436c8c6f193e027e2f9864a813720ac3e687b50ee61dc43bb8d4b067605f468187751a921d9c2f083b1075e0b846e08bb70a7216cc2848d3d01ba037c614830506be0e4c0b0806701822d6c04f87770ee20e0c04d816101ba30a204fc7710eee1dd46a485390a26348c2848d3d0b661ed46e08bb705c220ac3e687731a960cec0be8d030ece037406f8c29060a0d7c1c9816104c2027c637801d1ab11e1644487cd0ee61dc43bb8d4b0ade05f468187751a921d9c2f083b1075e1aac18280db185216542e3815b00ce02740608b5a8a731dc43ba87771a920b843b98d4b0cf61d9c46786d90f6a37045db88890be61dc43ba87771a920b843b98d4b0cf60a4c19d856f02fa04ec68187670bc2175c2e783b1075e0eac07c80c516b646ac7258d23194212cc10185c7031e0a7c40b87850f8623a40a08735021214e46ad4e4b8bc2177421083c501b13706170817d0a2e03ca681c7730ee21ddc6a587751a9200dc6818bb702fe145c1738dc10ee21ddc58d8b1d16bb2d7400247f18f7222d43f84e3b82fe48b26ffc2611a6920b61c980f5105a1ede46987b69bd336640024dc197de15bc30a91eb01e536f641683929b33) (q (ReplayFast.packedGroup 6 0x35de24d919a9ae700a405580609ae3070c0d64c49805e31226b6cd5b217e19ac8404d5b8cd2199c8414d5990861f626a8c6671cdd35363eb8194912b22542f44d4991a20f5a6a3c3eb16af2d5c1ea4d4391a20efa361c0e30d8603920d0c7730ee2068269ec163237134b604c80749a531dcc3b8854d0ce21c920c9c29903251e9641387a49a4f44c40d747a3910a1e8a691ce091c2e0fac7024d1f8da61ad243bc869116a21da68ec1cb0359346e1ec86b5108e232e45588ca91bf22ac46f4d0583761f9266ed0d5223d33660cc87d78bd246fc3eb4ca3909206ba650d0cd107123868e083c28ffb1fe41ec470982c603aa380c7fd0e26209c470409b8e021c2404d489b913617a264fd101035931260b1809497e311cc2174befa21e06ba44fc89f0bd1225e44b85e89777139c1ec4bb78e161c0c04d4b5f888243aa5aec7f704192d6e220842c9647186c89b48b387d60efa441c06b00da3002435c5e921b60f52347c68f0be1213e13880c0909b169c2804817820a035a20ec4c904f2030a20dc41b0bb610723f9c4b723091fc625f85730bc919263b786488fab131c06047c384b2191a3e0c6990af61d1a3ddc77305ea1a5437847a786761cda3c2c5610ed6163c0bd832f0e06046c1ac87c10e6d1de628d85a5097217923b3c6050c0e008a325c3bd095611422e7c5c7164605822dec11b0e0609f47d0453982fa0cb408a8140886b057429e88830fa90f3631183cc87c7142c0794145830200ec2b68144876305f419b803902890c163b585670cfe1ce20ebc2e70a2e171c43580f2834319c4393413d8fda06b204dc09b0ee61dc45928b27074a0e74002802f00620c7468f853922121f0a07bc3fb0c1903d68f683c0813736a407a87730ee22c945938775076217842e783af073a03dc0d0840701862d7c04d813d02ee037406d8d050d9a48346bb80992366365209ec13d01ea03dc0d0840707560ebc0eb81f9102d075e3b98771185a03dc07a85e1075e0ec40d0840701862d7c0358d3707b603ac0348cb50362205a04dc7730ee21dd46a68bbb0a2e0b9c07a80f70342101c04d85e1075e0ec40618b5f096a09940c085f30ece03cc5db87ba834303dc3b987710eea353404d81a10bee31cc04d813d075e0eac10187710ee6006c5af8bf10b7a001c3ba8d4d003a2eec28b82e70ece06043c241a1827a10d47398de70ee61dc41d583a5055e389414c8cdc81ef03d41e787730ee21dd46a6809b1a5212c42fa851303420fd442688b50f7248746a881d717760b9c07b41d78ee21dcc04d87751a9a34a42fa81a1243a03e46b841a18ee61dc4694813d0eea1ddc1d885e1075e0eac00380c316be0034639860d040504f63b987710eea353404d813d1a5248742fa8e62827b192c07681d701ea10d43b987710eea35343bb83e503420fec30781bb027a36bc6d180150f2a209c41f83bf0782110433e8cdd033618aa09ec77703421dd407a860f07f60f8c1f2864b01da1dcc3b88b27164a00140eb85e1075e0ec409e80c316be063c1ce8099060a3664616824f00d232d2182c1bb086a1dcc3b887751a9a0eac1ce8d891b2600543ca8827107e0efc1e084410cfa0c146be8cdc83430f8c32587730ee22c9c592800503ae17841d783b1027a030c5af87751a9a026c2ee83ab0842080463981a1033e17dc0668dad079a02640298d9087c7192c3b98771164e2c9400281d7013617841d783b1027a030c5af84b5030203d421a87751a9a1d9c2ee85cf073a47cc21083e307b6350428487a702ee047c09580db025a2fcc68f86cd1a8e0cb43bc809923411e9e8f9864b0ee61dc45938b25000a075c2f083af076204f40618b5f086a1dd46a6809b185a03ac1678779013201a465a81b118e606840cf85f7019a364402983cc87c747cc07a864b0ee21dcc2f083af076204f40618b5f086a1dd46a68b271a6e0f8c06e84ff185a01ac3bccdaf1b5a1b4c6d8464b8ee61dc45938b25000a075c2f083af076204f40618b5f01ea2eec00580091a5231cc3bc81df241e1e9c1ed8bef036248a432547a7a456192e06980d1078a192c18247798ee21dcc2f083af076204f40618b5f03021dd46a6851705ce03cc3dd8891116e075c0048c73013612d41328767075608042f9864883af35b409ec18f0ee61dc43ba8d4d0136001c09e8bf10ef2006c00c8c73177617dc17281d702fe145c3f880f68ef304f42de8bf1000e1dcc3b887751a9a026c3b38b5f03021de42fb8c73003a2eec17385170f091de63b8877316be060409e85bd17e2001c0c787751a9a026c3b38649116622e445a88350f721fcc0eb8c73003a327c5dd41d785ca075a1c5c0f9003d04f600380f5079e1dcc3b887751a9a026c3b38d29096217d428983f5109e224445b813d18922d7a09ed21d0ee61dc46948b25164e0ec42f083af018204f43d383c8827b026c3b987710eea35342fa84350bba175c71c84e51a761dcc3b88b25164e0ef43d38d2c81eb1dc43b985e1075e0ec407a80c316be1ddc3ba8b5b0ef218343bb87710ee617841d783b101ea030c5af8b5b0ef21dd45ae860f0be604f404d84b504ca35343b385dd0b9e351432481b11166341445a82db071623548c68d3b0a1e1b5c352850124192d763b887730bc20ebc1d880f501862d7c3bc87770eea0eac0fc860e96b717841d780f50bba) (ReplayFast.packedGroup 6 0xc4c94c52a1a3d223e294fc1dd03691eae05382e70a2e1eac94ec7b70f954a6e22090d0a533435c1084e778eee1dcc31286270882084c10687730ee21fec86b88591132368c32f852f0e4938fe7268e3f07d639da94bc3eb23dd4a56016846308754a4e43488f89c0b22642f490d719d208347028d23077d4a4687f87770eea1dcc2f085dd075e0e9430686270c4a183c20c846303e608c26a6c2191a9947b68f681aa9a870fac6a148d191a20f526a1cd4307a94a3e17786f2a51b030405f827500494a2e0ab834701ad4a262be834102ad4a1e3bf8176a50b0ddc0bb52838a4214641ee528187ca184293fc37124fb0bb4168527b812a023c93cc26b018949de0639064a4eb474c8c14d0584763412939c60b0d3d49c615c81aca4df0db418e526d867a0c72935c4730c7d37361a282670765363e6c78d8d076537266e68dc9076537be1248deea4d31b4c30151f5831647d20d4c2b90351499e36986829a0b34140cf92658426434a931c50101c9498644c85e910ae1fe43ed47e991961fa292fc51f0a0149763208600a4b7031c7925259818e3d7292bc47b0855495607c8020a4a70fb4754525199d20efa927c0c71f4549360ef81b4a2bb45743a7524b85e20802924c63b04f20242923c2a1242d49160f984070c214816902885aa487139c35b5241882245fa8fdc48923f548fe239919aa47b0bbc37843ff89120ffc1ef523b818e3f62681c3e5037647ba3edc47b1a051df63be87daa4731d2415886b29a07340c1ea52378a5e11046d1523584763a3221ac58f086935fe1f28d7ea4631844306922f85f21bc2916c1f70de148ae2628521082d48a60e18e88a44f43ec8fb5225a02e08ec7b150c58056051c479813301a6036418c831b03064312911c3e507bd1ff62f4847b0ff948760f382c3036d48660a68130a42b090c909c1e3036948460998185029e1792907c7a30ff548361df80450f3a20fa904c47307ca3c6a902c781041948061fe917ea3f70fdc1ef51f7838206528f9c7d3072547b6867820c904b05743e98824a3cb08ec0d751e190d2222a8efd1f907ad476e28e86f0a3b30bfc09851d7853206628e6c3b50be146fe07c8024a37b0b4417680e4a377226411d90d70419469e0e087e4a34b0fac1eb51a38476083270bce170e9d46860368044a33f0ac40dd81b6a33b0f943004ea587e63a928ccc1dd0339465e3698684a31b461c8c6518f82c602328c3c319230d4636337872d0e561d6c39f83b285470a8c0ed9216a313130c061518786360eca8c2c52b01ad45f615381a2a2df1c542f8516b8eb218da8b4c8cf23a61cd28afc24303b206d2235c46b2465455604c8044a29f0fb41eb4d7f9afe0f7a8a4c1cf0329451612c8dbca26f092c0da5131837206dc11981bb041a449e8818194a21319bc39e872aa20f08cc320863aa1b7092c62450c585e60eca78dd0e3085539ee3c08195041a39ce0dd82330369396e0158e4b876a001271cc3b5173538b63698e25912e231c35a4e1b876e2fc270bc88f11f538261db818b236535fe239842a9a0710ac1f2844107912fc60c58b9b8cde17c2479c02b028e04da473c3b72365236e31f852f17e123660a380d891a7191c8f4888a91930d848af443582f610d245fc17d2331075e0bf81d691770ccc8a748b58a22340a455c76b2399228e8c78b9a912305f489347c38ede1f0a41ec76d10790f361da83cc87c705fc1f1464b8aca192a3d3c76b0f4d13463b684d0910b1dd48d1483585e24512413c7751afd1b663b686d88daf1db436b414382fa050a0a0c17d028104fe0be813e8e9b1da43a6474f8ed21d3a3a5c7690e95028e0c080a28dab1db436a40a9830202a2052c181014919163b786448c871dbc32140f182fe03c2079c17f01e503be0bf80ee8e6b1dac39a47398ed61ce2398c76b0e611cde3b587368c8f1dbc32347c9906a1f223e9c8910fa5204641388108f3b209c3ce4795904e1e523cdc8850f351e4e442879290d322d44344861916a2182403c8b5100d200e45a880290eb234c43a486d91a621b240ec8d3103921f6473887c90bb239c42e482391ce208a43dc8f310f5228645588be8f3323243cc489d91b6228a3c8c8db0f21224e46c88ba911b236445045e9913a17a22e3c8930b8d222e44685c69113222c2e348879112171a418c8870b8d0e4e4188392905f20bc1c94d3f8eee34fa6f4c3b521bd056e0bd815a82bb05ec0ae415f82f6057a053c181014d05860bd81608fe7167c3f947c18ee61f026f3c77522a9213e0c4884e8fab06243ea4305866a0c125ecc18117b114e62b185389b9f1dbc8ef4dbb876a461a6dbc521231936c60c291a69b5f060c8d24dad897e46226d4c2f1229103160c480c4817f062405f40bd831202f2061c18901850f261da83c8818306240604157830a055a21dc3b90875368e30d842c9b331dbc86243c7876a0f1a1f0c3b707c10f7e1db83de88730ee421c41b5831a06d221ec3b908791bd63ba86f4836f06340db41b9831a06e20d9c18d03651bce3ba86f28de31dd437846ef8eea1bba376c7750dd9067e0c5819e833b062c0ce41a38316068a0bbc18302ed1d963b887648e8f1dcc3a3441d831210726cac3b52401364e1a591688fdf234c3f748338726171c8b78832905320a41c94d91872620d44194d89893618fa6bec163011d)))) (q (q (ReplayFast.packedGroup 6 0x1dc48fb537b838247ba9bcc6db0d394dde70383ed1ac143b66d1861b21d92ede5db8140a6eb166c1b3815ea6e70cec39a53718db6184a9b7c7b701e535560c48187037600240138d549ac70fcc1f58d62a6db0bb40db536b85e20ba40db5369868a0d243165367845a068a9b2c5710b3a15429b1c40707bd4d8600f8025098e213a906c44724194d7e1749216a6bb009400f851b098e0eca9adc26904da183a9acc7cb1a66029a9abc3b70772169424f85db0a014d561db93538a3614029a8c06906c605829a7c3b7077212e424f534d876a0edc2e685cb082d4d2e221844511114d261758269036208029a3c5210a320f829a2c22b044a0c929a1c22304520c923e0c3490f814ca6018849108750f2e1db83db26520f242bc83caa6831cec39346a3879a1a8a99fc49508754cf616481b8998f07741d2929f22be485c1248cc701354cee26380c2a673118c1168060a66f06dc1b882e90135331e66382f3242d331e00f87d5198d4cd621083e0a6670dec998c5af02ed4cbe2d087230ec94cb61ba8764a65716741d9851b0a320f2a994c7790b4a0f2c28c83b2a64f48cc21e83c90a42167c2b884b907654c1e2ce9306a64b111c1df53238b524a12990c1a305e2067a0f7c1ef242d4c7e1f983bea63b0264009531b83ba4c5298cc24b037141c683883ed20cd4c5e2bc83b2a62b067c1a29216a62713fc07453118d921b3c28e86f4a61f1e5441f530d87da0efa985c2f701c54bbe9778602a61307a40da53078a361fc2982c57308e14c0e2d685af0c7d4c06137833f06494bfe1ed849ea5fb06240c381dd003d4bee22083c2a44f489c3f152f98fb247da97bc3490c3a1f0491952f58c4e18a41a492f38afe1d1a978c3eb0c020f54977c7f9114d4bb62d283b2a5d71d4c36352e9a19a210c1eb86ab03594b9e31b80830c714b9628e86f2904f0be441352e386aa0b548c152e18ade474c89288010e6e050c1898220a5bf15bc01f92dd828620ac39b52db84be191a96cc5a706ea1b143b252d788b610ea96ac27901894b4e0e586030e0206b2968c51b0a5203a2967c15101a147ae8f580f2a59b14ac37a52cb88da0f22964c64d258e0de431b52c78c9a18ea961c06300be09c406152118c9a18a26e6c2c5036d026e04d8dcca18b026c862518d813646328c8c09b2421461e04d91868fe3026c3f8477981361de28bcc09b22f1462e04d918a906b026c41a45e5813646421d9c09b0bc90c9604d83b286470c8c1ca8324a523040486952658fc2065a907c44108e610ea5f5cbeb184548163be8198918333a446051aba3fa0f028c9c47307a944662cd83672325343e1b3874e97ff166c1b3883297fb456c3a74bdd97ba30440868d0e977b2ef45ff811517f9444e094831ca1ff17b4392812f0e4d434e0558020a197050c5ec90c98f0e1f1273bc1bb0c051ad644e88c70c06467c35a4e7185ce145c36b8e6f8c9247a446a4e63839606aa72ac313042139363248bed014d391e1f283d49c7f139c158813c9c6f0c3c86c4d7d805e35f2711c6670bd1346627f82d097d734640868bea9c2714ec18991148f631ec41fa4e05888e4342701c02b028e018a6a8c29311b135160e0813c9a7f1e8c3ef4d298422483c03b4c0b8df6302a692c02d08ba10ea691c0cd01c9348623d90e89a1311048744cc783ba00925dbcb5b0f7d2d660be8337007e2d625adc79702b91dde44988948df3138c8bf45dd861e08422ebd11308550eae0e181aa874b07740cf41a18cc217a204dc5dd0bae388c04d81a11ce219ac1d58e12873b186c869409b81360e941ce831f0df239521d7c61b075d1dd60e18773832a1dc688c81aa8e03444445445d78bae39c42ee86f99c263514119861b1ced178630d90d88bbb026c72a45d79c2618646a88d4504661ddc3b992650c4d0ebe902842a875718642f4889f10b21e0430c8d4504661ddc3b9820d0422084c5db8b5b0c55026e38092911cc6026c2ee87010bae43fc1d7867509ca4a4471b85e1082e0eac711409b8e024a4487f8d290eea1be404d8d3e8df3348c30c8e3e81371c041d2839d1a520c7c3ba85dd0bc243fc94884170ee61dc4663809b1a161be46844cc788e61c046948e371c9a0f5442090e1258246aa3bace051ce20ebc380929121fe38dc73185dd0bc2105c33a85d709ca432c7018d29075719d41dc87750ee60eac1d28e4707d639bc3698d251a4219fc66382af2192472601987069a530e941ce8d289c07351411987770ee6189c9328e029a530684694831c9c0b0ebc33190ff0e024a446a282330eee1dcc31286270882084c702486b87d621aa733c1bb004538de87f8e3699b747241df47018eee1dc42478636875f0ebc73346ff8ff20f52218c70104210ebe69f848f0ee61ddc31284310dee0e941ce83af063e1bfc66d84410cbe084c87f8d4504664a447024e6787721ddc3b98e6719b6189423192c31ce10ebe3b987770c4a118c66d83b9075e0e94962d2bf04614b0e1d783a517e208c2960c441077d347e3308d1ea57f062c2f852bd8426449e893820ea577474c44352b99b9e2fb45ec52b7a3820f02878d0f10ff54ad635988cb11354ace218854ea56313fc8cd5251a4a21faa957c61b21a14ab68e38194a55743340d652a9912e227430152a781c2024a874d0e908554a963ca884aa54706346f452999132) (q (ReplayFast.packedGroup 6 0x154c18552e9a60e10fa971c51f07b94b86136824ea5bf186c68246b58cc21ad25ffc76917fd23263b488c888f305fc23c512183024482469c18111a544660bd911896b315b45ac528787724a1a218c61908614646015919090c70d5443144af830212ba663d2fd198d4b5619492e2a59b0ed49955267a64e10ea8efc66124cd465e330919683af1db40eb455984ca1562896c2eb26bd353e19c92de95971dac5654bc58d2a2f125dec2f917791eee28b87ba83ff15bc9b941fd83fe0e9c0fe4d17805a4ce2612c6712259308e33892ea9833186c21547a78ade1e9a442c2f91109305e018937e98270dec9c848278a4e209a608c2fb2599303626492d498170dbc9974c09a5d2180a603c3f30781300e25e80c098030edc5fcc18d0be12fae326860e97d315942274559896a02945f693e28aaf15642e4855697cf0b3c0dc4bdd8a2617d436b4bc586920bd43a385d30de92f06133824e977b148c442471d86861c743a34883845a067a431c32905aa20ba416c26906e206c412748018f960b0440d87b28f770b9c36b44af865609746c8430b984a0c2c08e830b184a044c612830b0306061408c8bc088f3145c173882c861706141858bd7184a060c5e2430b984a060c60493b9021a1eec44184af07020c2c9e38be90a2e11e45f593bb0f4e23a43db87cb184a3024086818303122d149dc87bb110612bc1c0830b08f24eec5f587a711da4efc60688eb23d20d5c6008355180e001c0048bf9269217cc3048dcf17cd11e66128c09277204343dd8883095e4f1c5f48517030606141ad847906ae30041aa8c07060e06245a2832d02f218c45f384b510022ef43118c11007615b45ee88b70f5e218c44780a5089e11f431a8c1297bb06240c18b45100b12d49f14801896a00e4110880510021ebc45780a90c92001c00485f326922fe2441c18903063094604810d168a06143b7876b17ce308c30e861f1822019401d8d4e8f7706240c18c25181204345a2825704ca30045f386310312060c6128c09021a2d141328be7030a09745de86211822187c9dd8beb065a302c3d388ed0f8e0512257c183184a302408689c3138a0cb49dc8179030a0e8c2ec84af0b6616ec28585110a2e145460c8c1717d230349d993c908f236449e086f723be1a4c3a344af83063094604810d138627149dc8185095e0b6417382df180e2fa460193c308f21eec5f593bb23be1e9c47688e322b6220c2c98c190d7a345c9e28be6910706240c18c25181204345a28179111e12d43a68be70d4a345a3ddc5df074617643dd8695273e1d1a257c18903063094604810d168a0cb49dc85df02f206142f1882f1b22460c1c991e911de449441b93bf181a12bc970888310664eec2b6856917ba1f2c60b861d000e0f145f384210be64482441cc25181204340c18189168a0cb42d8864717ce4fd45f58737181618bc318888318254fd60c48183184a30240868b45030a187c1d88bbca5c305e4604832d230612bc41791e90f0e06240c18c25021a2d140c280a5007200ec5de8bdd0c424f8c5f344af8312060c6128c09021a2d141968185095e12d45ee8be70c3a18845f58bbd00724b82604cc250306042c604512184ca12d48904c1f8ac21cc25f3c183030a2f9c0868c1e9a2f177c1d4864d0de52fa66128be91a2d2fae6128183030a2faa5f4c183030a2fa29f9c02d08791ad636986b4a7e3187431b53ef88e64b1a9f6c64d0be24f9c38a8624904b1d4c9cf4317904a0c5a9f5c7d302b94fa68668289035d4f9e3268638a7cb125421f4c258306061409a8c24a7c7099432353e1a3d2191a9efc82b0285234e13284b511a54f76016846308794f6e0c1818901194f662b087030a7d4f5e0f9819ea7ab163c5db53d38db618329e8c6db0c1d4a5e0e19296a79f08ec1d74c2587360e8c1d483ad1b91302e60587030dfa3092605cc0b18114f361c993cb8f8e0502687c59b1a1d45a68b486d8a77f20dc28a93bea793177c0c182e305be2fe46018697104d4f062ef83a9030623f4477874d0d4a1bc433a869327814ece2ef85d107520e6c35c93b30de14f1e0c189c3138a06141aa835b180e4f0c23c53c5830604340c48b45065a177c1d487bb0de648f49dd8c230be619d439a88eb23d2373a9e1c5df0ba20e6c35d93b324794f0639a8c22a77f002c3e54bc5822e2f1215fc82910360afa9dec889184321d427747bd8f7a03ca5f4cbe9021a30829ddc10d0ade308a9dcc183030a061c5c1810d16e14cd63c3882ea3bf060c0c2870b0dfa2faa884c573221138a610c81949bfb4e9c99a4d6f87d6477a6afcdfd1ade070c6af4dfd8382073c6fe4deb9c520a646f553b782464ed62bb8156a7672e6c3b253b1804a030a9d7c2710189137629284e489af135c26e83b2a75b116c21e53aba3364c1c1ef53a9859e4c629d3c3e10972466a902c5e724094e9642784bd099218f29d1c34d2743099c118539f8ce21cb29cec43d096e10fa9cdc66f0e761caa9ccc89d0fb14e5e116936708da4bde31492f70c594e561fe83e0a727133406c53918b5e1d929c7c3f922fd109e1df842707a94e361fd8610a71706240c2805e9a330ea40c1839b030e038c68c80e4a7131d4c31b53878562039a9c2c183030e0b3c071538387ca06ec30953819ad20fbc730537f8312060c248808ea6fb0f9401047718382) (ReplayFast.packedGroup 6 0x55a613c80c0aacf0dc41368324aacb149c376516b892e45aaab1c64d2ac318a4312834d0af61d1aaafc51925d955762b885190b3a0ecaaadc4c50c51556632c8610aaaf031c7fe5555a2a21842aa9c4bd07bd55460c69002aa9f147436e9544aa9b461434f554b888e10b2aa4c4c50c4916160a98584aa8f184c306827722f55516375852b01d20394aa1c37305a1550617482ef0d3954fe191953d863e0db4099553b828e04caa9cc5a70e5954de3268636aa6b0bc417a8612a723293c52b83d114bd4c5e8bf83c90a324c5a341d3910d0554ce09885a3026d54c616686c8aa5f11741e4552d831a0012a95c2ad242d54a60a391889a8b0fb46a248c98b262322974c66d25d112160198484a87b1464a1e48d38ede234a890c76f224144663b49118aa4f06348a55525831a1eb2a91c3b9229518563b58614814318640504e558c323952a4cc033293151ce0199472aa4302ac01152e38a524b8aa8fc1470261547617982aeaa37152421f5519876e437aa8bc02d278954563378c00aa270cfc18e55118c3e1c9aa87c52f2a1b1cec392550b87e6073c98e550983864ab2a83c48f2335541614980ed01ad540e1dc818d173554060f481b6982f07cc90b44918062124460b54ff831a1dfe1dc877ea6f319b49bc54fd8e7618b2a7dc2b923c953e6326860ca52310549485281908643341ea9281035553de109862ca9eb07dc17e54f38d12189aa78c5190d9553be90b81a303b64d0a827cc07209d53b611993e6a9d7092c96354e98e761892a73c4410c59539613a80c2a9c7131c21054e18c9a1842a69c69d03de534a940c1bb2501537e30d9024a9bb0bac16854db804a0084a6cc27503f552d62318628a54f4a9c32694b4a9af1c94395836f0639535639d86a0a9a7148c37954d1837606b2a67c551061553367f786171ff1532ea6490550c2e4172a64c6190c3642caa63c5750c49123621e830b08be0eca242c485091a0ecc22f8543087953160dd8882a987101c75352fd8e5e18b2975c87109e14ba615692e886430e6c2ec83a306424baa816c6692059354e6a986d4a5d313849744c1787be305c8cd4ebd861e3af294fd2fd253d530633692e8a97f44a4994c1610f171e2c47e52e98db61a7a60bcc1709224ba499451ed855a47d490b8213037647b2a5ec6db0d8d52ee3348ff6a6374174335903aa53f4c6c94f81dd074a06dc90b826706e24dac19254b989364d8a99bc30f1f11493692681df242e4cdc0cf54b7a6d6026aa5ac49b049618ea972c2f525c952ce1f292c0a9630c341888fd2a95f3edca56c6671f7152ae840866120fd52a627f8d76a81f0b0ca0751e785ae12ba1fac6d723ce0fd2a27c467289d529e3e4886ea94b0664a51c7df1aff33a442c8d7f077d528611d83aaa93f13e4a4ec4972335526e41587a6a933153421e546b81da0352a21c0ab00bd2306a2185470a822302953cd770936092c98c9137292e51ac95354979aee126c1259319226e4a9c00d83dea88710fca21843ca92b093c31d549386e2093aa48c31120a5523e13c827700455236430888a8bff1dbc3b685fe963b2c743dd548b90da134aa44c79b0fbd464e8c990f6a90f11cc5dd5485838638a2a41c51b004952061679130a8fb51f439b5477a8ee2252a3fc2751805478e00f87d5004907560ea91e3117151f6471887b0a7d44d689a83d4a8f722742fe54798b42154aa3bd0e111654aae95588388dc31b8498650bd8cca19ac85e54758cca4032a39c54d087d23461f688d0a8e341f433590b8a8df0fac425883f07aa483c459504ba0963e94186906aa8db06e417581b4a8d709d4a2f54698156007aa33c0ab00b951960ee9136a61b13dc61148d191a24c32a31c3eb1d71518617881faa8bf06d40dc82eb040551767ed81cb1f85516e1f683d4a8b30084681801ea8af3d74a2ac66b1ee9514e0e181cf1d8951461358324a89f11bc1d9544d87ca139c1f0544b8ab21802a24c14701a5230601684570766121421d46858786230434254478baa15e49615445887e10ec2ce85730aa5510e2468456a31301748c48062a8830abca1fc34701a550f628f851b01a60124010543b85ea1bd2a1cc62b083a01828d5c3f3235550de8e08c06a357073c8d5541d868e0d14a0e83a1068e0d14061805ca86b073c0cb801528671e4c3ef54318b3e154aa17c33d055d50b60dd8196a8570bcc0694bff82f62ffaa14c15301a5509e22091fea84b119c05c8060a84711bc0a98062a8430b2ca0fc2490371507603184c300b94c9e1b4832488af115c993541b88020082a0cc0f901f6037c0db81b904d2080aa0bc53b21d54bb621f939d25d95056161930b036d504e1b581b8a8231d4c392540f83ca06daa06c187030a0342a05c2cf036d502613580c2a80f20fc1e15405845e089c192540382a61392a00c7530d914ffe1f683c0a7fb100c27a83e0a7f7139429280d0a7f315c42bc843c820b041401253f78c3610ba3f4c7e91a3d22a63ca88a8a7eb00b4243845708754f8e0768014a7930fac93453c7846606aa9e2c48f08764eac21f53c38da2308a9e0c40707c14efe27f83e0a7771fe46748426a7730a640cb53b399420f029cfc2131c054e4645087dca6ff1104701537387d64ada9afc30f041d4d260638f3ea6730ac4612532f8c6a1b3a995c2330c7d4c9e23083b2a5d7))) (q (ReplayFast.packedGroup 6 0x4dec1f283f316eb184472b4b7381fa136c0694b7189b2137c1d94b6f85f22db6137820083d7148c8c2402783d6562c0134b6b888e439a5b4c52501cd2d9e90b930103452d96293923c96c700c404a4b61836e09a40dc4b45a466105a5a1c51b21812cfe13a80c49667066c3504b2b86260c3c7bd4b298a3215ec1d9495386e603a24a5c6cb0ec9251e38c8c1292770b5413e829c91e3164c37e874d11e21cd23d8c513001a17ec3d880a6920312dc2bfc4710afe189a43ed09f215214ec7d3453f877247721eec4250abe221c0bcc87d0a7d04b61e88482825717141c883850b721924093d2a10e9d049607c8125024e05f40bf817b16c203845b7837312720604594893b000a04ac5b182710096030460187d50b9a130c5b683dd16d205dc5b583d1006604b4720842516e104ae0bf817d024a24e449d817b16c23834093800503022ca40bc84c7120203041d0826b16ca08145b3812b227524060be817f030204945948939127605ec5b08127000a0dcc8d9804d005a05dc5b585a30b5a2dc45b684251b86031c70e417982fe05f40928939127605ec5b08e0d024e03845b7800503022ca45b4802504ea20b45b2820516ce36bc2e685a30b5a03045b88b6d07ba013401683d116d61094720412782fa05fc092893903022ca40bd8b61127601e40024125824a0dcc0938901068e05e41748325129602c44a9811f136209c47069589128e05fc49f495382ee17240ab494b928e04941a3817f03023834ac4837302f20ba41928b3925e2254a480c947024a38340bf818112962cac0c68b3306822cfc5a1890116892d0e59f8b3306822d0a59fcb3306820e844a58947024e04941b98e0d02fe060459f882d12a603042e6893f168f047c0bb4b3f928e049c8f14b2b928e049c0928b3f16562cfc4a58947024a38340bf818106822d0c48088ff168b254c04280049687252c4a381251c1a05fc03f8079127d2cfe4a58947024e38340bf818116660e841a0834f2926254cab480c1098618aa599c1251666252c4a3812706e638340bf81792b2655ec192811f03a60e341358b3984d2007a599c947024e04941d3839f05d6478c595c1632af524fe0e9838d871a24fc0024953965e2cb41028b329297251c093812506e605e41a592f1074e44b4118494781b60492093c12501b605fc0c08127015600a448088ff0009049e092837302f2049c02a80b700ae251c192834f0c59251e7068125024e02dcac4804900aa0dcc0bf81d3128e00141c682c3049d251e863893f928a08144a4438d928e08144a541d392a2254c0024127824a0dcc706817f02f20604aca801f165a0bac4168b2f040a2ccc09085e5266605dc13b85ad0c7904960bf80f902f604940e9802b071904960bf817b01f22ce48968181165604945ba827102f20d2c1928375136224fc49e81d3235a4e92092c17b02fe03e449f893d03a6383459f812516f6049cacb4b3f84262ce4706912d030205ec0bf80f9165624fc49e81d302f206741a389b116ee08140928b7a9673074c0a48b38824f049c4164b3983a603e40bd817f127e24f40928e0d03a603e40bd817f16722cec5ba8181165624fc49e817916f608145bb89b105d62cf45be87d5024f049c8dc4b3d87ca009259dc34b04612ce60c0817b02fe03e45958e0d04e209ac5ba8b77040a2dec0e9817b02fe03e449f893d024926c61b894508fdf130c23845c384e208c2093c1270009074e07c81d302f605fc1c6c93f127a00120e9c1d31c1a05fc0bc818102f600a41c680f9165602c403d8b77040a2dec1a0932725110a7e474914d053d0e360e980291c1a05fc0c0817b0b862cac59c834b1b260e3459f45c383a600c4014817f02f205ec058807d0b860d2c6c982311b62055c89685830bca0c941ba87290fde2e045bf8b83170e2dec3818e5e8fdf005c06492168b8705ec0bf80f916e9074e07c81d2874b26bc4d88004871b06040bd93b502ae03240658b450b062cec5a18b47071a44ec59e438d8cfe170c2df838d071216e40c087030e6a238c474887b229a21b414e84d5061a0ef46bd920d27b1074e0bf818102f62cac0e9834b00aa56642ea815683a706040bd817f165638342e28391071a0e142dc8179000e2dd4ac38b7b040a2ddc416837104d6093c5b981a5074a0c941a38b790322074c3f791991b6623dc45883130e9e4b6c5c4863117090e960bd817f16ea383417483a516f206446d9830d1bad566e1a0831cab3301544275597840a2ddaab5c0572ad5397e2128e5eab2b007c17592f0ab270484944d28901ad47568ea86d8aad31324ab4559186e20b42ac7c1eb033d56361b994dca5e30d2c192826f25e1562e138819eab130484ac3c34122754bc6138801e9033070c1f58d4325e20f545ab84ad1082212c87d888d2222065c30181ad03560cc416d867d04fe0a7440c91e90f854c9e1749326ab0b194497a55838e764e6c39385a10ae21542ac0c249267955fe3c98ce9002a0f04076957d899a035a9b0c0f926c14fae2cc93eb072555ee06880d70afa055aabcc4090c2144762b885a10765078e0e0911c8367090c0f181b2aaef3cfc7b6853b1ee955d67d190990a76423aab9cf7d1ff214ec7f75571a05e3e1429d9024aabf4fe4aaf556f85e6038a414c329105155b62c18156903f207c47e556b8b02055a414c2dd1051) (q (ReplayFast.packedGroup 6 0xeb41cd83c90ba206ec6d491751b1e026442885df0bc5214611d8e0e8bc701d489781aa8bbf11ec22d8e508ba3067c31086108307369c6b48df9079e177c2e883a90312060c0c285e3075a39849c0841f0402072c5a58bf5013201ac6c68c4d10a2127a190c18b22960c82486c1890306061c07180e5003e0ac427381f312192d0628b8b3785ce1e2436a430b86fe0f3c1858b7a956b07040d5430b8306061c07180e50d7a139c158938506fe0f3c0c28df9156a0c2c6b446c3966e0dfa348c3fb22fd0dfe0c181871c8a0dfc15880e286ff34640c683b7030a061c1bf85d901a6503434885f08bb3177c2ec84e5030a061c069437f9a322d04735818d076e0dfc1d48183030a0e8c1d6839b030e031c0728dc909ce503406991ad0a7e00142718e511cca0abc70786c30c36067c0ef8e2d1cc12dd61908183030a0e8c1cd8b85063e00cc09843218ba20c821bfc66906fe39ac6b48ab58306061c07180e505620b3c27384ff1bf239140c48187003e00840dd83e502790dfe3328e650cd239ac0c18185030e038c07282b1059e139c27f86bd1bf20c2e1bf8e45000e177c2f184191c660fb409e81bb0396184c7304053956a0c2c0298b8503162df48a54b4f8ce24afa5a0c183030e13fc0724ab596822dfc0178ab49683014c18586c316fa1c1a55ac30b16fa1c1c02946c38616014c3618183030e038c0298003170a2fc455a88bd030a061c4168b4f242d2ad659b830b0bbe0ea40c18187118e2ad47218e5d01c603945c282b1105a139ca8a8e590de2347c5f58e56956b383c1198213165e2d0441687f51126014c0c28187156a50345a7c0d3052613341d485df0de239ac732919717d639825a0c183030e038a59bc3cf16f52cbe30d820c8d872dd40da430b8616000c02983a903060e6c0c380e305a21b0c95f4b238da64b4a490c44121d924361d48189075a061c0dd820126fa04f2451d0cf23c90c2e0c48183061602345bc84730466228c68c83a9030a0e8c1d6839b030e2dfc07180e5026204cc15884e705fe14bc88a8ded17de381a451c30b1a32390c6fa8e0b042606240c1808d16f208cc239890d0fee060c0c2820b05fe04c4451490d8306061c42190cd07b206bc273938691472c8c6e2430b9a32084c1cd8bc112420c2c7218df51b4a08ec4868dc511461fdc591c20b061a387a451c23b0312060c0c388a2921b0c2c6d289211bea08ec1098183030a24348ec820a921b0c2c6d289211bea08ec68c8e4307362f040c48183030e1fdc451c843219a47940d582b10376228c6b280e709ce0f5c007800d165d228e0c48187003d0c2e4908d190ba2178c24f839b1782014c0c588a3061611049c58d79088e392c6d0430b80a634641cd8bc10ba2178c24f89211146084c185852f21da0bfc4868d97061a367a486c183030a04c2185c183030a04cc18583a307360c72451c2130312228c23d8df304762c8c48687069647186c8d187fb10b208ec23d8183030a01ac5df8b23085a110401d938b1b152c8e2978183030a044c0998dbe9147186c1098183030a2cdc5a088a316460ebc17f823b02222e22451cb41030e060c451821308824e2c01d8d811b16468c11d87f7108643345c34b41830606145e6806917852cde30d82130312060c0c28b4f16822cdc11d823d1be6300c220856d271636042238df107920f941ea884521ae215c107842f02160cb49ea4c038306061459182ff021a2e260988db4924334642e885e3093e0e6c5e080531c16381c6ce8b891c0e11ec0c489210e0d2e26601847b030606140348bc3045a360c01d8b89181d300e23d822d03122d3c0c28bcd1b0600ec6538b898c4218ea5c3c1ab1c8e35525c2c5d1074617641cd831f0a9e0c2a5bfc5d1074617641cd8b7e96f7177c2e88183030e498a029c3ad074608c40298189030a017c01585d10bb215445bd4b83a1e208325c0c23b0ee9014e02983ad074608c42368e3296ff0c74a674b7d8bbe17440c18187076e038c07282cf0a012de60c48183011d2dde3389410850b08cc105405380a60eec1d183ad050a08c25bac19b28192afe11d81aa956b0ab4a064053845a014a142c5df030a17640c3940d01a60ab4272405380a60a1422084630c422dd2142c3bb042611042e885e30bb2108c238822d0c42014c1428b77156a37546ee8abf1b36127c23d83af046618ea55fc18903062afa55acb77006e06240c1952d16f22ad455fc24b01192ad62f183bb0bbe106421185d10312060c24f863b04662df43088b7f136a246455f8ab500d615625bfd3771ac60ebc6d5847b1c912df60dd81b123de4ddc30d913096f7177c2e881830746178c1cd830b23220c725bbc18d22ed0a162ec85e30776108c23886210c4608b4109844107362dec5e0863b08e60a146e98dd5279e366a142c21307520e8c1d6839b16ee07e41428ded1ac24dec1f983e50c223852142c61b1646306417f8853061643ec870852f03320f0c87984cd0526197c33b82850d42389a5bdc5d90bc60eec211847100a606240c1808f0882178c2ec83bb084611c41168053042611cc24d93db04660ebc6ea8b7707520e8c1d6839b1ac237b49bb937a96ef084c5bc4b758426377c5bc8ddf16ee06348bb8d650776177c2f184191c860fb48f781bb039e2dd25bcc189030e51625bbcd651bbe0ea41d681f91bea) (ReplayFast.packedGroup 6 0xd146ef818b228e0e9c17994290461027e1a28ddf10be14bc04f85851c1d027e1a285d30b92062c04f8c0f0461027e60f817d0c42377c1a285ed0d360bd442f86751516174c2ad839904a209c4133826f08d6118430886f3013e2bd458b876f096a387c31c86b91601027e04f87c50f8e1e1c47681ff0dee1c0c18f89df154a2a4c25a800d015111ae498809f0f8e23b40ff86f70e060c7c48944619bbe2a2c1a2885f0c42307c133826f1be21184128839902fa16042978675000211ac04f87c50f8e1e1c47681ff0dee1c0c18f8aa5026e12d46fa80a888d7377c23586750baa174c2e4855b15ea2c5c3b784b51c3e2c0431d8b4307b64f442804df184de099c138817d0cea156c234861515ea2c5c4988a4313f61dbc25a8e1f160218ec6f88ac50046184400685f91d1137c62ea8b43162e174c2e485f327a24ae4280806d07b62b9260fc6210b02217c2978675068a174c2e4818b181e170c118839904a2307a42fcdf110be16042b9899290bf0d142f68ddf0d3619d4545855b000248cc707815300be034c4c589830c4a385442f897e9be30d142f68ddf0d3619d4545855b000204ec0698df1161a2bd42b98dbb15aa383c02f86251c2a2b1442fc50d077a192c26a886d10bd38562ea85d3003218142104e0f8316383a6f8c61515170d142ad818b006e170c118839904a20e9c13982af0cea1d0c31285810ae6307c5458b07161a24a419d84b51be21ce2545c345006e45440c585c304620e64128826704e60e9c15786750e8618942c0857308be307c0be8ddf01a6156c0008113159627ec57a893114862c5c25a876f1c2a2a2c0d38e1d0266387c06e8b009c3f1624282948b111138760c6831d221255c270aca431262000406d808d0266272c0348f3e983f264c4ce8903132e37b425a8c1f1be34f844754ddf831615e42bd8df1006e377c1a28e0f8c4a381e13982309be313846f84df9800e1f2a6f8c18b019a15c42be857b0af200049fc862d0c4a0d148a38da9072e0b4c17a8df11c0e37e44af8965013e1f1c47687a70dee1c0c705c31f03a5381e5858b1f013e1f1c47687a70dee1c0c18f8aa69bf305f42ad85ed0eda145c6fc8ad5161a27ec70386f70e4a1cac18e81091be618bc5724e07961a0634000818b063e04dc55495732ae20cb40e08e3a9bf347ac04f4df58dee06340c587032ae655c40e089de9be3156c2f68993133a260c49c899b0ed605fc28b8ded1be223a439b832f12f60c7418f81090e4a37cc31789869be7162c1eec4a307b937c628b936e9bdb1bdc381831f12f5377e2bc857b0c593776a4d81409bab14e40a08a090212374e1b6926c9ba33b1c77d82b91dbd357e2f9818d031604946af8dd1039635726e4c2e50bee1b5a6e2c52301a9370e13280a69b7f167c1d9404b81f24d84025801e809f03e4068804f069655ea6dac003000217c26d9c16301c936be10c81989b5704cc1a0831e8d9b182c31a86cc9b4f03e40724431862610c2405c2b9035e202c1484da583c207941924da19df23ae414c8ede9b3f12dc6cec4090791366e2d283c9096e35a26cbc3b703164f5c0f9921f1b1f101c0114d8d873e0bc4abd438d8a321402024c1590b5a020425e933302ee4a141ca839707320dcc1b680c30182488407c838d00060124016943d01a2034c9b2849f07662ca427084ff0e520abc33992be9b173ee41878f9a9ac708ec694438d897a030c060838d076e1c1c6c5438d897a030406184e701f211cc04b849f0772358ca9680050e0e346406980d72b32054c8c582af1712147433a81fb1b1a17cc1c681d3107a2a9a1c6cd8f071a081441e8a229b1703e46c5815301a2034c27082ae9b1f252441e8a409ac7358c21e805701a5363682683d9108a1e840398f569b1703e427a83b30802554ca0d4d83a21e06aa6c0c4b9098a4e22558caaf156217c26bdd3f50a820eca6bcc33d0649014e02994b69363014c4d84d6980a64c5a5b8c05316e12ca60298b289acb014cab34d6380a6557a6b0c05325d93556029911c9a33014caae4ca780a64c9a5b3c05316cd30de02992f09863014ca774c0f80a6513a601c0532499121602984849183014c460445780a6115a5fac0532a2d2fc602993c4979b014ca0244d780a6135a5e1c05327552efe02993429717014c9a24b8980a64d725c3c053260d0f2e02983ca970b014c9804b7f80a64b325bec05324cd026e029809a96f7014c8c64b7980a6461a3f8c0530fe11de6029877896eb014c8bc4b4b80a646a241ac05310690ece02983b2864b014c1924b4987ee243622983c89147116c919485180624f923f6c059275d1df61128277033d1bfe017816b24f51b0e0cc948922a9175e30d85d68bc700c499f45d984321df471445d188f61bfa1d6c4471b45042e08580408753216c60c43a383820e6e88681ac86ff07040cb43218fda06ba185cc311692002c5c54189986e317c0378bfa830f086490241859146447a029c0531c41060e22d83c880a70ea41d1837f06161b0c9c28df90bb20ed4a0682af031624346b48321235a369c0c185d107520c2c1d185d9281a0abc0c583b506fe1b0c9c28df9121a0c848d68da71ad2061c0c280d307ca0f140c4819f00a652645ba4189875206240c283a3075a0e6c0dd8da922ea21446c785df8356026488645d187520e8c1578189030a))))) (q (q (q (ReplayFast.packedGroup 6 0x156c0c6818b073e07ec2f986070c12266c4bf85130a72044c4ce453985c2134433d91d4860f027c4b9809d0ba617242f680010316043c4ce86250c4e15e42b98c0f04de1a844c58993046219fc19f872b026e25ec7da8703061a422204ec09f013a044e2bd80d8821f15ec70c409d813e027470c85790ae2043c0898a6b12e6275c19d817d037a06fc0e183070673046c19f862c860f027c535876b0ab617b437b87250e6e23ac47791e91b2208e451486310c8a299210ec31d02120ce2089c10f1c3215c42bc800127f202742ad8113038618b42ad85ed067e383c08d80370dee1c941b7831d0c4a042410e8299052a14e40a186150f7e2b5458688650c6218bc521830715c914e6312855b133a260c4c9873711c62194318862f12e2261c183c23b1bbd0876312855b043a260c4c9864d20f218bc2128986843b189419981430f8e23b43d38ad5161a19343179079084a2b92089c5ed13f625b419a81130c5a0cfc08d86f70e4a1cdc1b788ed063a1f1c084814282370004a9f4113806e086410e89d0821f38642b8809d013e17b4000872b026e043c4eb89fb12da277c4f981150e063e8414c811a821f15e431681bf037a15c404f855b021e29ac4b98a4b067636e41818306821f15e42b881bd037e000409b8539155225ec5508a97066a043c14c8f9b022625ea087c17d0ed617542ad80010e72185456588ef006e00ec0878d9112260e9411c884f00fe28aa29cc0010ae204dc2f6872b0ab60ca41838299061a0c3c2708fbe860f000409b85ed0e560c1c29c876b1b72264c38187371c5649d26dcc76b02fa460c8e991250f4e0c4c0a04539933a2c340be81150a7236e48a04ddf8b160c26251842509010c1e18383091f41353e32686248237062c4fd896d02361854084830d006e08644ef89d115170cfc18e839904610ce604f8a5314d60cec2ad86f70632353c3d38a0311da383c3e380370285027604f818d0672027406c80c709c2404204ece150c5a02740c6900c813b084c04f830d05320274525803704390ce604f85ed031a000419c8a8b1bbe3854707833f1c3215c439581371f123e0c1878e1d8532292a70cc09f01b1385604f8dd49bbf027c3168dd58af20362545c037013e174c2e4818d0002303c0318625042608bc139809d1f0623640688571026604dc1b680fb0649027604f855b053229ac4b9833b013a1f1c47687a7061e1864448c20f0fea43ec8eb4339813e063406c84e12055087619f8e0e823727ec565896c813f377c2f68a8b02361a6c17a8e1d043a442419e85730e4a0dbc192809f0ca2189a10ecdd51c3a15cc4488ddf000238ec09b8e33006e390410e83391c3239143818993007224a4723810d1386034c999808100fe3854328863a9c8f38742b98e411c32391438188911326046c33a8aca9c8b224470e85731baa38ec7198e41043a0ce400081370bda2a2c6ef811b0d362a844bd80391226391422f818b2ae608647c84e45954200dc000810f074a4ccc609807f01021ae435d863b01d203e46064e19912238742b98dd51c7638cc720821d0672000409b818b1c8a3864550897b0072043c48983a5266641740408219087e55ca70ccdd50002224470e85731c7604dc7198e451c8e031c8214339800204dc4d08b11155a04543818e44843b39044488e1d0ae638ec10e86fd0df62a8210ecdd51c820ce43b58e330002224470e85731c7604dc2f68a8b1bbe046c34d82f50cea027c2ad818b0e6a23bc722821d1542417410c845f2ae508762f6869b031a062c1ad8e472aa238647e9821d023a36444c981bf0c4e00e44f989290c0e5362723c18b04320c347f04e4583163e4c10c8f7e9c832a2c70e8573161a00044488e3b026e2aa460f899c9c6700044488e1d0ae638ec09b8a8b1c6626745548c1f161938ce7208001112238742b98e3b026e174c2e4897b13261c0c6078e329c8714142774e41823619d430a4e339c4e3c826eace1d0ae62244545809f144a3754719482b905607fa71dc0011c75375604f8a8b144a22444b7833b1c3a15cc50e85ed023619d42ad80010dee442439281ff067a0dbc476831d0f8e37540994e33800238cc5048e3b867a54fa719ca1d12de000417f81150e0604dc7dc4e2791563c9c1868f0e91570c4c1878f0a91232a2c04f889082372a2c04f811b11231604316411b9156046c0c58ddf01a60bcc157833d07422a2c04f85d30b92000470e8573161a04dc50e8aa1181e06340c58e15125200e412e8f0d021a270c07c80db03f22a0c4f9835505ae224270ac5d51c29388608693cc9c3b027c545862c9c2b03e40624df582c604c2455c11b1516027c4c985730c59123603489708237062c6ef80d305e60abc19e832707422a2c04f85d50ba617242ad85ed031a0004297872b026e508c2469573115625bc4ce897b1bea1dac381811b0e6e25ac47780f901b607e4062897712da240c1aa91e6915717b46ef852f03160bcc157833d15161cac0c685d50ba600042e4848d2ae255cc04f862728460e8460f8a091bea22ac326943a9beb3e446f8c2191e19307e08a8b439b163e42455c18d0002062c0878115074a03e406d81f915522a9c54e8a7313be0b6c0e188aa9517377c0c583490b061d0c42fd42b055d161650883bd142d11ae00e917a88c300e401d8a10813f11843a1809e88c3) (q (ReplayFast.packedGroup 6 0x39aa6ffcfe1013a0ecc06880d707be17b428a8fd321823af40ab80371f421cac7328913153612a46ff4e659d963b5c73281c31d513b5e188830d1dad3af62f6818b028e08c475e854b0e5543060688889863a0484071456182fe276c4eb89eb13c627ec4838515094a1dac19a800b0f961ed43db9159111224ec2b089df222627ca830c3df20c141c64f589e307a227c27f0c009001e245a7edce410dbe1ba437582f905ea0bbc17d839f074e0e5c06b80d109c61a4ca7183df1fb63f84830c5cd0a0203a27f0d4e30bda03140a38055063a3af43958d550e4d3f6e068894f129a250400083df12aa3f4c7df827d018a074c0a3831c9fab169c3924fd39ef23dec7354fbf8992130c3124fa19a3203a275ec31f1d7a29244eb8a4b149e003c7328e6b1d96070c15c8efa9d970634aa8830f1d9539ae0c68e6a9d7b3af44ed89e313be09f47bfcf7b1db23b6c1f58ede9ef741c41f783f320c13de60c58eaf1faa0fbc7ed4ebd831a062c75e8a0914e62a4c0c8800f1d5e3be675d82b91d553af60c6818b1d7a397c007827d141a0644a2e4ebd831a39940c88a0704fa39ae75f81c31dbd39960c58ead1d7a3aba730c9d3032227fa72fc9db001e29d272ec09d1c560eca72cc0e91caf16a42804e5192fe263c1e889869c930cb40868bb69c8f020c8634e459282069c4a44e4185f60be437582ef013a009400f84c7076638ce0748e2b8b52038a631cc630aca315a57ac18d05d62bd270cc277013a06340c5851f05ee0ecc32981fa9c2b0634a6e478b82ba1e2c3a6467d8b2a166c58242e18cfa0b8436a4ded86d249f26efc00106460dac6d54dd58b4e18fa6dcd2e10c6d353e3f190cd21f6307e0cb8287112d2cae07e83b295eb0dd41684ae384d2093a56acb7122fd2abe38b8624944b17b49f88724940702741f083df0b4a267624483b293270634072927f01d525ce0c6818b000e002c0048a4f13ae182c0fe495384761562467d1c50331213e71a91668f8f12dc03047c5897e130430647bf820e034a33dc18b08360ec433d8eb11d660fac2e0467b831a062c1d881cb1f8a0fcc2e0cac10bee2af21d8c9f713f217d44f1415384de45ea08dcae307a22b02089c95302ed027e1a1831e813b054c2bc857b013a18b40a9857d0af615e42b8809f0ab617b419f811b0c4a383c37b8725006e0dbc18e8109022618bc1d88987133a260c212858b066a51f21d8c11302a615ec2bc809f0ab60ccc0a187c50f8e218447687a715aa2b9421284a3089d044e0a9857d0af615c404f855b161a264c19a92dc813b00040a993f90afa15ec2b8809d0bda062c09b872b0cf62a8408783b11f960c447bc410f83161efa04fc5c1021e027404f85ed0002062c08985810aee10f4530814b02aa535cab94113813e044c06c47bf96560ec60c58fe129623dfa089c09d013e17b4000818b0ae215f40898a4b076204dc395830d061e3dfa089c09f0afa25cc2bc8571022519ee2f68001031604dc39595728b83027c29bc57b0b0603621d8ca4b12e629ac2f6800114c204dc39581150e063e82183c53b06262a8204ec09d021e054c2709059053240ea0a9c09f02a5043e04f810f02a703640a981550b02160c10ece0f0c59043e04f85790af615f42b88973021e044e10e862c821f29844b98a6b0bda0004525872b026e04543818f92813b062c04e85810b061894316827302a62cea04ec3070226043c04e85790ae218b41d8821d8bda0cfc08d872506de08721d8c09f060e044c087809d0ae22984535833b0ab6292c08a87031bb90ce69e588ec813b044c0878307013a06340c585c104de14dc11883b1073e07ec6a7809f0ae60ce229bc09f14b617b43508a6b0ba6172401b8c0f0c4a221429b45c1813e0c1c52d85ed0226043c3508a6b013a174c3138a03110a086429bca690cf218521d8c18b04de0ec2268c18b07630cfc118433994c217b40008a4b0e5604dc60f4307860e043c04f8dd50c490c1e089810f013a06340c58277060e0ce417b846b22f607ec56280170be6181c58f851305c224c4199855b09a21b644679125028a0ec456a8621144913464988001053219f457a857915aa017c01d8f248673027c0684307813a09dc04f818d03160c1c2f98338860f027413b809f031a062c183833983f60bdc06843078ed6027413b8113021e027c3038609060e2b04268833911d223ac47687b710c214dc6ea8ad28a6f1f1c199817d0baa156c255888f0b82113c0a1864b0a6e2bcc2b88b0a8b8300dc01d892f167e001c00b89630a730b7c3e54339860a1e9c57986f70af215c419c8b0a89a3044c199810f013a06ec2ea855b0b82141c286851515fe2bcc4b18d190af20bdc5858ad322f6001c00b892f09a21e9c37b83398e060ce455344d1807623ac476878710c21f1c054844f0286097430d8115224d0c1e199855b09a214e447685130a2e143c3e38955156e0bdc2bc917b155e005c0a289168227027404f855b12e60c1c087899d022617cc3038609133625fc289853882270274183810f0cf615c44c9809f12e6267419a811304ee156c0c6818b03f607f41cb82d305f20bdc0038ded133624e439b8517253a23a233dc99d04ee027c4b985d30ab617b40c6818b0d42262c4428305133623a4170850f0f6e14e42f981fb03fa0bdc00387cb1271044e13b809f12e6) (ReplayFast.packedGroup 6 0x7120e6c52709720eca0e2c1c5039a027417a82fb11de0ecc25c84b70792027427280d694d7062c4a6896112aa17e46d049739fc23b6c47f49598ebe18da49fc26304b62882358c001127d16ce722894e838b0714535439d89f2466a15fc8fb0fa64dd20e2c2bf05ea0bec1ce81c5129a25cc007890f098e293a1cec2fb05f20e742ed82bf039a027417a85b30d62293c4ac84c90986299430883c914a617e477383bd09ca296a4acc2fb05ea0be41ce85b3129a1ac4527851505de292425082bf05a6243c4ac8261218e019c9ac46b185f60bd417c839d0b660bbc52485db09420afc0e684c7098a243c532826112b21ac431b85f30dda1ae40744959921e295c0c68001145202440d3806d1d1d1ac686380671c990e7600f84c70049071615f81cd0002062c17c82ef05f61ac44ac8233218e302c26384bf098a023c21d86371c161b8c1ce81c1038a390472e8ff105723f5a72ec18b04fe3f7c7e58fdd0c36198486c4e41831609f46eb8dd99bb20a6a1cec001087606340c595511c8209f480890131f86402c33081910739390672080091cb939060008e4103a539764898e41928e1892705c4c705f60bbc17c82bf0d62176c0e6818d0002062c1cf83970dda3b0c6c0827d063e244c00481d298170bec17782f9057e1ac42ed81cd031a062c1cf83972ab21bb4761827d1816003c7f08a9309924e2418f4c0b800225540e9800d063e23fc264938892b30bec17782f9057e1ac42ed81cd031a00040c5839f072e218c31d863f0dda3b0c26484c50ea609f47f08e0a918b25640078ab28d63253c72f8009098e24422d9c2ef05f603a40e682f505f6035c26685db05f21b4427385b30e921ae460586ed1dc23b8c3298661246255e435883e5118a3b62605c2f505f6176c0e682ef073e0e5c35c86ed0be6194c4319231218e038c0b184c700ce0c74abd803715ba09f455292b912252b7654392b91221218e329863a8ac3158475f45b982c6038a2d9c64f0c6d158676482991d550afe0e682f905ea0bbc17d89d7057e23bc376856110c629aa2b0c8ef057e0be40e682ef05f615842ed84b90976184437642bf857e0be417d894103160bbc169839f074e1b942dc8561097a12e425d84b70942241c4f189f70c52145413285b28b731b9417a81cd013a0bbc17d80d701d21ae431b80e30b520ecc26084c50792139215fc2f905f625040bf82f513ae0bbc4ed82d3073e0e5c53585b913d62b7435286e31816131c25f84c5120e279c4fb82650ede18dc35c89f10a1639044ef827d06aa0ca415f4e41863a0c7c39181090dee37cc4f94c0b928216e44f5817f13b60f7c4f185150016241c26484c313ee279c1e4876f1ef609f44ef831d063e042437b8df313e604bc0714add85f20bec4a08a6b0b7223bc17a89d705de073437688638be625040bf89db073e0e5c329863b13ee48c486380e30ede131c0b18907063a09946e789df23d2218a535c2fb05de03a447782fb05de3972477c2fb05de1bae28e80e88b7312f425c89070b6f002c4f141cd839a1bac17a82ef05f6158425d84b701ae1a4c31245b39a6a00dc1184561813a0ecc2d680e288fb06340c58ebb1d5637fc15c8a74839b390436f86e90cea0be417a82ef05f60b4c1cb85610b0e16c42d981cd08fa275c4f585970b1627f44f9876518161c5c37b89df13f60ca439a936f11d111f6375809d0ac2161c1d985b90b6e16c436f867505ea0bbc169839708fa292452b85970b22162c5378a5f14c21d9460587170dee292c5358355065e1cd428088ef07be36442638261121d11f61cb82d305f60bbc17a82f90cea1ba436f8e410ac20734375809d0b0e0ecc1cf8f7915ba165c23e4add911229f413e8a9b01a20c74094812115ba163c4dd447d8dd2390417782f90dbe1584375809d0b0e0ecc1cb82d305f60bd433a81cd1ef222242da85b30002062c1cf83a70b163e8426384bf1df210ec1308d350f9600dc3dc82310f0e029c033847d00da431c7308eb49f43158417786df0dd602742c383b305f641827bcc18d0316003c0048ec31dae165c2c58ef9098e397c5648abb04fa302c5494ef9922224d4494827d1816244a76bcab3098e247a761d45d0382073c80741cd8b7216dc2d88587031a00040c5894f129a25044ac85970b1625a44af876518161c5c37b81d312ca09f41aa832911121cd4a2e88ef039a36422b0c18b05ea0bec1cf83a71fb6158447f895909523b0c4ab8ed7128a08c402d80d09db700344aa4ed785f615847ed895911fe12a4761895705f2250417a894d05de253c72086df0dd21bac2f6818d0316064476b86a122860f7c4aa800d1df23de276bc2fb05ea3b5a761c2fb05f2250417a894d05de253c33a8ec31daf1a4c06b4ec391fe09840c0818b05a60e7c1d389650ed60cd42b58ec3128a08c401b873911d623bc3c38d91014a0d7403390c712913b0e22094f68ac3158472086e90dd60bd417d80d709c61a4c2108ebd897e5522759ca8314c209f45504eaf89f60eca444c18b1111158637c85609d53070c7574e6b9db20fac76d4dd1831a3742732c1c31d820fac7614dff9d66518c75848899cd63aba2b0c17f1fb6390436f86e90dd619d417c82f505de0bec169839f074e0e5c06b80d10d2641842b08fe11bfe29d45278ac5122e1dac1308e6511122a4a732c29b04fa))) (q (ReplayFast.packedGroup 6 0x2104422884b21f61e8486b91111ac63e1499c8f7d0e0e00b40188f911e1a3cfc11d91e500ea0a2401e820a9ac7031c5fa8fa7241211cc6a1844107d60f544208b57099a38dc27683b92a4e3edc6b18f7d227256048af8b8b064a4da40d14d639f4e0ee41dd85f31ac606ec0e78ea701f254b49ae80d3005a035c2e99239868e055a6b1c88d21f60fac30181950da6084c6b152099c6e031c5fa8fa707d613b41dc9209116620e441f90cd113a231c3f092871e7e00c43838f7d267248e47c253399ae2070c9ba5287818e2fd47d39209116620e4463889d219a35242738e3707d613b41dc92391f0a4a1c7c85239831a17c432f866f24723ed2943c0c7047653ec0d793391f6d48e6a938fb70da617f43018641037618dc91c81b6a41338dc0638bf51f4e13b41dc8441087210ec7c88547000200c48a58fb717363ed49048f852b0217c494387210e36505431f862d1716026c7be804f053249347535209818e3cfc5fa8fa707d608ec15c8b2306423a9c27380f926f938de0638bf509da3ee43358fa71f7238dc2398f911b1618648e894771132084c22088dd087214bc97e87109c6f0fac1ea8843112e18647c84bf589da0ee40638bf517e2123c7868001256217c47c8865f1c6e3ee46c586730c324744109821923ea3df271bc0c709da123c9588fb707be0f945f88001077217c4a8384fb09ea139c3378fb5269620e41df84410872150439083b3098a18da6b1d4fd1f69307e3ec8c1e90db19ac71b44ed818e3eb44368fa709da358c7db86691f22186c6e3d0d12716225235bc6b707c136260dd91be9ac74e8c90444ed818e3eb4063886d1f4e3e4430d83bb0be6358c7db8669238213b26b1d3bf09fe4ac4a4f93a71aee11cc79f86b51f0a1adc0ac81771ac60b346128d8a8d6f369c07280fd08411ad61678be7250a03aa276c0c710da3e9c7c8861b0882372c6e38669112a225c44990cd118e13b435b8f851b123ed468f86b504fe0ef48cb4d89ab0254546c590d923a208cc10981b5037218a4316874523a91ade33480c70572479435b81af1e7e1d241198d88a697231c0638d1f0d6a0ae47c244ed89ce466c1f0847307ca43cc1e085890a0a13b443a934a90db031c6e58dc707d64ddc7db8669274651dc44a8d6f088a110c870888d09d213ac1e0934b111e21b445b84d30da6180c2fe82630c8d4dde06393772747186c7c853778d4a0fac0638dcb1b8e4e8c2208445088e3c349d293770cd60a3c14386651f723ed4a7e8213045a3e449028f7ca6ef0fac1e088971ade210c2829376a74b031c41c8ce9108617a41ea83d70cd6199423984e71f723ed4a7e8753184a4e24117863f058e35929d1c0c7116651dc41d865f0cd6199442b8fb91f6a10b43a9950ea4134efc90492b09bfb4b446fe538ba1c211cc91183bea70f0ac4a685385a85a06d29c0c08d11de0252929d33d05920ddc0714ea59d4a3ea61f592529d4b3a947d4537d8226369a9bdc1c303824deca618fb2a6f706ec0e091bf1d4d4dde1eb83d5077e164425193bca6eb09fc0cb536f83764d7607c9344a6b30ae4956533b83824cea99fd41901ae034c9b5933ea68b009400f84c7082d4d0ea2080d6a67f0d1c157533b8572471a995c3f316454c9e8898040a62f08649af5307a732180a591c2b91645471e8e38196a60308648e852f187420e9c15752ed81f2034c06b8149023e0abc96ec2e901c54b5e2738da6a4070fb40e09202a5a713fc7fb52cda51a008242fc14711b2507442f52a182b204ca202c4f5080a0f82944c7f919d20f54907d20f077d499e1f5926691a71fac3f187f90f2633a444683d507ae004c00a83bf0782180c30085910a2e1594469527f9fd60a64852527b9d6e0a64779526787e63ba2931c79110860fbc8f583d4a49b073c1f781970fb2210c3c8889d07ae005400986010c06142417380f3100a47a43dc4d4987d635244595243a516034a90fc51f01a548360d591eb80da004a8f3c0b3011d477631f919b0e92490a8ecc26b2675475e1028fd09fbb164c7ee51d584ee0bac1924fc3887610e40198fc2a38b1d4c31c42c185ae069c160412d894a04b28d4c76906521c2c8ae41d59b3200342fc81d4a333166c03794bea31b0bdc0fc42bd8e9a207c15e41438ade0cec0a1518786be16640b0518580160b6428a87caa30709ac060517986f21d92455cf0911563c3a8b2c625274618a26dacdb517e1456628d83b2970b0da45c25145876a4fec06c5143877216842a74bed9b9e2fb46e151418b5a1694072512f85f20c9288ec597094a223a889c17d0ade4aec3d3510d8a1a0ef48b250f1869e55aa867c40d22fd43068d98176a0c31a4c37a5011887615427f8c4550a9d3f862c68e1687c71edc1f14499883212648cd4fdd8d4e1d327edc6930de13f0e2d1817685c3143c1704fa18b124ef22e7c5990b9d3de62bc8ef9897e0eca3f6c4c30fd93b8629582fb0de13b6e2568646825b16440964ed982fe145c4474ec987a213c275dc76f22893ad635c91da9cbf1dbc1ad86fd0b2e45726e1c4b51b85397630588270de619b43504e4d8dea07f4100826f23e9391619e836b064939060da81b7242e067c1b880529c17065c1e082932af92dd696b93ad16ea060a22ec45d16f9302e0d790cf165d23be25e8b3e8e271c4c10887492655071617782fb1c66) (q (ReplayFast.packedGroup 6 0x3e12042c0c7004e3a9c1e58fa707de13b47d184e31f6a199426c84df010a062c1da85f3078a107c2e684b9098a22f445284e7071a0f5c421889711863eb430b914b1f71230e21c93890aa522f606384ed1f4602141da8706914b0f2c01380c709da3e8c7538fa707de138c7da8665040e22947d688bd1e7e3e445b1861b0496225c86c93e91f0922f623d83d510864e8c44b48a58796009c06384ed1f4613642f9841f098e12e42e683c51d4e3e9c1f784e31f6a137c042818b040e0ed4018802d1e7e3c3404c84390aa6452c7db86ed0da62c8c5a88f85250a092489c915f01d60c9441693148797031c2768fa307960f241fb8b71108f13eca4e468187c205ce27d84e907bd009e042818b018e13b47d183b5000a009c7d3878311c9009e0638085031613b47d183b5000a138c7da866509be081c1e78027078a102c5b881731e7e1a04239847b1f5a10e45bf85a31b4d1a061f283cf226a0f540ac88471b4e232c68f417382e200c46d38fad1f221a0468f4027818e02140c584ed1f460ed400280f90792008401384c3009a0304018807b1f5a2d8c7c84085840e031c2768fa31efa22947d3808502e61be48bf8fb50532493475380f911a6369c01280211e7e05640dd8097032e34fc0384173810a031c7be88a51f4e081c2768fa30be60f9445e88c30b9217342e5841f1b4e05642d6817102e63cfc89a847b1f5a34947e183c52485230e06384ed1f463df445288bd2342021410392091f6e48e426684e316e23ed420591971d4e230c0e79264a47348cc069858108da4a2a8d0c0c7234122f61f280c709da3e8c2f980ed01fa03e420f8ea7097e50d49198299117948260638f7d09da3e8c07482cf1f0a070c1d587e321f6065c8d0c2930532035c45ec4e31f6902160638f7d114a3e9c10384ed1f460ed42f984e7117a0f9428d83d7108e212c465911107563e140c680051a3e14045f382cf2832494c071808502ed347e28d84e70be617242e684fd083e3edc07c8e2b0562347c7da84e32466034c87ac051251522f627380c7114a3e9c2768fa307921be48bf8fb5099a0a642328d6909fa16a47db9197117a210c46383d71a3e0fbc1588ea71ac703e407148a5818e13b47d18d6309ea13ec45283c908ca35a2452c3e507fa0fdc7538b71076648cc2c088a501a5358e8cd80c709da3e8c24b84e907ca0fdc5b8923307f20ecc2c083fd01a63a9c452c0ed01fa50d41d982930b020362274c3c922fe12dc5b84207818e13b47d1823309d23e9c10383c9246623941f283f7099a138c7538b711f6a13ec4528f7d0532358ca1a8fb701da4ac473bc5ad01c9229606384ed1f4613a47d3820724660f241fb8b7109f639dc06688a49cef031c2768fa309d23e9c103923307920fdc5b884fb11ca08cc2f99217034609bc73b8fb725622f9c2d6820101f6039273bc0c709da3e8c0d184e91f4e081c4728ea72466138c7da83c907ca08cc5918f85037238de16491391715081e06384ed1f4613a47d3820707970f141ef83e1096e0f2a3c1c3c501f21e0c01384c3009a03045b884fb11a5358e0638299232e230c3f0819703764dec0da8f84840f031c2768fa309d23e9c8bf938f24020f941fb8ea7040e3ed43328d630b020ecc27d8e371efa0a64a1a80ed01d2035c17493429c6f364c2c083b50e0e068c02892389ac70364069829301da50d47be818b1c6e00543c88793112e229c6b14e378376072c7208f849ac73ed41da86030da63edc27f914b2a0e3ee430b8fac840f031c2768fa309d23e9c9008ea722fe0f9410380d901a60a4c15680ed286a3df2103c0c709da3e8c2748fa722fe0fdc9c785811b260ecc8fa84fb1efa081c06488a581ca16b48cd4207818e13b47d184e91f4e480475381cf22fe0f9406b80ed002a1e443ec8197032a0a1c44b82071f2113a60638f91018e13a479f84ed1f4622947d68bf588b6178a452c233018e13a479f88a509da3e8c30d8b630cd619a43328fb91f6e3ed42719233088243a43a9926a96c7186c45280c7079e13b47d1889710861e441ea83d708e6139c5fa8b6301f2102c2078da702e22dc41d992330b02034a5b1cbf5018e13b47d183b51d4e2d8c0b88d63012e01e40098707039e3df26b1c0c709da3e8c2f990f51ac62dc420f8dcb8ba603f49214d63898a18ea5fac0c709da3e8c1e4917f11a63a9c5b1817108ca2dc25b1c09301ca025c076801091a703e46d3802102e202cc5b848a5818e13b47d183e507de1be48bf8ea71f6a03e433280211f2202cc5b8817101c6369c15884e709fa16947db8b631a3e3eb4340c8cb0c36226a274c0c709d222943408fad08f64e8c8684681818e13b47d188a509d2019c1198b750d02116c016923317ea3e4478684e31f0a3ed45f38fb70da606d40dd8603114e22743fc879b112e0f5410391a0914b08cc06386691f6e2f9c4698f848d030f941f7952f07923a9c22980f9259913a606384ed1f46110491984e31f6a199426683c907ca08cc1da8bf51f0a2f9c7db86d309d23eb423d83d51082223473b81b489d33ed41198be71f6e1b4c0c680051b9600b47c88f0d0be206d433981bb0dee180c45388a5113a1fe43cd88a1112e0f541eb8681040e128c2c8806d09d24c9a5fac0c711a708ec7c847a187d6234a276c0c717ea3e9c1f584ed0772482423983d51a86) (ReplayFast.packedGroup 6 0x7ac34ac34905ea2f1434a87510dea147430f8ba1033e0aba5d0c277064a0b3461245858ed246520cec19d0316161452dc34927f516160ce81c5013a17b40f586f320c20ecc06b875f0b0a16a406d86ce8b0b07140f586f3013a0ecc83080d90ebe161c06b86f50cea527c5d084170b0a296c5378a4f13561da40bd85bf0c3a294a5d0c09d0766527c8bf80f9083d161604e83b3038a1bcca4f875f069e418437a84170b0a16942f686cf038a1944576c2cd172916162c386750d4a062c0c68b990c3e17b4000863f0c3a1cec3288d6508762e54367836b0b3a04e45d0858516222b3457689c315761da40bd85be8b0b062caba9573032216145064ba193fa27b44f189eb172e27cc4d289e713be1434251870b2231269e7308191134e289c29c8a14973f06445c94b9d81da038a5ccc27703f52e563a2832497272cd46ff83f307da3fb25c6c25b04aa31d259aceb11fce072c7e24b3182260392596ce7d1d123a0c0e183eb1cfe300474248c9830205fc5988b2d166a06446f28d5d07de0f846ed484f8ed245723a8c2f50d2a1bba38ec52b05f61bca2e2c2f9034607ea2dfc4ab0aca443229cc36523310f1e0e081c31da906761e3914b03390f1e0ce8bc50be219b460883c7073e0d3c6e286f4878f30445e287470af6160c06a429b86c21d420cec19d280a1bba0cec39f05a60bec17a82f905de187430f85f1033a1a24ab286ed0ba6140c28e85230e8e1c741e386f70e2a1c6c29c829b0b7e17146608c3f1992333c66b8cbb19a23354195835504b612ac2af83bd0b1238d441945c5919217146778cf119fe33e44278cfc9193316c6368c6718a231ac427c4ab077a213a2e2c25b032217146898d0b1a220ef47f245c584fa37622dfc17f175a2ea45c98bb1032209f46eb429b972a0a6c2df85c511921abc6f58e78919305fc5c681911bc1171619885930ed2171412d88c91722339c6708ce309560ef48b34b918ed20d6c5fe88288b8b1da42e2874f11f623f46c8825317222e5e5cb855f0aca31925cbcc590aba31525c8c769111e44742558c530c6630ca2e2c35b06c231022dfc5930ed22e5c3a788fb0b7e2e4461e8c3b0abe12ac44745bf82fe16fc2e28b9d17462e941de8c809723096c2c98b970e9e23f43b48d9106562e7c0078b90972f0d6c1b08cb69723164c3a7929d11ed0a6e3b48b9104b60a6c6698ccb174e32fc2c6855f095605fc1ad832b10652e463b48c4518ae318c5c88c6906c212ac0bf8fe085370cc412d81910536339467d8bab06b616340bf91a885371da41b0829b1a2a34345d7858d0abe12ac0bf8832853709f46eb829a972b1da45ca8ceb19862ecc6838c4f02fe096c0c8829a972b1da42c98b95197232f461c8ba106c20cac12d817f22b92e565ca8c4b1906310a5cac33104b606445ca8ced176a05fc4644b958b263fdc6f086af19be0d6c8d445398a72321c63e8c95191a324464d827d077a419229cc53918fe31dc6478c83191114e63b48b951732325c6178c93193a31ec0bf800f0aca12ac2c68bb90a712e563b4859318f212ac5cb84ab0ed20ef42b28c81172a32140bf91669903164c3b483610d5e38f48ca4c799902322c63c8c838d5e09f48404b9799062e5c64c83610d5e05fc2af9194a81b1da42c986af2329501634485f0a7f70bd434a82ae90570d9c3a641439056050a140c281051648129f8c51b0a3a53e29f2c4c107653b4676883bb1d5a55440c68ed503fa106c0e183eb13c54f8633794d4a7b7070c8e353d98cde54329eac4391a32466a5b7c2ad23ea54ac5b7869ea79f051c06847778cc21ddc8cb53cd872e0e7c18f53cb8972131c04753c58cda1b6c36593bd89ee4ebe27e83b2a75b0f841ef93959b3e4822952d2a500211176016845c933b125c4ce417382e64e529d5c57907654e962c083b283bf077ca954eaf897a3aba9d1c57d09c94e2e9c4863f04da524a99ec76105964c428c4cbcd2311091e123933ca6fb16742aa537b86d20dcc09853779c8a0ddc0985375854e0c929a5c41d0186130c3145339883a18a2993cc49290e1c2296ac1ed033d4aa629d9054a53711ec94d9232a2c3176c8b0404d83d20132945c5a3250e154c2ab8031011615cc21d52878b464a1290cc02902c64a1c1928b7924314a1e0148245015a0232935c32904fa4b544118314a4cb096c1988392a4730b6407951d980324762460c02d1181329e19e8ca6860b167c25b83b2853f19fc14f8304a437149c37852098b4a35a28d0d3c1248223949b185190af216946cf83b2a3070edc2f84d958a4653c2026c1b5076a10446ca8023098654b403d804d230544d61ca83a1049d446e23d83d4a1770ee490d4eaf810650226e5c26903f20e5c1274d3f8cc21b4c9544d2584322cba68fc2e905a20e541574b7f8c2e505a5b1c2b91a392d4633486652175230e1ef919b07f23aba45ed4330025229627683ab050e446a423c28d050e471a276c1c30797225c44a90cd21f64dd40d64207838a0b1c3654085888e3c6a013c0c709da3e8c013923308da009c6e580c709da3e8c013923308d2031c2f984ed1f46009c8bf9233097e490c1d980f9108e107a013c0c709da3e8c042802703063eb2013c0c709da3e8c1e58fa7004e3a9c1f784e31f6a199404283c90882081c9d188971a42433479f8f9116c643641258289035e)))) (q (q (ReplayFast.packedGroup 6 0x4662478d4fd11e24f642b993e10e7619bc393833d0c4e130434d8927122923c6a7e873b0c4e1304337869b27c223c42b985a10766147436e89378be20634aa248f18e76189c17a939b06de0cf447849278a9604a41d9852b01a5245618e8915123b0dac31f4919a7c20cf4337873b0d36189c17a88f0922b15cc2cf915691e3194419248ed867a44ea474c00f0f132cd477381c31d811b363dd85170f110b2e9df92b109fe0b3c5f386cd28150b1616582c5064922ee22d81830a4248ca442c45b16f921be35d932c8f7b00b4383477b84761dec8d14785828e45d2348c3fb0c1a148c34847518f1e43ec870801501da382a3a1c3fb27591ce639d86268d2b43e48708047078604ec9c9467f91ee21d4278429b8d5e0a6a2e2c2df09a61ef443745838b96174c959411584ee045429b85830b8a1a84336871d01ad171617c868b066916f60dc81fa8b0b10e421d80330aa5160e6088bbd01ad0e1633f8aca87030e041c285670ad22f7a1c2c38117b615bc69543818aca15ac2b68be2866b4afc2f8818d03f5045629b85eb022a1a844ec42bd86321c9a08acbbd09c2045214ec3b70772020424f424980fe4c8a08ac2f904ee160c29183b7076a48ac37985c5177a19d429b83b301a2045400b8b3f26ce080a08ac75f0b0e18842f583b904ee0be434a8249064e08ac19f81fb04061c9c5d18557053a2b5c4c28acf15320454565429d8772155c0d286a509560a7435e81b1024a0cd41c382bd0abe161444788ed0e7229141b28b26857b2a8c1ad8b12853b12ac1dc8557057a1dac2b587430e720e141c088e911da223c8a6858514c6294414e4585876a0edc1dc957507d221f215ecb27151a29b45558b0f06c20b5413e870b057909263af85870d4a17ac13b832506a616146b2824906ee0dac3678b990e4e2e8c2ce818f0b7a1d0c546893314da267c16a803b0ada22ea3a1c56b0e8624544be803b0c291d0e197873911c623a48ad914d225229c449d8a908b7b295456b89b9159e2a642de8a7a8b0b0d4c3af85870d4a17ac981863f0b4a167c367836905960804092833515ae247451989b9159e2a640348784866b16144ba8995133e26444d1897d066a157c4784585895615b43a1803b0c2a2c0c59385070b091d0e4998915124e24dc19d88f08d2b17ac55889810af600ec48c45c5869615f419283b3019605d4acc8021284208020bac003093a05d412680948b070ed42f583b7077209dc17c8537034618b410186950b8a1a842bc922b0b0611c406580570041171617c81a3040617141da85eb0772304437786f5104e008499e85d30fde0c9402b83508d2b0be40d182030b8a1584192834101b2160e1da8003077215e423880d1002e01722bdc9810c2a2b1a2b0c369282514de34a81eb033b14dc1a1819d076a1a542bd85610b06035c38e84fd01b20c8c09080eb059a0c7a2c1c73b0b051cf60c0888e8b0706741da89dc8ac306741da83b30b0615ec34a80d88a6f1d4450985370e860eca29bca13033a0ed430e87510af61cf4442861f0d2a068c39d853720ce3f9c824909d061e282c526819113c114de5098751110a06741db83b5082e250c01182790e762864379875f172a15ec2b0861d0c3e1a54001853706e20dcc31f859f02722a1451e8a6313ea2b3c50f8aef138a2c4c12a833105ba12ac2b2850d17fd250e3a88a130cea06741da861d0af61cf4442861f0ac21a540d183b7212627a44a18dfe93d3161c1da8ee5076a0edc0e783ef13de27a47178e310b7d286617d82ef1c65284e0ce83b50ea227762bd869513b3304406b457b8d2615ec272473d8ea222142b0819d076e0ed420b86950c3e068c4ec8a130e7a1bd44ee826d04f206d40118b928e7b0bec177873c93bb1d443a183b30e761d140ce86950ac2221430f8a130346000c1dc86f3172a1d7c4ee8d6506e618fc2cf81392ae62b3c1de8aee93bb1d4444286950c3e068c29b8ff2910b187c34a82f904ee22142e286f3172a09244ee81b894272764509819114ba0ef452a4a1394320ef450949d993de0ef44f44943876a0edc1f783f31fc51cf60db9217076a0edc9a28b931286276229bc751145e1cf41d985610d2a0674001853715da2e8454a930302712a560ce8751145e1cf41d986950ac214dc576914315292e8e001953297430ee4542855714a12bb62f587590e5a167c31f473d8ac21d4434a819d000615d42c18a51026e2a1439e88250dd92a161da83b707722a1229bca2f0ac206743a886950c622a5429b83b2952b2a5438e8e32952b0ed42f583b700060ee436785a90b3a209409c8a51150b55d41f5887c94a3298c551827d150928be0ce8561076e0ed43a884170bd6283c9a2802305f6304438e8279172a1d843a193af0d9d283e1da83b71efd15860ce83b7076a1d4420b8695152a29445178a7704fa283c6088885268a485c4f281b71d8636847548560941f06741db83b50ea2105c34a8a51152a28bc53b827d141e0be413b8b950c3e507c2e24a0f876e0ed420b8a51242e279430f8a0f03223f62517c19d076e0ed43a884170d2a294454a82ef251e1bd44ee921713ca2bb4139826d04f2283c0da8a2f0046064410291d71f82072c7564aed85de2bb24eec2ef0d2a09dc5ca861f059617124a1c1b7076a0edc5c98dff12860ed41db8f7b001e278413e89dc8ea3) (q (ReplayFast.packedGroup 6 0x1bdc2b7846b0fe216d62da85930b2e221c55c47f1a2e617b439387250d9e0da4072852b071e0274182919b08d615bc0be829f0ed21a940c686f70fe224561b3882b11f61f4c0b0806727151fc64e089bb122a26ca235c09d060a07142f684bf0fe2152c18e833d08d61bd44a183c50d4111ae3029388853f02742f6872522e61b3c0e2872706d20394295838f060a466c3528b05139e2c94574859502f61dac48c831d2a260e84193833d0682289c53789a10ade245456484bf08d627f416e8191053e2be41e284e5297a250a48ac50707a2129448a49198ed602741828ae90a9604a43f883b313422b24250856f0a0e0f4448ad2eb1061238e4db8ad90f1719f41b3878a916b06340c589f7157a28845cf8a64910f2b6c4dd8ae90a0e4462427c18b285d207e2a583b2871f45cc0e285ed0e4e1b3c1b4838f0c591b9e24583b2871f0cfc5e68e0e85eb096c42741438ede1db458a4125831606345c98125039e070480c4125831a062c0c48ee680b719bc39d93e10d360bd40928345071e016c139832502860dbc9ec86e70b3e12ec2f8818d013a2076aa783b2903731345a6800b171d1b9e337873b27c204941a2869b05ea016c13983250eaa1b9a0a1c73b0cde050a3aac37906d61c9a373c12500b64f841a2866f0e761a6c17a8273227a0c922adc0c901c506267328dfe80b71cec312866f0d360624373838f0ab614e49f0812500b60bd430884bf07661ccc23b92c68e671cac2d087268b9f129c324405b8dce17cc39d862505ea19bc33a88350be2454401b8059181e016c3ae872708ee1ccc30a89711206261c2e789968e672b9458b89311486173e03692b88ab719bc04e85f08a7312dc1828b4b27b113561b482d088ef0dac04d42c19d1e3a740e18e8c831319bc39d869b27c20bd40c486f325ca0e3c49b41898e7618949f08125068a19bc34d82f50dba1d5444383250eae1c9c9ec831b0ae615449f0866f0e761a6c17a8125071e549431286dd110e1ccc1a283250eae1c9c18d8d9327b215cc182836d1c8a329c1a986a50cea1bdc2c3859d0312207429c84d50a0a24540be8569058211dc6168cb51a9601bc3b784a70b9d11de3b4874d11ee23ec43a87d3111e13c423b84a702c2309a160ccf51a6e32a43a6881f05811356282855b11c6456c3cb881b10e21d3445a891902f6058426a84f1058211dc65549198ed62f246148919182922d63b58cf717aa24646804539868a0bd419283530cea14e42ad88e322b61e5c3a68d31183a32cc03781608a7332c460d8d410a7234ba40ec34505ea0c941a988b505ae249c3a68be5195e34ec69c833b058220740be8eba924f23d447b91d3103a0b045e787a7195922d667c8c05194a14e46794189916a249c3a688f511f6474c3e9855b188e2fec0c4918718bd249e6358c7318c231bc5e585050ed624662539112916b319c5fb8c350a7231723aac45508be0ecc2a3875527b1221e092826723891d2e2ae8e1e8e6326844b88539130d156e2b3873089ab1dac2b38886871f4f84337873b0d360bd41dc83b7076a0e3c2ad874b09aa22d2478c5d30bb611c245ac72b0e4e16842a885d30ea61bca3a5cebd12851356092838f09aa0db4a89457b8b364ca43a544d58ab619bc39d93e10d3604941c783b7068a19d437b82ad063a44ec1cc836f046200dc26a8d9308ce034c4ec86cf0e39135645a817b01c603242bd84d515ee2c9c56b8769117f166c2df44d58c2a263426a8984916b26fc4e689b9136a135628683bd09a9221e44391d30e61156e326866f0e764f8434d82f5024a0ed41dc86250ab62ccc5c588830c2212fc238857322120dbc9ec455b8e7619bc34d86e7071e04949f082f50e7618942ad8bcd044e303c964859f124d156e39d8625068a08c48a8839904ce184431c92c709722d2ca899108871f0ed41db83b927c204941a2866f0e761a6c17a86750dee04241c78625116a22fc4b3899f2a56246447885f30dce18445e68325083211c42e18251000e156c2e48581258e4d3c03389330e622b2c475899923d21912499cb1917da24ca4cfc345106a066c478496786f2026a48cc66f0e761a6c9f082f5024a0d141c78625116a22fca9583b7076a276400183b911e22f3423885d30a8a160409980d30de6036c61248f180060e641b7837b0462016c09848bf876a0ee439d866f0e4e4f6418d8573179a11c245ac73b0cde1a6c9f082f5024a0d141c78625096e18dc31284bf08ce12dc2ed82f5116a026c31d48b585ea1d5caaa86f2871f1cec337827316f20c940a1c75b0e4d0496337873b0d364f8417a86750dee53f431384c111e20ee400183b7076a27644ee89e10c5e16bc1bd89190e56442423883b30aa200dc281852b0a4e04246d9812301d20174328934b064a001c0928327133e050c5638af715ce2c0c4b388b50ad21644252838f117d267e4c6899f132226044c4876b0ace1cc42c884a5257524664ee94fd11e20ee44f0837b1231278639d866f0e4e4f642b985a3025e15424eec66f0e761a6ca7e8627098223c41db89d927c21cec33780eb01ca14ac4ee87270ca2329a4eec6bb0c9a4a3a4ecc51d13464f6435c884c934715cc2ce83b2932b000c04a808f04d639124a1c527082d249e9ec939b0eba35e240ac59d01d513562b384d5102a1cc248acbe117e62f1c5e88bd306c2) (ReplayFast.packedGroup 6 0x51612a8263147218c457e412b862e0a7c0a28b0506ce08d433e812b0dee03ac07282ed05c21e2c54f4317853e0514582836709aa08d433e812b0bda554415c8a8101ca0bb41708727153e0c5c1418a5e862f063417682e1153e062c68f80c90d32263c57585691c91051626a829f025617b40c686f70e6203ac4c980e505da0b8416887270e5a0d4c1ca8399028a039433e87cd0fe203244118329062e04249da8da7006e209c196878d04a608843ff915b0f2e05849a880672696343c49a4827948e1a9c52047f18f9a00040988f91021a2684353899a8f9b2ab43538aa68e6304ac2f680eb01ca0bb417087270e761cc23c5c30d02ba1f4c47d874e840b2a9c1028a408e63063409580eb01ca0bb4168839906a60b844c9823509aa0a7c33e817b03163b8468f88231b4e07e43c587690d4e2a9c52089f9061a1cc23c5c17b155a291c59089fd061a1db4398c25516b620a211ac4d5053e19f40bd812b031a062c37b8731132603ac07282ed05c20b441cc878b0f9a347c3f88da70469208e53786a714d108d60c6900d03163f640fc8edd046a07044fe42358d4e2a9c52089f914d208d45c847f1831a04ac26a873101d6039417682d105c20e643c5818b2aa23f2c6d381f91d9a07044fe86a713f11f3609580e501d60bb417085ed26811e3651386a714451e2e2f681450e4d1d3635386ab151d1cf659086af15110d6e1f0852706b51cc639880fd01c91cc60958993053e28e458283670cfa027437b873100de01a456d8925097a0ecc687859f11f62bec3e9811902b91cc658283670cfa1bdc9948d0e8cff0bc442744d589aa03aa2d8c4c90c6d135609585b120820634809829f0dee264c07282ed05c20b441a9867f022e135233fc18d01ca0bb4168835305c219f40008f9f0f1605740988aad0f9a03244118a6f06520c522d8c12b05be0a7c09586f70002031c7db878b02622ab40728283019229ba26acaad145608ec2bd446b831a0e3e1b5913506390d6e04e93a71b7e466a14fc29f137a273c4e08593025617b437b899301d603944d482ed0a4a0d9417087271fb6272435385091fba308447b432d8c3e18e214fc12b0bda0cb414f82df0e590cb609585ed05be1c9a170c18d09a90b7e0c680e51bda03aa14fc9c1139e000437b871f074a0d6c14f89c90d4e3f7447b916d05c226ac072834903160bcc39d82ae853f04ac07281458e763b82095c5ed00021bdc35286cf22e60a7c095832d1382273c2c98769028a26f428282df0e3e0e941ad874d11f611ac2cf809d060a0ecc4db84a1097a159439e890485bf14144e785930bda1bdc39689c306860da418e855d021214f4610887e828b0cb44e789c10b2604ac14f91730bda1b3c3528001028a1cb41a18369063a04cc06580e4828b148c3b4818b14b626ac04e80010dee1c7c2cf8305074a0ecc4db835b065212ec25e874d138e241447a88fd04ca06048928d91028a0b7c4b580cb12790cb6095829f22e607142f686cf0d4a027437b838f01ca14ac33f85b1065a167c0e683b30976121c3988af90aa204243c5473181ca14ac0e290610c22369c134917a865b1a942f686cf22e6071414f812b071e0dc4072852b0cfe16c400086f70e5a0d0c18e810902661e2c196467f86e202742f686f709420ecc2cf872d06860c744d88d6502121e2c58d84b5126916c62f686cf22e607141c7837102f60a7c35286f70b621cb41a1831d1aca04243c58b0516222c6c2ddc5050aba1dbc7d045b1a2e60394295867d02f604ac14f86a5013a1bdc38f859f060a0ecc25d84870aa204243c588e3160a2ab458d85650a0a0d643b7878c871f04ac14f838f22e511ae29580e4871f471425d864d0a6d0cb60658af882fb0ef4092412ba2e60a7c0e285ed0d9e04ac39683430c7e35949c4412b8bda1b3c166829f0e3e062c8b98a5b038a17b436786a5031a1bdc0be812b0cfa0cb448a86a50002062c5568ae914de26844fe834f2712187c6b28a27148e02544d3806f040a3d1a196c12b053e45cc2f686cf0dee0e3c4d0834f06590e3e33e85ed0d9e0714352818d03160d9c41588f911f647a43e9816100ce20b4398834f064a47546d3825104ea07f42f98645125a01ac570412b831645cc14f8a5b038a17b436786a500021bdc1d289c1139e25ac4d5835b0b260d3c3a6832522b604ac4d2832da3aa4e22095c2510ed20d6c41481811abe04ac4828279138d05f62f686cf22e6039414f871f0316296c35280010dee04ec0be838f065a1da433f85930b620e941ad874d22b611ac06c45b18d4a063437b891488d714ac0e2869320c203344138605135626944e3826310510cb614f871f160a273c556859506b20cb4086846b0b762eda235c71f155a04341ac8b050b2a05743e788750d4a13ba1c7c38f160a273c5568ae9159216541ac810d07a2141c0ae84f110ea1f3a1c7c5b10cfe0e3c549846b136519fe4e08a9f08d704343c5438f8002141c1c783a513760d6c1e8867f0e990e3e283878b1056043447b8a9b10ea3b2214fd1730bda1b3c352809d0dee1c9c392836901ca14ac1c7830523360a7c2da846b0b62221c3f88ac51602272c572850707a219fc415488792d6263c2d88e5112fe20ac283867e8b6b04a4acd45b18b6216d23f8c29f013a17b439291730d9e1c9c1b480e50a560e3c182919b0d4a))) (q (ReplayFast.packedGroup 6 0x122c2208181038a050c1cf83a709421b643d8803717b22b84227859111c51ec6220818b22c91cde1cf83a703162bf45ec8037007a08c450d46d98316142428b850f15fa25745758bd9006e00ec01e80cb046225ba355c649088204ac1bd83f5028a0e9c2ed809d031a093c31d865389720f2427280fb01d20ba406b46498712097c0a2812b06f60c541cf83a70bde17b41c8864914222b449628625006e251c38b855900ce23cc9994649916e1ebc4568865038a128425b84bf0f8a18ec86380670c92114432189f088a306340c584508c930e7c1d3818b04c202940538037001a08c45064391916e1ebc12f812b028a07141cf84a1013a06340c5825d072212dc25f87c50c76431c03380a5014e00dc01c800703fa058c0ab896d001a25fa321c9eb025a278a264c1210e550e2612f8389100a2bf21c4c25f02560dec2e68315028a0e7c1d385db0bde17b428483890992190c9628c0f100a2b42321ca211422373c25f85f51419132612e8805038a12840c6818b15a212dc25f87c50c762b8455e90c707a2019c3d889f708a30bdc01081fc8713097c0a281c502860fd41cf83a707121104402844f955e2c1a1c4c441030212842c4855f111621841c48391842618a21c4c55f0bb6128404e85ef0bda201451092c5006e114422783bb084a13945708af109720ef455e425f828a07140a1812b06f6173418a839f074e176c25085ef0bda2494496892f0a12097c48492c5181e189448d8717125216242af8389116e3b6c3e186430722242c2fa90c70c6a3b5c03388e2871307144978509028612844478ed9071223fc17682f7053e2454483425f925a1284109825f0c52191c25b84bf115a18ec48f891710ca431c033812c862b132418a43f58e7605140e285ed0d3a0ba417980e8828b04ac1bd818d05a20514329833907ea4ccc07480b5064a1cfc312818d031612fc30880f903f10fd6095814506f6194c0c683f5096e12fc31d861104d2058c12743f58256051419c837b0ca60fd425783250e7e1892257c26704de218c25c955884fb0ca413e43f587ea051219cc6530bb61bc4918860f067212e4134863a87eb194c3144315897a178403f863a8577194c2ed818d03163b84918860f0972372c31d427d86aa24ec13e881310420c5215bc35524d50516327818d02560dec168814501d24ccc08485db0de64e9c25086f702860adc2f084af150e2c5449682db0d5614240c082bb0c6a093c5e08ae104d228842c889f707ea2af425f8ad11be62d645838123132d0fd628483d1001a17ec1fa42bb8bb61bcc58a818d0c7628fc25c8abd057627dc0d385fb20610aee0c6818b057512be2f085db0de60634168818b095e2a2449786490c76290425b84b90c522b0436c89f904de07ea36cc265034e0b5c0ea4649925e063431a824f178209a44fc8629097e2b0408d80230bf2003477545e1831a12f434c863a895f176c379818d031612bc2fb85e105760ec22f0c18d097212fc31d84eb978218a2257c5db0de6050c0c682d10942062c25789110302373c45891e922da178431d84b709720f2453c8a7509d60b9415d89da89d7142404e86d90dae19d42728a7f0aca0ef444584eb21191786284818d0316093c89a8bc104d2281c4ed82e50db219d41578a4903223fca257c509031a0b6c3558f772062417c36b823b11aa47a46e786491216094412742b7828603a40c6818b15022bfc15b89f1057703e40fe42b785b62bf425085f704c6192415b863b147212e425e81a71572075449242b7915e474c45c812b26660dec0c6824f178209ac50d8925056e2a7c1aa84ae856f04ac37b871902422c043d3898e828b176c379818d02560dec16893a70942062c033848b016a07ec1928327105608cc318807f10fe0aec5408aff13e22bf449282db028a17dc47a8181056d0aee0a184a1031a062c39b88f915122c5449782d704c6060444386ad05760ade8918bed056e3b0a15dc18104c60b5c00085f9158212fc21d8927105e0d5415b82bb031a55442f0900a924f47a44024887831a221c4939013018e3e1a493c18104c60b5c0c581c303963f7c6e18919856a4cd2443c18d0316221a47cc4a1122a23e453e891915c12456172818d122224b435585f704c639d481891f1210923e625088f9097e245453a8abd12331aac47a491584c20f443d848f5831a062c47a48f9831a00040c5843b122a29e447c8ad0922b06042c885090b9a128404e88e30aa206340c58a83160e23e635588f58bee221e8188ffb03822fb239bc14309421bdc4ed89f913d627dc48385090d5616440c08887097e279c39b89fb11c61c5c4f948e38612157c8f0488793c60ec41e890aa90ff058c0954875800e2fb2415c48b00020244264863a816b122c0008245016a024219cc653031a062c307860d082607e20ffc1ff0ade0ce2414c18d0002062c13481f923ce093a39bc56b0ede4aec39b4827904e26a40368904904f01bc035890a90472e744a047ff838a06340c5860717311fc626484c500451e361e8806d1d2d1e2e000808d097a0252398c4b70976189234cc26b049d19f61f689e289ab06340c594da825704ac075818d06ea0394176875305a10cb6aa8818d031607f44f88317878e3ab40e58fd0853f184c262860e846b06340c582350396073c7a24235831a062c7a681c11ea1) (q (ReplayFast.packedGroup 6 0x245c01d80391562188450645cf925e266c01d803915a61884511439181de00840dd861312e60f740df812b03163b5475c8219072224444bb8a070076188453c439181de00840dd861312e604ac2f694011ba106fe0778021025606340c5860d04c611844b986ab11120f747638ed51d7206fc10c8861072236642e788b112c6253c8b682b917b90e460958a7507222832430c12b150e28841c8cdd10ea60e422e7c515239e3662230c18d0042062c30681fd13b6278c4a08907076227dc6e788b7106e46121eec18d03162182131c18b0bde17b431294e90c521d0496292f101a103be08d80ef0b52027428d83b3098a1de425f818b22ca18ea077c0ef02360374000809d0ef216a428d83b3097e10ec2f6805f00c20d2c13187b124de035c9b2872c84c7000408d85a9013a146c1d984bf00c21314312803704c6050c06e892309421de41bd871707ba05dc03384611172156458a896115c2173c56848b9924624bc47f891f1236173e28b858b11c511864948559160d0f761bd818d02c62f0431d4263838a046c04e85a90a360ecc13186b90de60ffc9a94263823616a404e851b076613143bc863681df046c2d4809d0a360ecc25f80ef098a062c52d8624828b062c52d81c5023643fc0a28eb481df046c06e85a9013a146c1d984bf098a12843bc812b0002062c230862529d218a41a492f1228e36a4118839705a62e2414f803700be05dc06780672712173c13180ef0f721e1c051892f1222241c49685f71ba1098e13183dc8b9f258c4a0896111fe17dc95c42638a2203cc3dc91e904c6241c40289f684c70024497892d123e098c2fb85ce88c3046c2d4809d0a360ecc262877902c605940c6818b08c24bc4a4a4461823602742d4851b076612fc26294e8828b062c34b8a5b089e034a097c46113d504ae070811b813a06340c5812b028a046c09783b3117214ac29180e906e61b7416848b9828a027409783b3023604ac61188b8926b0c741a0833d01a121ce5858af30aba2bfc2c484ef09a6458c4394933831a062c8bd81fd04ee1832498c52b0d7603a2492c5230dbb1b749a14915922a18e2491c18102fe23fa48ac5ed0c3e09cc5bc872691f30004122924891eb136c02d48c98aba3e82462c52301a522e644588af81fa03a2445c18d2a85221e352852b0e6e1b62097c12b0bda168c2d7888b0e4a0db41a181670639046e097811b028a04ac04e81030f1b059c1d9412f82360e7c0a2812b013a49bc44581030765046e0e2839f028a04ac04e812f24de222c1d9878d0a5a2dc408d45b792e6241c2db8940823707140a2809d02560e7c097926f11160ecc3c6839701d20bac309802507c20ba445c817700ce140c2f6818b01a255ec44385510e56232408d86431b42222473589e28c8706340c58f7b1d86278a08dc2d3074e23d4013811b128227c44f180f300161ecc4838865115e190a08dc1c50c2600941f083a7031a062c4b988af00aa43c4462811b0eda23e40078b930322251247cc5ed157225545588abb0b2205fc25188e291eb00940c5927a91930714309802507c2275c5278a4b14c2049408e8ea4910f04bc0958397073e49bc44580e905d255ec0bb8813892a4a523c6c12f02560e7c937888b01d20ba40a2809d0f1904be409812f028a04ac04e81670f1b0ecc2e0c52101ad0f764ad89ed0012248a1c2c94d12b624e41c28964825f0e7c1d385ef0bda03a4174812f279e4b12097c1c501d20ba445c8145013a04ac0b383b30a060e9c443816327620e5c0c6824f0c2600941f085c1025e18fc1ee894113e2278c4f589d3120e002c3c643dd91720424095818b119225cc47a83dd089e03421eec3e10bda06340c586f70c3a1c5c1e4818915722b045588abb156616443b683dc91eb0f840c58eeb1b424e42097c1450256127c31794990c3a04ba2e0c09d0766140c1d393b1072e063412781c50c26009416988f512e624fc53587cb0f7247a431d849f030622d42e0864491eb184c012818b1282275c4f183b1120e002c6d048b98bda1cec34e467b95122a0c53c876d1be629f208dd19b15fe2b044b1811b001e3baa2e0c60f031a19ec73285c0915f02049d8488b8bda168c2d7872c910f0bac074487f85e20342430ce7f245239f2097c39f072e17b43938725025e0c72410c18b2a390516327814490270ba407443918bda188c393872506da04bca89403d807a0e4450847c594b603423d8c5ed024604843964145828a04ac3a6c18d0c7218dc2458377096e13aa39ecd5903291cde0c6837324f91b6636c873d15fd1b663a68b050d522a02366c3731c291aae3558b150bf22b02355c5f70bf62af20a2c7530289194e17386cc8c9312dc31444c98bee39c2230c9f9120e25044f389f30a2e11821fac0090f550e4601e839112dd00f601e803907e900f6481803d130511860c08df282fb48cc48d891702fa248a227c5ed024613221fac91b0723118401f890887132424005894484bf06340c58275002e07e2103c5ed040d0516327812b06f60fd40a283a70bb602740c6825f00ce093c31d84b70ca5097e0a281c507122c5412f839f074e17bc2f6839114464b1401b8558872305140e28389162a097c095837b062a113c5698391097e1f146e78ac108a236641d8444f807a15621c4c14504be0e2445b87af0c921aac03387371056) (ReplayFast.packedGroup 6 0x46c37b89c713561dbc06882b701be26b2086c10d030204bc4e389a913561dbc1ab824985ba0ca40ebd10b0c8d0436482810d120504be086848c825726bc4898069145500ee0c58625069a02740ab83992a260c2c095812f1dfe3d247a3830d12f6244c01d8a96825f062c978812f095e08d2097ce931d223a7c1868e1c825706340c58f3b1d16070479c40f3934a241c4e989e713ee275c4ef896d00d20ca4086856d0076432a05dc11b013a008c3bc863a80934d9406c400f831617b42f78625069a4b141d39165001e245201cc2351d39003e00580010e321c5c09c400b8092002c04e811b0b52003c01c80ef098e0f7c2ed95692712140201cc049001e00e4005811b0b520274000812f0766130c05d8063024603ca05dc0490016046c00780f30016012408d85a9013a04bc1d984c707be02ec01c812b0bda14040b281d70e2e0d3436481c50649075e08d812f0b52002c04e8fbf076504be01c811b0a32147c097812301a504fe1c0838501e21ed4892885d027e25fc4c1864b131504be08d8049001e002c079c249266618fa024c00b0092027408d85a90016003c25e83b30072153407940398016046c2d4809d007212f41d985190a3e034c04e811b0b52002c0078039097a03bc1d9805727e603ce27a916081df0ecc28f80ee807300e4005811b0b52027407990ff06f604bc18a83b2825f00e4079811b089e037428c80d281e7003c079800b0e3200e409788f32ad104be079800f00160dec05a863a81e717b4396800b001e0db405a863e81df030405f8275171102d60c686988073003c08d85a90bda05dc999836d0e59003e08d812b0016020403f80ef025e098c28f851b21a602b417e87190e2e00dc1bd851b0a3e147428c8503031a062c06980d702a2015c02a81bf064a07f416984f703ae02d4079800f0f6a2b04579803915a502d62d980b4801f1db40bf80f30f6a20dc42e832b001e17ec2288dd114f10cae53a8a93141a2e341aa832b07251146325800f0bf6374453f41d793f2278c4f5894113ce27cc5cb84ab0b16075a17ec263023616a4077851f0a32002c040809d0bda0004069844f05fa015c808872a8617062c1a685c284c7046c077809d0a3e14640b19242828b147c28c80d6825f002c040807f0c7d03be005807f023616a404e882b076502d635895508017046c06e800a8147028c95c87a9157a2bc4568803990ba192a005c11b0b5202742f6818b001600e41a380cf01de071428e814514b60ecc6e9872706f64ccc05a832481df062c01c800b068e03bc1cb805b055d03be0778021007206fc00583470256046c2d4809d0bda04bc3d886c91ba6055c0bb8727006e019c2288262825f03bc08d85a9025e280c23341bfaa6a551a097c0ef22fe002c01c8347004204ac08d809d0316016c15782f12a6a06fc0ab93b70212113c097846112e61aac778412f8a06008449180010dee18743a9862f0c620f7c33d80910b9e194c09789730616206c0368906825f0f7c010818d08fa374476282b9038635d409746538c863b722e7c021031a3dcc2e786431d25173e15c8f4e8ad706347808f0305723c1a0dfc5a9000200dc0a3817709ee019c131862f037d1146000861f0c3a0182131c02108c225cc3558dd115b900e601c80d684bb18342284039801600e43d8837b04c60d3c077812b023616a459485cf04ba071475a425d8042062c12e860d08c225cc3558da10ad629a212ec18d0316197432c825d064915ae010818d031618342308973111229ac6d08ec70ad629222e7c73b04c5119e3a9850087231924265403984c603bc08d85a9013a17b417e80d716520e441bd872d0e7600e21c8c11b0b52098c005834f2ada035c594851901de05dc607864f0916132a1c4c941168227e2131c00b01de008408d85a9013a17b40c6818b089e035c28c83b304c61a740e282fd0e4e4ccc35c80b50de607e4aac42fd86da24d2131c11b0b52027428c83b3089e17b401c87250e560dec49a40398a3200e2005c0010016017c08d85a9013a034c28c8467076500e69b2890d09c9002e08d85a9013a002c01c92430a320ecc327826308ca139201cc11b0b5200e410981d484bb07f417e41bf8c62024201cc1bf0072002c077812b023616a450380210712274412e80d08713242450684b30a2a0b641c4811b013a09849218d350f96146401e87b9076647a42608d991441075608d809d0e76016ca7e86270a324f920dfc00b037e034201cc00b01de0084491812b0bde17b40c6818b0dee253c4aa88ff127200e44a281bf129a0b5419981d5258a13441cf874112a207e44b2835512821dac3d3826124e90756128826f04ce09cc4a085b303aa25820dfc18b023616a404e8001068a49bc118839925e2099c139817700b64e6ca74809109b60c1201cc95511fe12cc49c8021124600e4068825d128225cc16b81be84bb02740c6818b05e224cc0fc92f10d2e490a005c00b028a03420dfcd5704b9002e08480ef004204ac37b81bf0722002c43f89328ad70ae432943dd831a062caa88eab043239fa19bc2b91639002e010892313f2276c4f18941120e25b43b682e7001612cc12e83dd13a109760c6833704ba00e40548e7f12323a021eec61f0c4227ec4f3856b06761e9c01d93de872306fc07780210bda06ec4b9861307ba0e442e785fb12fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276c539897714fe096c3b682e506b215a471042bf80760cac005956e833b062c978800b0236063437b85870b4a16742d3810d01460e041d8863f14b63914410836b049e187449a817980ce04240bc89b715b20afc687403b801e002c08d809d031a1bdc01d87790a360c2c2e685870b3a169c08680a307020ec431f836b04da54dc30e8325063a093c0ce82d30212019c0bc82f514a505e60bc838702be1f443e9886911f61d3c5748309162105e64dd89c30abe0c24212817910cd0e1e0bd838706ce0d7c5748b2116222a3c25188e305da145c4b442f5936e284456c89e702f60cc41b382f48617046c01d851b013a003c1d984bf2ab500ee1858651072600ec005811b013a01241d8c5a50b4e18da1c9c30b074e00ec08d85cd0bb6556450186f507610c2e01d811b013a0c2c28f8a0307260e041d9955918220ec61d885008167008c3f880b30bc10e4e08d830b0a3e027422783250eb6119c1d985a50725119e3ad83c688c318e4228c4bb0c7d113e07d830a878f003c32786490c6d0ec62f6940087272474051430b80760c2a1c8c75326210e060868343014503ce1a780f28077046c04e85ed03160e041cb875b06e20da439386390c7e028c25d803a8703046c06f80d70236146404e80df01a20e042724385897a12dc25d83908703046c1c083c9070a1b14079861d08ca482431b43858236140442685a50b3a28921c0c4f514050d5e2cd81608657046c2f6818d03164bc41748d1f194e0abc36283490e4d0c2e00580e284c712f492a41458a36131c1d940a3823617b42ce9538807b000404a80632ad202ec01e856a80930ecc00bc51f01c5003e005811b013a17b4000800f009209c402a80170ef2146c26383b30b3a169c086872d02660d3418e913b06d60254061801901c5005e0058263028a009400b80a309a9098e0078049028a02e4055811b013a147c1d985a5021a0c2c30f863a802f003c02481450172015408d809d0316098c308860d002e14741d987c50219098e0078049028a046c05c809d0c3e04341d980550a321efa0a2c14500923abc185800f015e015408d809d0bda098c30f8631021a1c941d98d19243d098e0078049015e015408d809d25ce169c131414580920514007804900aa002c08d809d00021e2c04a85a504c70ecc0bec519243d0516138841d018612f431d40a385d6038a024c00b0002028c119808d0236012428d851f0042172c2ed8d690a3a14642f6818b028a184c2db82630652064c30f817d0d36188431f83df087602ec3a98e911d2e3a547468e991d3e3a841f581c30c3634fa194ced504763a72131c11b0092147c28d8021028a16dc28e8613001600040518233011a06347638e8f0176064c0bec11b0092147428f8519001e17b4000818b0c3e18bc34d86210e4a1c9c02f85b5072e4d0a051c11b0092146c28f80210a3a002c0c680010146051419486130b6e05f476341938d560ec2051c11b0092146c28f80210a3a002c00081450652028c0bec19305fa1aac319808f0615028e194811b0092147c28d8021028a16dc28e861304c6172c2ed8d690a32140c00780370426002c27380011dce0cac1ab8067011e125424d86331dde3bac1d78d830882110c051817c86af099c08d80490a3e002c0c6949301c50cae2db890b145a29044a489d304c212cc1728d348653046c024851b0a3a147c01081450c26002c0008473011e0c2c4e9882705fa00e2185c5ed031a2f043aa875b0c3e18da17eca2d148217ec4e942638a36147c01085cb0bb635a428e818b028a098c30985b708e63b3c1ef8ed084c7146c28f80210a3a062c0a286130b6e3b540c983c71d59064e4f589d30c660ec20a2c18d03164fc40fe4049801e084c005811b09ce02742f6818d00020124397861f028a0924131823317820de4964836b0e7611cc3bc85a50e5a280c308860d0a5e35ec0dd86d105fa0c2c6c18329056e40dc0c99050865342840c9906c86170634aa882b7204e064c80542fd831a062c17e8d832aa20adc7e342fd83163fa47e682b78c362e0a131c11b013a18ec31c91c50ef22d2c91884b729d1064e33282990d06064a0a2c0490c3e002c08d809d031a00040a28249178218ec31c91c50ef2280c4264249811e127437341458092187c08d809d0bda0e5c3ad86390c6e1cec1b887790b4a1bd43648a030a01012604e810d0766193c0868049001d03ce2f687250b6a1c9a024cc0f0c49003e005809d0bda0634000800f0c42188c086804901e60ecc398808f0c761d545e040f38316046c28c851f00b603cc06992f1167503ce0a2811a8093062c13885c301e62cec1a28048825f13cc1d9412b8d5600e2086c11b0bda16747ea40f3801e188c04e85ed04e2130c26887330765012608d851901b1003e0c5800f0c3e09cc70784d116760d142f687270e560004024862f0875012600580010262012408d400f8316046c8b2800f0b4a18ea05dc8271376247c0348a34801f17b42f7818b0c4a0d3496283a729d2046c04e800f00770ecc594851f2685003e0c594e90bda17bc312834d258a4bc413782510732002c8b280010616023404e84a1001e544c0ab80bb01e600ec095810d025e2414496890f02f60d643b78248825f002c413811b013a0604097835900d225c45148a3f146a0ccc16e8779224217e4516412f8016) (q (ReplayFast.packedGroup 6 0x93c39081b1036d2306247928307be541c460843927aa15c41fb891c91830f7c1e288c08d7f1afc24783df123e2d241e293d4923f1afc24792832a0e230421c8571123b17842724919818e3e42460c3df25062f0c0ea85790b4e4f6427246bf891e51cc06b80d925c623040ab93b50b0210e2201c48f258e54dc32689190d7e45e46da87150c4a115422f83df08060eca35fc48f2a6e0ee45f8950700021afc2f849198762541a48ac44122a924361678d6c921711cc69649098dc607dc5f549058476398a0ecc1d903b60c92154c1d903b630c41548324920708643f08e7a91d70fac94448c98432111c3758d248e6b34fca26848c8dd71fec3fa879b19d243ec02283bf001a06520ffc2e70f9506c612585a1036206342f88c0111d64a1c091854503fe19d48a245678de23b8437541ff849606c42d08c01031a17c447592870246042439187170dee159c4be81ff1555159e1348379064a1c5c0d885a1180206342f8824b0c620ee437b86350ace1cd446448eb81c6497c07548c981b205540a485508e6b0ee42b8838d0aa203ac084812304fa2a340ff89788acf0ee452c88c914ce29b42b38571071a15440758109024607fc4ba456794da0c9c52e85670e6a23ac8f492db140a0d2c06c48c9894e12942548cc500362d4a45fc51916d11cfe337873f0d3922e613490c2916309bc897456f8ade37722f1c0310bc6214424a8573189202540b8855291574fe429083b291130cfc192487f8cce185c44f47518ea21f8a436c1c304761f92433c1af094711cc4334427907e212c1f583d507ae22cc21383c10b22128c5f485650a0a523203cc0f924aa009413a807903f60e5c1788b4701a1219e1198c4890c3304437a82f926892176012801f00f609ac3ea484f8c32337241bc6190572209e1878184904319a444a481b8016452a405c0330a9a04e2267c4cf07d20f02402d111035520067398d248f7f111ca518e288f7b03b4072410b843202648fb823b0fb21f7c3cf879b021601c23dac51f13451ec626189a28f53141ca0647a793aa274c002473385e23912397c02f01291cae350862d099a4bea33cd2c7242211cc33c47259b4a06d238fd10123c91c66015951e8dff0fcc98e46e780ba017c10989208d571b4c33092b48d3306e4997919a8d2f00bc7a5468389c6035a33fc7410c4d19ee9ce843d08be0eca33cc4411831197624983b28ca70bdc9b6464ba10614ec83b46498c32186c848464785fe14bc412462186da02322fdc2990ad1178600583b71735173e34e86a10a464a3a2e2c4ff2562369c07c85bd8b5a044a2dac3ef0396227460445b38caa183a2d8c11b03e207b419245839c4e22ac78c83111e4115ee2d292fe8adb3c1410c8f4a824f049c402456b898a181429b449983aa0f1424c4569839e065a288c39926ed12662e684988a1f19a4405432f865e397a285c505119113ceac1805a898f0b6440044af89b65532246c6611c590e1625c838488fb0d9c2bd446b8a221712233c2dd24c9118630c886c889f0be472644258b9a1bfa1e3d2f7034507fe19d81fe82e70ff40b9439387721eb21c3d465198d0d5e1b3835687030ee43de43398b060afa14ec5ad0539045630381148657142c91c430b8cda52f2182c2eb17090bd624d83de857f15cc18241d58a423de20bcc6cb0b4e1b2208dc2a90e8a4de2086c1e70dd2183a00dc4c700365392079c77f07720014010802d2519033628e83b280770ddc1b880e2801f00ec49e895512b645c44b488bf12ad002e00580cd001e172c0ea40cd8016003c06694fc8147063405140cd81e6002c08d809d019903ce08d809d01e60ec41d940f38b9a002c00781d4819b13041d989a30b4e4f62051c36b25c101267688ece807b16946ea403b82f605fc49e400b82360124005851d2619002e079803d0076002c06680a281e7012427e811a8093012401e80f30076002c08d818d03161bdc18582bf014603342c385a50b3a04341d8863f04ee0dac127864d0c3a07ec0bc831c81e70e5407942bf8236146c28f803d007606340c593f103fa0afc31b84d50042391c31c42bf8076046c28f800b04ee0bd4071403d8076002c3a98af52616046c3a9803b15ea169c0058017013a06340c583b3067200f432b81fd04d20afc31d430b838a476a066c09d00020ecc15d8461031a033215dc48b0b620922066c36b15c5012601d80490cfe046c0be80d1057600ec005811b013a169c3ad8753019a0eca15dc001001e00ec17b825f013a002c08d817d04920aec185859d0e3e3864313430b801617b4000872502660d0c89d846b27ce4c4215dc001013a002c08d817d00760bdc12f8249061617b40c582e105761c940998343063a11ac1cc93e70b790aee0c6818b1a3203e415d81fc8617034c06c82f3109d012608d804902fa028a17ac18d03160bac9f881fa8147028c04e83c70765012600580a30076046c04e875b0ea6385402480cd813a06340c580cd074e195c13483390c7607f415fc779033b03e426a40cd9c2a4c2c01ec18d03160ce40fd403b801e002c08d809d0bda062c37b803b0656067415f82af109e0c9c1a383490e4e1d4c75a80e30a3e03341d982f5137a26944e489ad1396143c2b3867905ae00f48b485f7138d0bd617a8627007b18bc31884c100790c263b5876d163d0bd60bd8a071512) (ReplayFast.packedGroup 6 0x1c5c25e84a112ae18cc31a823308e6043c059849705160d5407584e707b2360c42181bb2ab2008c7528897157626cc55e891715921c3c093c58f024d125e4d68a8f1506328c0bd83590b1e1da4385855f07d2385a059c06f097208cc23982b106e220b465180b32ab23ea2244c49709120c1a3dac10f061e25d2381c03722c912b6005832300de25e45508001074a08cc4c18473021e12b44ba85d708c23ec2256c00b064601bc31a8aad06ce05ec3198aa512f22a842af84ad0f6a1c0c48947b58c6a2ab40c690c7226a12f48ec89b1060e2a4c53985a50f522a7a381c00b064601bc3198aa50c6a2ab41b3898304ca002c191806f12f22a842c7815d0fa247a476d4307813a0ecc24f851f0a520f8214fc00b013a00042e68553273901be08780c700de08d60058b4280df0004037843f060e01bc000843f053e08d2183c00b0e050a7e000806f087e10ec4cf89850c6e0a7c26087b4853f0004037843f250e1fc2037c00b013a0c1c037855512ee168414f87f1930e03aa14fc06f013a002c2aa82358b4218fa037c00100160c8c18383a51536267c04e896d0a3e26842d383b3053e28ac037809d0a3e0ecc0c6818b0c76386443184c1098a277c3f8823507920f7c54981891d390a7e2d38001074a2a6c00590c70c6245e41bc8aa50d7202d44148aa7053e268c48949a1933e002c1918a9b00020c1c1d28599155a18fc1b389870c6e29cc4d388fb0fa626824d3c00b06462a84087818d22520ae4ab849a1a18e002c191835700d6244c8ec841d04be46fa4b6c30701d6262c4d0800b06462a6c54f8aa1233621f41e88a93133e0c1c07582ed00020e940c686bb154e25b489a91d92926359441689130b662a944d1c9df00d608d42fb8bec92db26844cf800b06462a6c54f8aa1233621f41e88a930a52027431d875f12d926864cf830701d60bb40c6899305a20dd431f430780160c8c4cc8aa1133e25d49998aad153617b406e80db23362a7c3678a7310fa1abc4d08307217d26867a0847b1f5d0c1e18390b0933f263c4cdc9970c7d2666005809d0b4615524cbc18d007636e24c7c00b2666263607292d901c5262e31f8987831a44d48638d650c6d260e063810e92ef002c04e937c92eb3e44954800b20b90d6e0058557021e0c8c0c695712aa22a841869336821f002c04e810f06b608cc4cb94790c7d1c16005898e8c3b18340c6818b004207f40c985b71dbd0d6e005810f1316002c087809d2862261c087870506b625dc000843b0c3a12fc22d89430c0a18da30ec61d00160c8c54d8a9f021e1c141ad8a9307a241ba382c00b021e0274a3c800b0646187454f810f12ee25d404e85ed0d8e1f347cf90411caa1fdc3fd90cd19d250c40c6901303163f7c54f80010876466c54d844120e60f440d583ab15260efc0e0908520d23b8c1e292408c3b043c2f68987131a265c38285a3133218744bfc6c713251876000897708761c142e585cd233625d431b899b0c3a466c0058323130625fa4cdc60508b6105a4c1c00b12ae266c37e89831601266e58283d1159126664cb89870c7d265e005810f131f167c381498d821e002c4c5c09d0b3a154a4c3c10f130b002c04e9478877b28c451b83bd14591c16005810f0e0702742a9410f92ea002c19187031542261408745838322327a087c00b06461c0c550810f12ee000421e843f12ea06347c58f830b0628743118b0d0dfa2c4431a8a3b092a08ec79e470380160c8c4ba8977000210fc81d8703130e08cc31a8aad0e0a3e6c30c9298930f1c0c4bb903b000210fc0058323031a28ac806823b092a3d72381c9772076000421e843f12ea0634087870b0e060c4c7c18583130e18d424a8f3d0476290c31189fe930f2c943118a268b07002c10c93dd0b052616189903a92f3002c04e859f0aa925de4ba800b0646155c4bb89791f3525de00589769307002c1918aa9158a0f444ab497f95362ba437e8ae492ef155c4bb497d813a45fc919851b1df1043e005818b021e3f2a4bcc307207525de4ba800b06463e6481c83130c962a824bac00b21051b062d586c092e70d3cab649719d8a3bc40e18eb692df13fc075496d898a0eca4b5c43912d3121c32e4967898a060a4b2c4c32811255e4ab903729223e3a4abc96512ae0c4c83a49659f2e0c3c7d54963897e105a4abc311061a414a27cc18b031a07f2097c4f9025d102e20583b292ab00cc242843a929f117c22a89a31ac125362ce85a50871252696c8c1301c5251e3699306928b119420583c8927f13d41d949378c3608ec8f281851a4e1fac1ac885927ee30642af84348f131e2459a8937039e4062360c6c1265924f611990d892774034494c0c71f09123e731910712691086650931e88071d94127863e82ab0554247892908720f7ca83851b0b3a16142ea85770ae2100c4519117084124e622f845507651c5e825871706260c3c7ca4717a2a63e322a0c0c720750556247892909220f7c21c85410a8e541c28d83b3098a18dc3ad863b02aa1c5c315805380a62f0249bc1c1166924d60e58600925b3b34749823b1d7d24a6247919b09ea248622f891e923b4b5419248c1a06a031c7c646bf923240ea0aac48f0d7e0e541d0839f1182035c06c92e302aa247448fc3df233613ec77c491d891e4b8c24884390a8e0f7ca8383b3098a360431d863701be))) (q (ReplayFast.packedGroup 6 0x2ab41d2859b297d08d6004800b06461aec11a8aac847f02cc004800b064617b436886c7047e18d43178a2b04b22a9211fc00b06462a6c00485ed0da21b1c3af8a9f0a1202cc352806f00ce027400082c7052e2a4c11f817f01ca4f2c29483b2847f09440c6818b145618ec12a89df0c1207ea0bfc06f00160c8c318807f154a099448940b380121a9400583230002062c11f8aad25b21aec54f8aa704ee036c0e982c7016618d43188a9b154a129c73885f30bee22e44ef40b385ce05fc3b6850900121d843af86a500de002c191809d145620ac1d980b3153623e42c88325064e154c2f18aa106b625d427782391b2221e214bc59107a204b443b84f0816705fc3b680090d4a01bc0058323092a18bc0408979154a244c55084b50166142c5498521153909de0058323001208fc55686bb154e4b6454f850900de1d7c04e827701ca0a5c4158b2a852f0024352806f00160c8c00086350c622a6c0478aa504be129c4ef8dc90bee39ba13bc00100160c8c1d28009047e2ab435d8aa725b22a7c352806f00ce0b4c17682eb03a6277c13b8363145618d43188a9b154a129c26442778b2a05841f187ce847f0024352806f00ce002c19185ed00021d2411a86c701c20e942cd823e846b01bc005832300121a9403380010d7a2a7c2c9823502e20e9411fc367297d08d60378d7700160c8c54f8749013a00042a98aa110a221f411a83b309160aec3a68a9b098a0f445494235838a00240c5823481bf1d2400486a500de002c191809d031608cc1b2882b0c7e125424e897907662a842c6912911ee45b406f81c5046b14ac49240df80160c8c037849512f22a8404e849d0766126c00486a50bda000455386c70ef2147c6b48a9303a655d443e83eb0f750026037810f00160c8c04e818b0012304c55680df14564c0c415863f06ca0ecc24a80810a0625e44898aa10302095c11a8a7301c2222c54f82d3038a0ba4ab98aa70f9a0cdc525423580160c8c0048c13155a037c31f806f092a25e4550858d14560204489825703020274981882b0766140c1b286390ed2043c0c6818b046a0ae415981a72252277c47b88fd0ffe09dc8b68d91154e1b5c36a85f3052e07ec1788a4a846b002c0048c1301be18fc037849506b5037e0058323001201bc0458a9b00fe244c25480670002037c39b888b0d9a074c0e289df154e09841fa40df80160c8c004806f01162a6c6098aad00ce027453980df047e0ecc9688a93046a2a7c14d9293025908d600583230012304c55683610002037411a81d2847f002c191800918262ab41b0806f01162a6c03f8913095206042cb86370ed2019c00084c509822a4c21d8a9713322a842af88e30f52145454f80dd12a1037e004817100dd0026005832300122ab406f91790b4e264a06fc00b064600245568001074a01bc04e8a2b012a02343c58495093a18bc5a58979265a1d94552850315420e5c1cc82590b1e002c1918a7314560d8c0378067021e00040c581610f9e1f443db8807047e0acc0d389df04be46046fc81d2801300040058323074a01bc033809d0e92166c1b38359053e0d5c3e787d10fa61edc40388fb0e9e002451580950f1618e424a849d12f20ecc55086fb1552187c5048253047e037c54f80e50a561f3206fc09d00de12741d9850300160c8c24a89791542126c53980010316139c06f87790a3a074c6b48aa72ae621f417387cb1a8a55d2004c00100160c8c1d2806f00ce06341ac829f14e60d5c3e787b70fa60d9c3b4817b03160dc44c9824505a2385406f839f038a0ba44ef81d3154e292c28b81ff08ce37040048a0912f6244c02a8230853f00040058323074a0d9c2cd874900de019c04e86af0d520d5c54f8aa70fa6147447d829f04920aec04183b30b3a10fc4d343598002002c19183a506ce166c0378067297d0cde3b68299052a354a183c18d23790a7e04e8001012a1e2c2d283b2846b043c0058323031a140c27a84f70a32147428d897d154e2a4c3548235214e425c16c83ed07d60cda11ac4c720360fb481041138cd6213a059c4b10bea39c2037c0b300de0c1c089829f00de169404e800b0aa60ecc28c82348517443c0d64235822602cc04e93dd248504be27b82d0822702cc03782350226063401d8bc10709044e037809d051601bc0598e7700de08d431a80b3025e044c4c94235816601bc04e823505160c1e2de80e48517169449f849e825f02742f6849f025e1b1c0e683e0846b02cc4c7828b00dd02ce03780b30b5a4ccc9428235060e0a2e25d8638846b02cc99985ed00de16b406e80db0d9e260c04e84870766221c7db40b3930601bc059828b046a121c239809d0e0a1974000843d0882147c292852907c245fc7c78f8d02022344751428b816601bc04e85ed0c6a121c24983b30a3e14ac4bf423593060a2c11a800b06460634515823b1f090a2e4c18f3e816701bc005832312f2049c5509577051602cc0058323024e28ac11d835a8517002c191806f12f2049c4ba8aa0824f260c11a40b3930601bc239800b0bda06341199135218e18d431984ad0912255c14580b3060e169407582b1105a26c4651899307ca1b1c308802318223a9437c871681670a2c03786330c6a25e425e84b70166246c56689b715b22b443da8359024d0a2e087800b031a4cdcaa840b38016110403784b90792) (q (ReplayFast.packedGroup 6 0x62c81494531f9102a64f6890713ee27c40c085ba8103003c00480d9029214ac005809d00023b8404080eb059a0c7c05981390766121c2a74081801e027400480d90292002c3a3852b02ce015e39883b2801f0204054810f0a06172c2ed812d00120424005809d0bda049c0038025080a003c1cf82eb05e2038c07481630a3203bc8b0869f006e118c9ee8747024604fa007c10f024e04b40128057015209e4004800f02ca058c317832528fe05340ae817d01d105762f680e10d8e1b32007c18d00ae02a413c812d024e00940c581fb0be6043c00385030012002c00080e501c6146427b92d91c2a0b841a981390672035c0048109031a062c68f8675001e03c441e87b3164227243cb859b02b9049e0548057021e002420e8c0d1b661464a2440a9821e04b40c6818b024e147c28c8021015207f4499953501ad02a6087812700ae18bc096851f004213d428c8d9b0a0606340c586130b6e18cc06b943f12e216dc30980210316278c4fc8941120e274c4fe8c711bfe07fc259825706ca1ee423c8787015200dc10f8e0713a1049e02b810f0a0604b400485ed00020f8404080211b660394074916102ca049c31786c70d9a222c2db807f05d22dd4094c6131de206340c582fd125a04a47468eab04763ab2094c61307c2002c0c6818b025206240e18ecb152504a64f889f91282275c4fe82990d4e2cda040c0fd021d015e08780fd0102015c0968473001236cc072815902510206096816100ae008c0c9860d021e147c11a4057821e002c0ce80570a3e13dc4a44057833a043c2e5800b00ae4cb460980ea80af04b41f0800b02c2043c2ed80090bda000436582cd0102458407e80252762039405f83a104e20c7c12887f300ae04da128c009000210f409180628103172c004800b013a000404084950a9e08fe6d58138833b4b9c087823f0202067211fc12d021e0584081860d09aa067675786388207176c1d3810327610586096860d021e002c0c6818b03fa040401084d51c8e0bac07180e909ee304c31c410f825a11cc004800b013a17b4087815902ca058c0b383b3097612dc25e83c90252037406d83e112961b2c36c819d05ee04b404e8009021e059c1d984bb0c1a11cc0ac8163097a04a425b83c901ba0f842f680db0d960594005894b0db205840cec60d031a062c0c980231ff640c484d90ab1df6070433e41298c1a002c0c680210c3a13e40c985b71d8e3bf476a8e9d065218641878d28821f04b404e812900fe02cc1d984bb097a043c07d823e825304b4004809d000204a40598131076612ec25e860d02c208fc0a4819c847f008c0c9860d046b16dc778419d813a04a405983b300020024098800b0bda0324065869f0e8e1cc20b0c12d033a24ca094c09d02c216941d984bb096e12f409441d387320e8418f41298012002c0e9834102520c7c6ef836f0c71074e005800100be18a419f817f89a20e6418f4161801602742f680eb06d20b8418f86c706861cc45a5412d801202742f68779097204b45a583b30d8e059c16f80b2825b02743bc80090bda140c294852125a236cc0728165025a0bac70a801b0d4a1b1c31781438286248c004818b01a64d0c091867502fe2cdc4ae896112be256c0b088fe82ff050c57f8af3162a2c2c4978161896a142a096c009013a1de429480e502ca4b4429085030bda06340c5812d05d20b4435286c70c5e50fc19282af04a2034c33a8123071221cc17286d5166e23544b091e90bee19120afc00b028b0cf418f412d8a521702093c5ed031a18d486386c705a1044e0c583172aa1043e0e284bb097a097206fc30f022502ce00480010b3e16b409c408394ea276c2fc8a8680ff002c9e64009824e0022037c0e90dba222a004c06f001602742f680090166020c3af876100fe20ac1d984f71262252a03fc00901061d843af800b064602cc539806f00ce043c04e85ed000218d43188245154a1dbc06f894b038a0c94193812d126205fc03f83b3122606040a2815f13be0b5c41782b502c217e454984bf08760d6a0b0c00b064602cc03782450012020c3b0875f0bda037c4a581c50c622a94096807f1226019c0af89df013a24c41d9818b1b9e2fb445b800d0f5e2a4c5ec84bf0e05057e0c6818b03f645ec2f98874828b002c191806f025a01fc48980830c62249c552412d80160c8c04186351536037c54f859100121d7c2f680b30ec2252c539806f00ce027400083a506be05843e88869025a2a4c29393cb0765037e0058323010618d454d8631154a129c3b780090ebe02cc53986a500de019c04e80010d722a9c16d80df074a023c0bd859906be05145498bdd0a26233446b88650f2e223c240815f084614cc2aa8aa081bf002c19180b314e6002404186b9154e0b6c31a8a9b0c622a9425382330ebe1a940378067021e0274000818b02fe01fc06e8553288a244c49181d30f562a841ad85172ae60ad419b81e28107002c19180b314e60024352806f0bda000455686cf0d921da406f8361038a28ac122824d064a0c9c041807f01ba022c48981d3153618dc89587ff13be248c16c88fd04c23642041c00b06462ab406f8a2b016617b400486c90d9e147453983610d4a01bc033809d00020e94124859b010644a454d88fb0fa6461a059c0090d4a01bc033800b064600040598383046a2a9c11f92d901c2) (ReplayFast.packedGroup 6 0x1cbc0708dde81070204041802500de003c09680a3083a16dc05d8e9a81070124007809d0a4e0ecc04181030c0a25640934129801e0024005800102d6023c3978ddf0b424b9a093c09d0092149c1d9806f038a043e1708e328207027429383b3038a003c379839d083d020e04e80490a4e0ecc03781c50072003c00f80830de61bd41ce89430206057400585ed00020c7c0af83a106820cfc35087d5078a018a081c049038a027429383b30106020437a812700de00e400780090bda1cbc05580b11c8a13443508dad0c59020e0248605013a149c1d9806f0016020c0ae831e810700e419f862680df00240008083027202743c68083009214742918009000204e40e2818b00dd020e0248009013a040c09185a30105040e04e804901c30394066c59d019902060b3800880ab062c1a580550b85012601c80090bda062c02480810246038434d80d725ba4d0a078c59d22b1038600480490102048c68c80e4817f003c00480bf24f21cba040c00f0012020400081390016038460985af013a0ecc27b85ed031600e4024920b040e4d0c0a38149087e2dc4238821c81c300240408d3d001e266a040c009009205240058121063e0da407140498012002c04e80d100920ecc04f815f1c7605b4040409f80120004a99404981a603440c6818b02fa136c26c80491a3e22ba024c18b25e214849a385030b961334149803906120024005809d0bda06340008d95194e0ba40988137055e451c2a78163064e44d4000800f0876110431d85ef0bda06340c594f9252a135419a9569124616dc04f82fd0092038491a8eaa8093062c02440e1813e0bf435880f10f6e03841ee8205042a08e41738dbc81c306340c58a0d239623a44e8409f83163a2475c8ed51dce08648e540398012002c04e80010072043c04f80e102060ecc3b28129026204bc06887c101a504be2f6851f01b61b2a094c09d021e038408183b301fa027408780e102060ecc005834f0e8e136c01c809d021e038408183b300161d941a787470a0617b434f84f70d4a003c00485ed0d960ba41928db301ca194431d80b50285040e2d785a1027d03860078009013a04bc07085a90766147c0b1899a81c303840978009013a059c45783b281c304bc087809f0072003c004800b013a03841cf82eb05da0ba40a9874702c2059c0b189970766135c2818521004a040c2db812882c316a459440e18bda063416880e10d8d054e005809d0bda0e7c174869f0e8d04be087809f00720024005809d0bda06340008131069e1d1c0b083b302a62ca434f817f05d204ba0bfc01702a717b40a94161821e04fc01c85ed0b3a054e363830701d5027e005809e827f00240058001026604e41a7831e821f002404e8001021e04fc0a983b301ca167409c815d86d238ca0a9c13f021e054c28c80e482a704fc087809d00160e543a38399072e00e400780090bda06340c5869f2892054c296815d018200840fc81bf0b6e05841bc92d901760b044114161801e038c1b8863e82bb002409f800f049a1cba0a9c51b01c904fe0b28008821f00240b2809d00160e543a38039013a2cac1cc80090bda000402b869f019604c4099859d06d203aa02bc009000203240988133194e205201cc00f013a071402b80390a4e0ecc0878de725920496004816700160634000831f05a2205409c410f813a00e429383b30ad604b201cc039021e049436d8537013a14ac1d9812d801e2562092c10f01f20492093c00f00120004a8d412580721a4c04e810f0a560ecc005871d22fe015c0c58a5b038a00240c6800102ce2364a70918d0ffe054c1cc8629063e11c42a48138821f00e4349818b14b6035a077c00f00120004059c16b011d02062ce80e480af00e4004809d031a00041a78343026204dc2d1881c8073062c52d8009001602740008747069e0d0c09881370b4607ac1d9400f80ae00e4040800f03161f14398808101de015c01c800f013a020e46283b28103027404085a5001e14741d9808300ae00e404e80810b4a003c28e83b30316035c52d87308103015c01c800f038a002404e80010316039407481670246222c040939d124a0eca040c00f038a015c01c800901ca03a444586bb02ce36cc1f0849f09761d3202bc00f013a1de402b81cc8073003c29580090016027400080390b4a03741d984bb096e12f4040805f02621cc4314834302fd02060048149001e027429580390b4a0ecc25b84bb031618a40409165046209bc308871d0d7218e2040c1470011015e0598081068203ba01cc0f9001e14ac04e818b021e00e452d80c900ae03be004800101dd043e007852b0012027400080cb01060ecc077c1670b3e04ca041c4b70976003c00587310d26558201cc00f0a56002404e80010316236406c814901020ecc25d84b7097a00e48b2918e810300240058167016603ac1b4831e8073003c00480d90292002c040867511b207140c584a1097612dc25e862922ca054c118861107321c7418f86a500723834196811313c627b44fb89e701521dbc2df81230b2a269201cc3e1096e12ec308810f0d4a12f42e684a1001e002c04e80ef0476121c31c854f0d7602a40d38083007102a605489f2821f45fc0008a2d0f4e0ef409240ef8d4a12f425d85cd0942003c005809d031a121c31c854f0d763b14308917f07c2190c75980a9031a)))) (q (q (ReplayFast.packedGroup 6 0xda4aa082d081df3edc0c68f851f4607840778f7c83f30ae43348c9e81df07e47d38fb31f6a3e6c0e183eb053203ba0fcc05b099a3e9c7d981c300a207be15c8f9a83c33e8c7be8f9b057207840f78fb505324cec8e38ea7037602d420a80f91cb2038a0f7c5eb0cd23eb402d84f3099a0bfc7c8861b11c247440f5c44102850786000866905723eb40ad8fb505323e4430d871f10423cfc87d90df038b37c40cc41bfa19a49c20c6cfb7031a3e141db815b1efa06767da8f9b05720a649ed8fb2831b3edc2f0818c832708cc8ee418d9f0a3df47da8f9b05324cec753840729f253840fb856683170ae464f41898382327a0bfd3e70d824b1a0bdc4cd00b50586071932301d102265c592f50345001600081b9256213fc4b78005011216b435a415f855a47d427186a282bb03a40dd93e282b700045cd415383d2053620394e08287084c908413fa9c22d945f5412f855a1be400e8682825b1d7c9f3400f80020ed407c800509c648cc88b80d7068e003a095c3fb277d04a600083b50f59049e00088e524020ed43c18004824b0ff403c40878002021c8bb407d83e64d8c6cb92451b1e01f4ab44079a4aa46fc03c827505d607ea03cc00122ee48846b184fb00f1046e08d85b1064a196c9e841218002460a089c1bb2815043e0ee952a820707740db40efa4d24e640cb40e1800217c2066c4cd0526465a065c843219a0f5c9c181ac817f35641bf40bb837654aa05ac0251dc2184a043c4ff256217140438da681530a840f740a3800245da04fc2cf2a0102763a9953681030ecc4ce840107bd01fe00090ba80df11cc2474057881e102a02ac0010f5901460d683eb276501262928521004100e625b93aa80331624721400f8b0201440ab400d816e078400f400b800a000600c864f0001002618791d08003003c004818d0c6e18ec1bc800d0002058c2754001801e002c00c85cd0c6e18ec0008009031a062c25f84c31afa00846e586110b6e00e407482b110de064c30e80491d8e3bf476a8619104d00e600c84c3000212fc00780091afa062c31d818d0042372c2db86110c6e002c2e691790d72064c778400d8002002c4c6400180ae015400680190b9a003c004800b013a000431d806f1afa130c21d854f007101be0078637001618ec1bc80190b9a176c004809d031a000412780a30272153c4a7843a80ab003400c85cd001e0024005809d031a00040758055279612fc262843b0c76524c051854f0271015602a80578c9e006202ac00d01d6006400785cd0012002c04e818d000201bc31d82cd00aa524c05a80a309963fc409c4055801e18ec00c8009031635f426180af22c901260c9800f233604ac8388f68801b0064004816301b6059406e80f90092028c32b806f0032003c2f6818d03161a9436583150c76372c5e0800d097e18a2006c0090f0a003c8cd80190942184460886750df2015406480cb024622d4054876f00ae06040068a1d142e1d2c50d4057822600240848917122624444878fd3061e09f2006c113001e466c2f6818d0316060402b800d1726086459640578032128455c8abb0a162ada02ac00f0032132c2e68009001602740008ff1026d0126007800902ca058c00c818d049e193c31d4019801e015400c8009013a000402b80490766020407581390b42262a024c0fd0091015e024809d1656028c04f805500fe081c024808101d6015c2f280d8813f015400780190092002404e818d000214941d980cb0102027c09980eb01461684a49863e80ff012404e807f07320e841d38125165501fe02a8019001e01fc4c980eb0c7e0dd4183407f801e0024005818d02ce0594201406f801e002c31d86371826264a02ac049001e0024005809d0002147c1d985a90b3a169c09c8ddf0c7d0066024800f0012002c04e80010032147c1d985a90b3a1cbc01ccddf02710066024800f00120274000919b007214a41d9816b01de1cbc00c826b084a1c244c982071362015c38c814701b20cfc6db80628073012401c800f00120274000807f00de071429583b30b0e027c0b580ef02721cbc12f85a11326003c004872f00aa019c2f686a50d9e26c4193834701761dac0708103010626cc5648a930dfa11f2037c07f0092003c004809d0bda000403786cb0d8e0bb469e8163189235f42d0813113620ecc0a68101017d01be0078009000203340378169012901be066837100dd0336024806f05da222c183407f80fe003c0248009001602742f681631892264c6ef86c70b422caa03fc0a300fe019c0248039001e0024084800b013a14ac1d98587025205ac3ff872f06d618c4722831f064e0cfc03782e10d4a02ec3b580e10206020c52789b31592278c0668a0c8207003c004810915d226ec52b89eb019a2852070c009021227045828a5f143627c4066c17b02b60d9c16e825b23e502ee0078ae5158a2c04041c507052d01be38480088093002404e804900de020c3ff80bb02520ecc28e8db2817701240e2806f0146002404e80010176147406683b30b5204cc2f28e328177020c024818d038a062c03780a303f6182c05d806f06da039205dc06f0146062c0c68049038a020c0fc80210182002c18f815f259d028e00581d2810701bc024809d01060ecc28e852301ca002409080d2810701bc02481c5021e01bc024800f0012002c04e80810106) (q (ReplayFast.packedGroup 6 0x53840dd8d828a2f19345e0824f0e7209a41d385b32436538216fd3e7258e0b7c3ac8515896e127a289c00120ed142e30d821088a31d4c22891c48a07070c23d83eb10321cf488d4427a222109a27cc447280d13c60fd91e2829b0e84978957a823b00d40054119a4b2031c0a68001098e11ec81d8117847604743cf8077022e046488a411d8c361fdc42a811d223d12d682b903b096a416a275d079294240e226bd3570c7d05360a69258823b04749fb414d800205341c183b7098e150430d80c720fa21b426ac65f01c113462f09058829b131c1c181210cbe150430d823b018e1f948d381bb029a3b72265c2130e7113260d281c112e103de32680f6898f031c83b44b5838649c2259c66f09e502d60dd80b4896303449d180d688df542c987931e8003000423782e71ef912b60aa8fea895300cc051400185fa01fc00043898fd62afa000c2e7071200042548f0d1e7e3e8c1b783e31f65117e22d896a80030b9c25483bb07120ee47868f3f06de12047d98ea702b60e7407c845508be490c000852109c912a61c48f9089430554837449789ce36ca247c1c125590a2e07e8db301c6139c158828a8913116ca4c4481843207049138abe88df031c237447d88e601d223cc4f710c111be1c48fd888cf0fb4944443f89ce05646d3404981560122207c6651ee10e2603f8388881707041f687510355100e9e1860287130bf41c4440183762cf21fec95300250fee47587de87eb08cc04843e38772116c1ce43df9de23a1c1b78ed287130e2492c83dd018e3c94085903a87bb031c76e43d18382516c1f6920c874b0ee40054389874a0e221decf6f290a3c121d2c3b90212002c07c839d08664b1c42e882d02c10e76326916505bd012e025823887270f949344389818e0e1683e8f251eba0dbc81d4383818e41ba1b7c2191701081e1038f3e86db0a1c14693da86cf186c2f487f9112a22343c781cf07de004c6a6911b28950d9602d84cd1a8d081e16d8f0c840719a415c871e83ff11ec0ce41c58ca6080a0cec4e30df248cc1f28d0881df067410380ef1f5a502c5f381bb04663e4418b8f7d1f36186c7dc85dd0fea43ec09493b91f6906767db80ef1f5a07140ce81ff295a3e447be8f9b1f6a362c14c90d9113e08cc3f09384869f1be42718315001e48cc25f841f0ba603f487a8b7283ff07fc0778207038a0d3c7d6819d0df2481c1f284411f4e348479f90e908e653aa1b1c64d0c4d0d8622092ae86bf1b4c2fd81cf260d071610383b51f5a0d7c7be8f911f6e3e6c30d866902b63ed414c88210bd243ec3fc88590fb63cfc14f81c486bf3e9c1a7c2071f36009c3a18fb284830904909433788de0d3a05ac4070169081e10383371f4500161db82cf00090cde0778f7d066e07fa18ec4f30e760c74a89833d0c4e1cac34e864110721b44a3d435b981e35ca19bcfad06be3ee430b80f3066e0d6c7d3433781e63e6c7c88fb9076e0cdc14c80551f690d7e7d68f9b0ce23e4430d81211f4e0d7c1ad86651f690d7e33886db09e61cec34e856124d90d6e44a85e921f6502c0dd81e9032e3a9c14983ed2afd0d66421945a840f081c0ff42518e820c92103cfad04a23edc7c88fb90c2e388c42c887f0f023e6c6c5820686af1f7c4078197233e0a421a9c47b28b50d3e4ce891e866f185c187833705620a44404880d21f6435c0cb8e730bb90cde30b81b7037206ec11981972206177219ac441242109467be83351f6e3e8c7da8fad1f22198430d81a1113e33a43f082511f350cd6077866f09e615843269215021a222439c40ef81de3e12196d0cd10861d4c0d681ab056208cc61294870c7d0ca63eb85fa864f558c9194317876a206a077c0ef03fd07860138fb281df03bc7d6819d1f22362c07990d911324744119885703c103ce7dc866b1f35000600080f2862b0004725430980024302183c00107250bf6000877e85cf000429f42e580025462170c0012a450b7e00093ec85bb00048b742db8002437a16cc0011cb50b4e00091ac8583000447342bb80021a3a159c00123650a7e0008de885374ef491040ef81de07fa028c1c300a24f6c33b8c9e852f0fac4598d43107211cc44e925d271103be0778fad04ee3e9c7c8827d8c361d4c326953727ce11cc11992810fee21541088647085d09de0008671230503be7c280ef1f6d09963c893e284b70f9437c418ba2fe53e4a7084d9245d03be077825b1efa09947d694ad1f723ecc7cd86170386062a132cfad295a3ee47cd86170572062464f8ea7037610448df42618396327a07bd38d01ee1a44917425b83fe3edc077825b1ef9097ea70922d29f1096e12d8ea708220ed40ad8fb51f360ae414c8d89238d09760008e3884b70ed40ad8fb51f360a6499d42598002473211ad11104690956a9b92c723360ec48bc40ef81de3eda128c299032e06640dd8213047103be0778f8484735384a59921083df0fac9dd40ef83fe03bc7d694af1f72185c43f911103de225a11ac2b9043908c62358014843f0a4cabf41ef918e07bc10ec1af035a08cc0dd93e717d61d2436886b2840f17741078205846607861098678833b185c30d8f92831b160c14840ef9f6e3e14077818d1efa07840ce41ff9f66009c7cd41e18cde1cec2e788ed09e506367c280ef1efa0ac40c68fb51f360a648e381bb027d0636337873b09e6) (ReplayFast.packedGroup 6 0x19341d88501238a1d4c9c482c722ca0c2c01c934282d700bc2a5816b0265096e2668d50841b225c9f490d883170b94792407b83160004077803b018e41dc81d861b053e3c9403d8edd0382096432f8d4c80f70ed4005924108224954469939500f64b1a0c5c20d000203bc01d818b24ee150426380c71dba070430d827d043a420479280290016102c2f5823304b64b1c83f8473070b06841c1c7f928b50a26149957f0fd508760e082191c521dc43ec823310864b1c239945a83170004077820d098e000407780c72076186c1e7818b04fa52ac840889f112e4444463821d056248846b193f11cad062e00080ef018e03e481d861b007619bc326825b031606eca34423596a252aa106c289046a083401d83b7000203bc0ad83dd0382031c81d861b05ca52a41b6cf2529563532144c001070603ba12dc64d09e61ce417f92bc846b000407780c720de52e401d420d800203bc0638512831719bc2798a8b0e710466122832480f3139c1f283ac80770834000807900763d5c7b6861b1ede0db4276403b80f200ec08c83b510363dca08cc079041a3d5c3348001046a3db203cc03b041a000408c80ef0dee01e40c5828904b60e12213c2b90fd253ea1c2d0ad17020dbc10983851e5d096e12d8eed09023cbc16fc02b08da4b2c0a384092585096e1da8411056603e44a292cc831701e401d83b5041a062c12d82b905290ad69108ed284b7000482a90571ae24f6c3f582990ff2446c12d9058831701e401d83b5041a00040c582948413199482c418ba0aa0f3c1da818b04660b7a0c5c47b05721a9465183e5017f1be40c5407980760834000811901de01e405f800104120ed440d90b706de0b6479a4209847619a4a7d87e721ae0ad430d8d2510da082479842b588920ad205fc0010e860ed405f881b214d02fe84f861b040501e601d820d00f202fc1da82959036416a05fc2b920ae4f6c14c825d20b101e601d8743209900ee05f80790002083401d8f6d084e19a414a861b1ede3dcc0e1832d183d0a563348294884f186c2768f6f046a0a5613e8f72846b186c44d88cb046a227a105c219051e0a1c90240bf80763d8c000811901de00ec05f82c11ecd02fe03c8001041a00ec7b68f67076e1354782861b0432111ca52828323a1027630d889f0bd21e743f08ce910b20a5203ccf57007700ec03c8001023203bc10680bf0c3608ec1068001023203bc37b84d305120274104c2c1214502761068001023203bc16081470c36080c11d802b214e082410584730139082e42c87a327ee01dc29792a08413206c0a3861b0ff62cbc108821305fe380c5d186e1181d02fe847823b006e02fc2248e53215a393c1d5842709a502fe11d84490412082c3f587f90f4602fc239945b00ee0f6421f8eec841742c440d823b157e06bc0dd81c105623bb491091bf09fa4d3c05f420984760ae433494fb0e3e1f8c3f390fb21ae193410482830532082c26590ae84130664104850e889300ac051909e817f02748584079a08e000408c80ef007601e482a90570a06112203cc03b000204640778079089211ec05f829311b213345ab83ed09d502fe05f84eb89d63b4a05fc0bf28b513ae0a3802b01f2445c9e784cd09d62d5c22083e500c646fc11381f7106a145e5bc81650e311126160904c80f3000482a403b841a000408c807900760ad4224861b04763cc4269c1c31149112611d836f1a4a1fec3fa879b19d2216487d829521250ad6797836f215900ee03c820d0002046437b803b1e5e0ad4144c47b126e186c11d828d0512436215ac00100f200ec797823b1e5a0edc30d85491d0e038432f91a6807701e411d820d02321bdc10c803b0c362cbc3fb87fb0fea1e7c866879b19d2216487d94fb052a134c23d9257035e4fdc03b8449056a10d2269d09704ee422a01dc219047600042aa83cf0902069477680f909a6000c40d82df0076145a269c64d01f20694269800b24222804480803b2712145a2aac2190002427c1db85491dda47dc3ef839d0f3624522a4d363080e4954a3f91be80f33c7c000807920a90f7e05190a2816b0edc40d9359212d01e605a904700f2140c82b4079888e069482b904d08de0edc1ef807910360f9492884b4816b411c10680b508f6111c4688ed301f213ac26680d700b64d0c97881f723c514fe334905a89d70f0ca038b57107244441f2884317760eb205ad04d076e178482c82991036416c15c933b238e02d476944d384261dc4776936103761dca1d6d1bf270e488214ac219088e0eb40cc804707860efc2ae8299052a050428694a709a50e162368e0285bb1d4c46d8824841b3d7416e820d00020464077907d09d640ec11d861b17020eac10987eb0fce216486b821105fe20942978da326fe0e12275d03b0476186c5c0886d0756084c3f587e710b2435c10882ff29564e6c91b94fc85bb0834000811901de3d6c83c81c309d640e43f587e317020dbc67490fb04263c8c0cb82931c062364220846d099a0f0c831420d8a260b747ae903b03d711ec326823b0c364a043fb8855041a07ac60c42dd9eba144c83783b70242197c16e903a8a6f439460c430b8e760c2c9ec93d3170e1892299c05b0e7636b431242dd8c3619348dd8533042611cc31382dd2a6d14ce30d91bb03d64aba296c66f0e761d5228fc47b126d1476416813e8a33))) (q (ReplayFast.packedGroup 6 0x525c063906520fa40ec806861b031643bc992864b19d200ec70d85e9295208d22d4ce132105169e01485730aee510a2cdc3b72a4a3cca2ccd31b2a2a41622cbd515212916566b68e1b0469164e33290bd205600e47fa44f184763952043c0c7010e3d7494f900d076e4afc32f828ba5be40ea043c4f1018e192c1458fd9201a3d742c98109010d164e84186171ada43cc239936320fa21b481d428b89e2031c08480052106185c3258d6d1136237c44c90f321ae11cc145903a866f2f3419b862c8b07031c80644f18b0613561db84d4829b0534278840b23c5163607c93428b0749dc06385830c3640ea2c1cfd900724034a8a8405281e13ac79280f90b06161e929800d0649160e07c9343259e13942bc93688af7425c33490648adf00e47f2456b86261762210c4211a39159e30d861920f515568b292f30c4d15460638fac8a6f199419441b9927a06e20d4c6190351147e90d860e8a2311cc1f280508a1f485c5b681a28a070c94121872485170c4c14544f3a6ea068a275c4471b8d13461879300837306e40da82b103761cd2265c2990eed132630d8617208512d632692110c4a08ac3a3407d876e01f40054499a74e1ada23cc02b2a5111261cb851088170bdc6c641e783ce1bb219dc33b0add0ff6290849887bf18642ee412f825e54aa18ec4b90af50a761348732852f12f414e4039831e00e2145c6190e25099617c8e5c84af0e5c99e420b818e41aa0f3c6f1247a079c0db41f9861e086444841ef85ba435440041a99206227a0c9c1cb07e6398c1fe893480a3438c60c403b80723f3c01c81931e963f6401d86f7018e06a47fb82b900a224dc273923e83531bdc27f92b1184a11cc1588936832700e401d8d7709ce01440bad4a91fed014601c8fd90c3600ec15c848d0bc23fd2024c1750aa100ee01c8fcf00723f647f5803b1fca0fac30d80491e9611ec11d886b051a328a024c03b00723f6430d80511fca3fac00081931fee19a4063947701de095c0244193807600e47ec861b00a23fac7f283eb0be6009c0b18d631b4e0ac427384f726de04f2028c0391fd63f941f585f3034a07f475b841b0396279440d81f91fed012601c803b1fca3fac2f98f11088e51dc4598d4910721ab48668265035900ee01c8fd91fd600e47e783b50072000437b881b1fee0ae406380ef043a147c7a540398076064c01c90568077064c01c8001215a000402881a9018e03bc01d802f079e064c01c83152126082c798828b028e06ec264911700924d720d4c03b035200bc0c9803907bd06a6028800104b5064e00081ef0326427c0e18051007606a477680f9052e423c1f5831d02c636cc71f8d62863b009c0284297876a0b4c01341a9800207bc0c9909f0076070c01c81a5000e0fbc0fe84c701de00bc18a841b13ca0b4a0c9c03b000207bc02882e51e5e41540e194850fb24334463831d09360ae433481930351096e06380ee83df00ec0e18051007200041e5840b018e03bc0178315208e096c82d84b5057219a43f581ef193d096e1f581c3065a0a5c3ec8839088e065c1e0825b1e3d102e1e5904d08160ae49ed829909a1078606381e088174134a54905a8797070c195c61b01490c3610c830d224d0c76858832d2952427a14ac05b20b109960dd829480a30c7401c803b000241f483b81c320760f2c792828b007241f401d903b07963c9414f906507d600040e183cf034a0cac83b907d038640ec14f906507d600a430d83cf05b602ac2f5826520fe014469f82b121021d4c61284790d910f2e00090770c3600e483e81c30076521410c8d4d0fb254243ba91270cbe210c19682b104660bfca55932709e50cae0fe841b13ca0b6a18ec513007200ec83e906f038652a417a908107ca40ec30d8d3f0bc241fa14ac0f926ba46fc2e9851b0a4236cc9214265863a13cc1b5862084af110413e421d805e0c52082c1c31a9902d60fb810480f719a48534039807601ec0178315007102be0e080a5908e0f2a01cc03b00f6000401c84cb015e0704052908f208e186c05a908b05163ca410c8d4d051a4ab205ac2e51e52086405a40a5838201ec084803b00ce000410e82650c36102c14a83ed0416307c4218791219a516c8a78015002606b40d584750656095c69980a48817186c0e0803b05ca0b746a7927129523cd216ec61b0f7d0a5601d807b005e0a54796814702c61c6409982ff0a5e1c8c373864d25cd0a5630d81c1119238a42ec82330fbe0bfc141885926760b72132c1c1005e0a5482683ed08163c7c224844124060efc149883904ca4f3a205c3ed0382111c90183bf04fe4aaa14ac3b70bc2416414c933b052908760e0802f20aa028c84f821d08163cba057cee5005e04247768ed304163a1c0a3816b02c61c6409982ff0a5e151437380af076605f4269c0fd1b65132e26590648517186c0b1871905160bfc11990dd0355132e01c807b007600042658edd2076070410e840b1e49132e76e81c120ee40ec30d906f05ca1efc79242dd85ba429a224c1c1028e380c02f8213012e22f48fb440b881608cc145c14702d600bc0b18c49011a04cc23980af0a8a0a2c1d9443f888214da208c3b705a50f7627382b10e1100e601d807b07ba00e2105c20b01390f760a3929104fa05ac6074039805e028c01c427d805e051ca21403982c603e46d38d6327e2) (q (ReplayFast.packedGroup 6 0x2e5419b41278c9a15fc90840af8a9e15dc098401d8cd63bda00ac0151f9e0ca4788801d0e863f9422380af1fee120c9df40af802a05d400ec127002a108c00e8eb706523c447e7861b080e3fcc0c580af1ff217043f3830f1fca435c18a911f0d2d049e00a8fc9024e0b2c7fb81758cd20ca478887430b663f92093c0151f92108c00e812702ea3fdc167940b16c2071498941758846007400a8eb706523c442038315005e3d2c04c868107ca3fcc7e78de11bc60424334861b0bd2227c3c987a30f02004400982e3037607440da82330a1601d4038830106064faa093c0151f920ca47888fcf0c363f9417a84eb09fe0b3c32f8698815f24145b181751e9500562038423003a0054093861b040a0b6419583cb015e1d0c778432b9d8a3c5c10c87432052073c893828f1a9908160938015080e0814194835f03820caa1f8c213120248421afc61b202e3c5c22382190dd6083c14194a486530b0420342058212108c00e83b708de3b94335809d06bd049e00a9003084600e4a65801d015e3b4a00ac407024e005432f82590cca1014160859b03de165c2dd401587e2049c203820505b21d0c30d84c71e62073c340889506520f943c790fb1e6600542b484e32a0908c616c821d1e0908160938471080e08c4160861b0bd235fc220889521f6226442b81ef09323cdc1878461040a474224cd5151e660a640a1819888e3101c09382c10c36131c794423187e2049c20383b70462424c0f782b31e6108c630d83b7039e0acc44a8d4d06521e3c87d90e11e5215a4603931f07e61594118446b802a11ac2b443f1824e101c211801d08e219ac33283f088e3108c00e861b0582131c743435f85663a1a093c1270cca1662093c423003a3b4c0d2812708e2532ca8a831720b2416c3a1868120ae0f941af4471834a049c3a181a5024e108c00e8ed3080e0edc82b81cf05b2225478f86810f1e0b4c1f2931d1ead049e211812688df3b1401c8ef6880f108c12d4405876e2d440ad8d6c87e30edc779815b1ded049e043825b208e400c09392a71ead049e7e78ed3076e0acc78f844708de415c90e82cb27fa049c82c86f1053253e45f583e5037647f49924127a43a0edc159921507fe1934ac08325055605243a2862508e2138406c408787e241dc040c087024e02020b9c2191ec22e04843408182e60204043c40502e60fc40438406890714449584407876e002c7cd802f20763d7426a92de880b0fc40b9808701de0edc15990651fb23c9401c84472106185c81d82190b7a41f46bf87fb234652e47ae417382e60fc48069065253e0fc40438f9b076e10141598f24880b0fc47ec903b03df186c26a81ee87e30494093801d07e2021c7d6812520aa0edc005802f1eda08ec03e90ad08c242cc0d2803b02b602a485890af084e139c24c954324410fc600e8125253e4092092c173003a021c7d6812507e20edc7f78039056642cca648f2f061e17640e190ad29724f047b684ff040642c21f8c01d20a9049600e908f204a00747f783b7010e3eb41599497281e560407c8503074205248f1911701a206ec2668293284e4da2040d1a1034a049200ec173003900ee1db8b4e803b00ec2b7801d010e0edc040800b080a0fc420383b70016186c2df866b01e606140178f74880f3c3479b802f01be3c121f8c3b7001601f420383f11f6600bc7b7861b076e080c5a790b687e31bdc1db800b0c360fc43328483005e061470d8f70830b0a3c14681848907386c7da43f1888e186c1e7889521d64abc870858b077e0f0c96f83f10aba14f444088690905101e1db800b0c363c340178f050406206c79a440580fa0edc16ec2b303c1020601d861b0ade00740438081080a16dc22385c105ba3fe47f9830f26c611cc2eb823b09f50b7604e8d6d28e242f4203937103760b722e0c5bd1ff219ac2df45bd83860b722dbcf111e6e16c479893c1297213fc78288371e6916c633584ec880b00e40c58f1127824d8c223847318322154866840509f752e47a54405a9f64b4a040c087076e0acc077403b876e15bc04082b300763c7ca65931b09d5020604380808077007401d840500fa415a202c0391f9d02062db81e0807715bc01d8027076e002c15985f31e3e111c2d88e1b169e416482d86d301f2101425882930d0a133488b811f0296126427d80808b63199470d9058807700ec00e456f803a16c42b79047213206941db82d3244a11822ddc66b213115be82385b1003a0edc2b785bb103615ea2ddc3b725be0b4c7b145b1810e3e8a00ec01d0b6216f42dd85c104ee40bc33583b705663c5c2dfc4470b7d17061db82b31e2e111c81685bf8c3617a49578ce908e6488c99245bd803a400a2ddc01d010e3e122dbc07d01dd16c600e901683cf086410741538556034200ec01d0b624a7c1db808701de0acc0f381531e2216ce275861b1f9d079e32f8c0082a716c494f808701de16cc04380ef076e0acc30d8f1f088e054ca6590572a2a416c82c86d30532028c202940f2b024bb40f3850309ca15e49b48ccc8b67371c220940f2b0203e4281814926d203422d8c087253e03bc7f2801d0b6615ec2d845b38c36411a2d8c3b705663ca482384c7913e35343c08800803b4efca0582cf003a4c4a17acfe51fee3c4433484ea810f131c0b98086831700ec01c8ff2810f021c17a83e52972) (ReplayFast.packedGroup 6 0x4412006c12b024a003406380ef213e42a430b813f209a0b2c07c82b30056051c9e78587067a0d144798ba32846153a165c66b068104fe092800d215204ac84f80c701de413409f8f2d04830acc0fcc02b028e07e44798ba30a9e17542b992c283f3158418f833f074211e209fc617027d04ae03f812a83a318640fc412b824a003409581b9a1523cb40bac619027f19ac268412ba09a04961db800d027e049416593fd243a4854070958102ea19ca092c15505ba0494095859920ed04ae092815505ba00342b3813f20ee3c94120812b1ada131a09fc2dd024a003409f8619066e01fc043907d20ee3b740e781b920ca0fcc0e890811ada34fc6e385e9113e50dc22287930fc211aa0dcc61905b203bc0028313210235b40dc854120fd0cde16e813f024a18640aa808720fa3c9476e84d50b2d0b76092903a827f003484181258bae0edc0068155024a0c3430c830f027e005477680c701de1d0c15982411e5e086498b86eb0bb211040dd81b504a319348b2413f8bae00340aa830d061e186409283b7002a3bb485681cf224e086416e8f2e801b00347ec800d027e41ba0f7c64d1bde487490a8325179a19fa09fd515027e108c2ee800d20fe14dc12081ef1e4a17bc83e93fd243a4854ac08251066d17be2118241010e3b7430d81cf07e634fc0e890808a6f14dc3a1907c8a6f108c0438edd039e0c5c83f861b210208d469f8d4d07ca4b2c7924469979a48421ffc46909be48ca162c99d118504fe00680bd82aa41da006c0bd001a3faa07ac1e9027e5402006c0bd1ece17bc07a84cb01ea17bc1ff80c701de00ac29b81e92a0254b42f5800d058914de2f783ff01ea031c077802b243a051cac092152311132e3268def021a2f3439c42c5827e1d4c15e82c4801b4c249ad800d013e3b8207ac5ef07fe02f42ee85f7099603d42c380f90bc503d6851825d1dd203d484544cb84b6186c29b82b3214642942f58257214e132c2668147222d14de30d90a31dd214dc85240f58c36073c1f9805b099a301c8d580f5107220ec14182130f22435c10891eb09f117de1ff80bd213d17d615e850284af1d4c12b82bd1b4a373428145f18632140a2f7c0bd1e5a02f42f785dd07fe031c84f908b0be2199404e45f18c36422c852805b099a12ca2f7c0bd1e5a09742ee821907fe02f4292856b24fe33622b5c6652149149630d909e87ff02f41dc80c708e23e9a1a6c8d90a4a4f3a05ec0bd02aa00547b640bd8bba15ac0aa9515002a0494776858b04820edc37b90af0532031c07782b31e5e086404c81990fb21f7c3c8879b2a160104856833b242a0ffcac0921d017a049c1929147069a2d522b5c5dd076e17b400a81550b163bb412e90af0532031c077874310361a0416c90ad21620f942b581cf128d0e4e0dd83928bdb055404345e5818e3e9a2f1c2ab259d161e07c940f0b0d177682685d782aa0c42051c0a30b8b00cc0f045bd874255ea0e8c2cb03a10db607c940f186e0342125d1c1263d0906847801520c9045695394ff0b7a41bc9d4903b20ee186c7ec913703760904125908106da419408a907f046a068444f889710b21f8444e8195042619e49e4907c86db44dc0dd92a304ba0db22ded3a929fe44dc1258241022a031c077802f02c616f486d93811b4e12740f4838d267d13e602d94fd099a10fa1d4c903088e0ea2113c213044e08bc16291308967240c27c43059ace35ac4184115849651b489b9319048219bc070805b0e7604540018163011a025413a84bd16f22dec39384db1aa9045633784b30e760c1447691c50d3a193c08a45b7864a2de42db45c1899a1632182c66f09661cec18288ed0c4e19342e742bd8e820af22dec24b28da560490c45b7829204da2b5c19904323cc42b48e8687f70fec8a4454188da481a188d03b002a4152186d0b3002a420a120c5c1048253fc07785b70aae0c8c18682db0b7a1714188430da26e06ec18685410ad6496a186d05d1e6e0c348414311a0764154188853b154517161898aa30b87031c32545c1848253fc91d80ee8b7b031c84145b7a9fe532a2cdd0a921663bdc1f680848b3307bc792458b8aba3f62241d03b1e4a08642c59131121a227a1a0c4d11e59090695383410481091e2648246868316dc24142478ace40e2120c59b04961664a36824102c60d0412390db0e320c9419c833f1c0516de0b182cf1ac5120e017800b0772058c241459b8496058c2cd45b381b215c48a241e58ca64dac0f28025102e14849a244258b3e109206ac14901a9166e017872f011a23bc0da44838682120c6d3434182c600bc69e81330682158418f4599a26e092c017945f04ea463a2cbc1cf1a99147e28f86108b173c94481903a8aff42f4841866320fd15de83e947720c90d66435889706b23bc22b7cb8b0c51159609c85e50265157600a8fee85eb0bd46244511888e43a2180c3ed060113ee0c58fee838b0b3c5f3940b16c207140b04499820213dc6d944838b3a153c2e9850088e300cca96415d859e0574a05446fa8e65264239844111a1101e8fc945a880b130c15f8d7c879708cc1ef435fa26601d21a7c2d3069d0cae06382e31ef90ca63358ff8864308cc190406f87de01ba181c031001501be03783d486034a242f442f5a4f235f2171c0330629081649c843a83a34efc27f82cf1bf901c60ac807082eb))))) (q (q (q (ReplayFast.packedGroup 6 0x3400c8035013a057476e857f2106185c12c867320760d9c83e82df03023c920bfc24302fe06ca0c0c21929010576006809d076a0064a938235078a40ea04ec019006a02740789039048e0964339948105b204ee10c8f2281e300cc5ba409d891241da029c40d09d1006602980f1003200d4006813b02ba3d5ca2a842302123d8c04e82411e0905763378f570c363a6c0ae82cb1ec61d4c39d80e100b64f6400184cd0a5e12cc8738f050882089ca1c415d8c3605720bdc64d061505762f48ce91ec605ec9ff413b80a603c400c803504ba04ec30d94551132435c7ba84c70461014e029813b9eae03c6006803501e204ec30d847b08460f3c0c0815d03620c3c335861b21a2134423091d1088208cc109861b0bd2216433c862906b206820d8d0990b36090479b415d801a0064078815d0275061e09490be8303003401a801901e204ec23d81090dee05740c08287051e061c90282130e7213e40d0c41d0f0a3ca20c0c61b08f6434444f85e90ffa43cc3d287f90b12157c88d853d0342141c255887b03020c14418945b1c69057630d81fe827703c4029c019006a0034029813b02ba42cc335824103523cba0aec3b9006654946b6815d0362186418084d1038906c615981a91d0d057601983b921323bdc15983ed1e6e4a2410c87df0ff606540cc81bb05060a140da413b85c642cca65866b0a8213447974053801a006401a825d02b6540cac0813b107e1f8441c87911086423c77683ed00b6133439d866f079e0f5c5ab84e708e605740fc90ad0c9a132c90e9215258e54dc39c853316f6014c0d894e083f317cc2b4841b052609fc2e78a768277016c2669503211e4ffc77640f1801a006401a8ed301e2415423d813b29964c6cac0819d208e0fb44358f1b010a415c2208f1f243a11a209dc47b0cea097482383ed02570a545ab40f1806601fc18a8f1f208e02641f695810a6e159c3ca80132a1600440dd905701da2fac90e921501ab1a3434580d5064901461eb84e702b90066006803501e200647b6840f1d363dc414c8f570c360d9c7b7921500a2084c23c856c80a3066489890fb059e20847b9404188e654da00cc0f1006a0034095804108f604ec14c8665047a186c19a886b04a207e41f6838500a21104222844300321f7c9cf819880330fb43fc879319d221641e984cf27fe4fdc2738589003205744388e691cda20c20fcc2b31de207bc0fc42518c3611ec19b83ed070a01440428f3508823cc41288be6866f186c1d48e86866b186c77283672126485419a8213043211e47944335a262066416790fb1042425a11ec29908f6411c11e8ed307061f7c0cc8197042606ec701878512ca06d211ec29908f608f43ef819904263b4c1f685fb223621048709325077e0cd4798423d8ff2516c769413b801a010423d812b006a0cdc84a90590c36014404284411e6600ac7018147045e4b0c09285d50bb61392020c12b01e200d4006908f215e3bb414c866520aa01043ef83570bf6066418790ad043242cc0f78f2e80833bb467493ff099a08f41f68ce927fe13343cd879320aa3cbc10c80990082004409d80ed01a508f6015885e825700340788035073a10dc09586650789068603a8073047a10d2095c66505320ed40848eed05663cbc10c8099025606840cc84410fbe1f74919879b11421334020833b0d0d10de857846b078b186c930439d876a00d415990590cca0034078839d20aa532c930439d85320ed4a9390551e3e3b4c04c924d20ae0e7405f921d07ca0f149a1911b01da4a92095c6190255071603f8f288343086436140f185ce00d60788f9b01e23d7400680350ac203c40d08edd20ee186c23d819d20ca0fb478d808508823c941f19081038a089c90843e387aa2d5c42184cd112e016c6ad41a1806a1584078807f2a06420c30c8482806b03c47ae80f1006a0f8c2b0800d1dba41fc83b90650c3611ec1f68051088e1104792838521022f9ca058227046609a42d4867101c24d2c0018060806b0f8c2b080f1001a41dc30d847b062a00d40d0864b0afe43ca0d0d0770c3641fc1da800d2a4e4b2c84083e50ba206821f1c0f11eba03c41f183b90ac2003476e907f20ca0fb403f8f250432560421b864d01c2487490a83250b0e502c5f381bb22ca11048f745878c9a3c9433987410b2e18943ce8914886f00340788edd07da41f40e2858721010f8e00683cf062a01fc22d8259030648cc45d84df12d610dc1f186732ac607121f1c25907c61c8420f89670c6d165e32683ed109620fca2d83bf08e611048b292c68b0f073ca8588a924d1159e1f6884b107e483ca2d4561a07603c69a480f104b50a5626682948a6f0ee45fc40f1801a03c40638fa306823e44753853700fe540c78680f303523ee229bcf911f6a0a640f0921d00fe3c3404c82190332336c46787d9088213343c89211242a004459d914728d5131e30c931681e3131c06380f109b3138c45140f19f6a3e4414c81e100fe3c3404c821903321f643ef87910f36455422092330792137c26c83e5081225ac0088b710b4603c43de44d58cca3bca263c0c71d4d11ae85e831716a10d0675383ed1f450cde77983ed21290b2e3348f72801b00341658fea85bb01fc04342cb801a05542c54161827604d2092d4492a3a2362006c125001a41ba09fcbe7059e0582095d3170432) (q (ReplayFast.packedGroup 6 0xe5496487610e8e11cc9f386270466084c1d7909e81db03b41e4923308122dc2142c24d0ec618e2132c3ff23f60b1412cd347271d014e1ff92c727ce12746cf8053169505c60b8864d0762127407592c905a1095e0958fd904ab0ed41698251818e3df2121d2170816143a120c3b5069d08f603f936080af08f41e4923309be015a11ec45908a6015c56a4239847647b42bf92de8463068c90b821303761dea113c6190b6107fe2ed840483f300346e541f183d22d9a00ac18f002907be0f28fc88103108c04041e983e2491a0f2c115001907362b9855305ce153a0e2c52704c904ae0958f4a836716746d341a988e621aa095c1a91fde04ac25641a982563fac211858a833b193412a417f84760f7a0a9d4f317d504fea119425053504ae006812b1f9200047f7818b03d63f3a095cfd9001a3f247fc80df1f9d044e23d90f2821b124c3268beb29c2149c0e68939298e19ea083d45b01320d7a076c45308b203565b890cf0765013622d832680230fbc591400d801a00447ec400d801a00447a5400d802203b402694cd01aa0ca400680c701de3fbcac0847b10d63fcc90a921d064a0524083819d01f2054a083c0111fde53340068eb704820fb42888f10809b0044063804d1ef903d630c830081ab004406a8fe481db003400880d501da03d47f7847b1fca3f3c30d864d2b0248740f79215064a3c443a084470c4e43a41a283ed06da3ada07ac0c71efa560490e80330a9a48542db40ed81aa003400880ed0cbe19947f28ff31fea14dc7f7847b06c903b60088ff3001a004406a80ed1fca3fbc7e7847b0c3621aa076c00d002203540f09473293211cc2208fe51a863fca06ac0ed001a035400883c51f9d03560088fef00220caa04fc66b1e6d00d63328f32802303547ae810701ea0354008800d006a51547ba8f57061e186404f8f6f127a4c2204fc619061e51dc0d4844123a24e7c7824035820e004407a80d5009a3db401a809f1eae186c1658f731042227c8708781036500d608380d5006a004400683cf0226197c165840f0ea6079439d810d0e4d044e0068011006a035407a8107009a3dbc7b68f570c360f3c9b984cd00b607942c6410d863617c2083c0d51eba044c12d40f581aa00d47b140d581aa003401a801101ea419481d804d20ee021423d83a91e4a0acc08381e90c9a0674a7093d107ca0f8c84041078bd640ec83e83eb10d60f545ab88450ff2133486b8857085e0434841857f020e1c3411394210a1608cc392410d80b6095c11a41079ada17a207ac0d5001a00d4008810720ca41dc23d80f92b02503c09f8503010a40ec1d48f250bc608d407a886b20f9041e06a803500220034832807f20763c9407c9581281e04fc28190810742478c0dd81e91c5241f43ec87e107d622749348107055641fa06ac00d021a031c077803500220f3c0e2847b025619a4143828f03f207fc2f981e90c9a06740bf93d1240a03546b641ff8cd2197cac0940f0a0607fc1139471216e1d4c15e42278e8a0fac6a18b570882133431683450d4107fe32f823504ae42f20fcc65f0b7615ec3a99421281e17d2095c00d079e004401a810d018e03bc0e2847b03f204ac0f4950126121934a708beb06e20f941778503033a1d14312862708822f3478d8533299504ae1e781c503f25604a07850303fe19d409590570c360ea407c85e31e6104ae1f5886b2996186c09541ffa81e07fc82b861b075203e47989343179a133421f8e0283ff0fac2e08b5683f3411cac0940f01f2140c0a480d1068a0d241b0862c838b423cac0940f01f2140c0a4911701a213341498345069218b431384410c9a48ac6c491fe836b1cec5bb41b383d2540498494e117d608e4177823306e20f941098bcd264a2cbc78f41b18cca4252083c83f10960f3c2f983eb28de22cc1ea83c1005a110423984cd0872035c06c81071b6225cc1a5862b0c82193cab48601082e399a0cec09f01e904360868010830311ec702410d877211c4086417fa0ae027c82d4113802204361dc81e12a5a01fc0f4930901f22172026c3b908e100d602680351eb9013602680ed8cbe0962042d03b0c3641da026c035001a013483b903b0c360212026c011009a00341e788bb128a116c0c18b4516e2560407c8493129a3f0c0724085a4c241da01ac3b5010a0acc01a409d8cd642ca042c011006a251407880f92b02503c28183a10292030488b80d124aa36b49b44035802201340f0401988da0c9a008c0191eba0034008847b013a00d400c80ed1dba0fb426480850846090479240ed813a0034008847b003200d476e83ed28b62d5c4208845099a438442b805b264a40ec30d93f7080e14bc11a8f2516ee1d0409240d5842613e204ec09d00324192008c09d00323b74089906520ee00d4006846f060e35b40068035003211bc29b80330ace0c042338795114e06740c0864d02fe04340088463242256045e64011821a14dc1f681a10132004c00881bb01da560406a860e833b159c3ca83ed039e0feca8586010426068432094b48227006404e8edd20ca41dc006803500320674237857f0066159c18087950362044c0d041b187720aca089c3ed0132044c00941a19e4e186478c419d88de19cc29b4181a10e186481e409d801a006404e818104ba11ec264819c830300d400c80f120ed057632783b2813b) (ReplayFast.packedGroup 6 0x6e823800f801e00e400d804f00023fac3a184fa809f013c02b40cd8ad641ba02bc0d5019a015c007818b0a26003a06ac057001e00e412a812a819b003c01c805700361d0c7f5405780ae006c132906e80af099402b40c1a0b60ae4769826120ad015e00d805717ea03c42f2405780360ed402b80c705a63e9a02bc01b209a14940e2401b801e00e40d2801b00ae3f642c981292975015e00d804f801e0ed40d280570239006e00d80c1001e00e47ec401b80360ed416d801b17ea0ffc07681a5001e015c060907f2102021406a907d112e22542da88931dba0ed4169804f01f2033492140c1876a006c169800f0072030412840d587fe0a6c06a8759093a54da060c3ff01da006c0d281e103d20a6c0b880d48037003c01c83b5034a04ac02b811d003501962078f5c8037006c16c8064817f088c28b8bbe80cb069400780390256015c0328f5d00360b8c0d2800f007204ac02b80650516069400780390256015c032907680af19bc0c1805680cb01940078039025603b405f8f571ede03047b6861b02ae3dcc15c8c9f037603969b0819e81830b8c00d40bf81da019400d800f007204ac0d280f1017e4b7c85680e5015242c485780c1084d039685690b1215e004477640bf803603c40768065001e00e409581a520ae415423d80bf0152416c82c82b90da6346c060c4e701f20394910816505a102fe82d905900223b4a032c00f003603b4244806507fe0a6c06a8f73057202fc01f875907ca08cca9b847319450196076800f007204ac0f4806507fe0a6c05f864d01aa0f9490d87590c1e54dc0dd847310922afa032c0ed001e00e409581e920aa0ffc14d80bf0c9a03541f2921b007e446c3078233109606ec402401b801e00e409583b5034a006c32f80c1023a015e271812f16dd006e0968f5d025a015c81d845d010a003c01c812b08ba090c118929b08da08b49658883019e006c032418389c61be4a9582ad24e5047640d823480af003c08e8057025a030481d8f5d20fa08ec76e8f2503960fbc2ef405780ae151c2e585c908bd055e74d81571ee504761da811c82af00447b8412d83c203060078039025603b4060865f046a138c8fa952b0e762cca060c0c1025a060c30d8156830704b400780390256060c0c3cd051eb9060e096800f007204ac6829348825b03b4096840907ca03040078039025607a41da815b24363d5c82a911b109644441ff8beb01aa06ec9e3803e82a7082481d412d801e0ed440d80be81db0ed440d800e8183003c01c812b03d203b42a3818307ca116c21c9233129a11cc2d585ad07aa212c888812d1a4603020a6cb8b123903060d19217171606ec060412d820a44ec0754105872a0a9c0f840c1835a06ac158823306f902763ad87288113139c190803c80a7027483b403fa58e16ac9f3401985360352007c00f04ca00fa007c1a50032014c22d88bb08ba060c91992072ac205544b3800e80a7022400c931b04ae532c82b84ed207500660d280c109c649042a0812905360ffc06a864d0032014c142849d048a54dc2d785a102a6490c8c68beb0dd205c2060c1a505360ffc06a83b501c20064339849d0ebe54da044c1a50112116c45d845d030648cc903956102aa259c060800f801e107a060c08908b6481c026408984ae532c06083b501120a7c09680551ada05340c390ad020a3cba0c3c015048104b62bf812d029a089c85a81d11e610536792810520f904b685c81051e6d02261da812d01121be4903805507ca11046b68187029a089c7b78837216d053618690b3215234847ba40898afe0222096c5410afe04b40c38227215a3dbc00a814d2145061e7ae886d20f904b62bf830d215205347ba40c181820a6c1ff80d504ae0ed40d280e10c9a0064029849d050a18dc11987490ebe16bc2d086730a8204b40a980ef0b8610c20a9c02f047d04b68599083030e3cdc15c82191815006614d83ff01aa0ed4070864d0032138c2a09241025a16ac9f3913503f22fac34493a10c4d04b632692c9258e2f040fc8152803319341da80e1003219cc096913527421552044c089043215b44368f30829b21b493090ac801f0534171800e829b0bf417180f9029903062bf81291ad90226060828703861dec0444287a16a198c85c40c1912a46ec87d83bc81133dc43318f74807f022406094cb0112030401f815f20aa41342bf83b5207649847ab81b385a62462060c15f07fe116c45d8183246655844b3896b083e0ecc2d181b2807f532404483b501820b4c191803f02af154483b403fa72e0ed416983ff034a013c153815702be078401f423982de358a01fc5570afe420c7928f9b0c96226418990eb17ae435c01f80a08183057c2bf82391a0a057c2bf9397034a3d747b7830f1132435c44b820f113a084c0cf83c70346561497a81bb249611940608641233a4952121cd051eb507166828f66809f068c1da800b05a6013c1214089838a532c14a8287038a07a40af83ff076a038432684b50ce6022422092c90ec211cc9f38233250221542159054853711946ce4295a09a0a1e0e294cb02be071414381e907fe0a5211cd0b304723dd214ac3b501c219343398089072a4b243b0874708e64f9c313823304264a045ae41c5809a057e27191f50df254ac90382ad02be188c0e2428783d20ffc1da80e10c9a12d404486730882))) (q (ReplayFast.packedGroup 6 0x16fc7924049801e0044832812120fa0fac43592df112e17a42398f5d0f22433444e8ce9264a3c9402481931db90486008812925be3d72060c6951129028e254808680fb0c945bc81690e3101d60558784809302a40b890f680831d4c40d867123ea54ac156873b00b64f6411582250d3a1c9c27086df11622de402440118022010403a82e500fa382448c407da5be031c7048f3e80eb01d40088041076e01f416980a3018e16fc78640a3802201f41db81b280fb00440208075027a02041db81a50bc201f430d8ed320b6416495f932b20ae07a432681270c724ff4a9b812f0a3a0ddc37880eb07b653e203ec011008201d403e92df0b7e3c1203ec011027a010403a80811e3e030422381e90242434423995370c9a049a03ac13d0082003c8239097001e004430d83b7018e3e8c16982031ec50106008804105ca0b74116807508c64ce468b4075818e38247d6404180220edc051801103e201f4008813d02aa17840e883b720aa3cbc8588eed215e08eca7d809926564afc3f590ad0f4607a43268075024e0102051c49105a6154203ec07d0146021a0f8c1551ed907460078155211d04f613b8010812341546828f6c81132efc0cf405785ee0b1c02b4079912e43342f487f90ffa01e488d40578b72102a008c057001e069400880890392422c82690a72146429415c932b1dd203e40e8909f0c360714063848d092e3e9a044c057034a19c404491f52a560ab439d805b045612bc34e88b1089e14b41668b7708a234649104089801e0044845805721460224338813d213e186c2f488970f2633a4866889d01223ba49339325032504f61dc80e0812302a40f88223054e0b345c5958f06490226826801180ae0694048813d0392082430d8241048607441f5861b216242bc0088eed01521bbc11e90b100223bb407c86d305720fac0638fad04a236cc169808926aa2b0a128cf6d01ca53ec0dd8226848742b406382e71f650906007908f001e0b9c9274209834a0724007905b208e415c82c83eb00223b4c07c8209047b220c0dd9271044f1c049344209a08e3c7c10481d120a9082682b844703c2350c6a4847b09ce36cc7ab413d80ae19c411382090122015c11e82410542186c09e82e1215904f6338813d044606ec1668b8b033d090690b8057001e06940f8850f05f20bdc98684b0847b082402b823d0542415c007823f0376072c0cf8ed3171646fc9ae82cd25a108fe338813c847b08243388057242e06ec09e9056844f47d4a9582ad0e7608ac34e88b10eae1c9c18d81e084130244007801b0c360822111c67107210826170908e83e3068c1159367015203e45c580d101ae55ec0b282cd0afa071e45f84e48123015c0d280910392071c0f882090542225c68280c7219a088c4358d6f08e6139c11382b90b6a49c40d781bb03c208cc441819f18924d8474d42279ee63edc38495911891088e44b90cd1086031c68281a5216e3ecc7b7817124e200bc1698163264e06ec04685eb05a20dd41b4819f2a224b9a104d217034606ec109877b112e031c64f87e51086227415882b90466082443583eb1ade164430186010a12129c3e188ad10e213ba0f8c00f112e341406390cd2126425484b8f631f462d8c36982b902c63b9496b8e24838f069402b80910392003c70681c7208d0726337952b055a1cec02d869d09b6534c22741c7912e227c44a90cd113a204482b889310d60fac111829303e207240e3905b20b20ae436986ab23be0a4419785fc8447485c0dd81f1a4e2416a048c0570ce207c415682a1012206ec0cf8b8b0eae0b3498841f183e2485a09ec3eb0ea604f41588c250d92139c36892ef234904f60d6813d0fc6139c446840284133ddc9938fba83e306ec04841d185ce0782048c32d112d015e0f480570cde47d4a9582ad03e6074439d805b17161a7426d84e10eaa181c0ad94e900061fb429c809083db09340b7808c83a3015c8fa866f03d21cec5c5875502b60ee401f4143aa5607b4156866f03d21b6c39f87532a620c9202bc12900ae07a40d2814307720384326812727ce03540978377101617920a1c0571ece413484f823b0c36080c85387532a6e4f9c23980d5104a14bc3f98143056d015e094805703d2003c0d281d107720b84070864d0702049ca9b93e708e608cc06a812f0a3a0ddc0f882b9018e328c1f2880b03f353840f9834083e33dcc79a81071ac63bd20e8c1e9001e06940c1803f025e4b248b086f117d653e40f984b90831060e0f481a50ce2206c3a9953727ce11cc11980d5025e1cb41b8859f184a4d3c273851882e308cc12682450fca0c940dd931482af4f5c0f9823c825f2e2c96a824e80af015c0078129034a48947b192df211e0b8484b94fb018e1fac7d187a3006651cca4c8473021a118c03a81f31e520264772412983d203b43ad8b8b033e068c0f69374824f1d6c38a8b8b0c4d015e09482fd03d2003c0638f910c9a015c076863b0eb6122c5c59219024d04a609483b9018e3e44096c033001504a600d812920b60ae47ab81e920aa11ec01f82330a3a2fbc65184e707da0ad201fc64d27ce00fc963875b093e12dc2b741299eae1d4c170905508f619349f3953704660354940882510aa14bc3f984292422111c1168f1e81db015c9f340d583d20dac0f8829d08ee067a02bc1e9049a0914027cb8b09e5) (q (ReplayFast.packedGroup 6 0x442bf82ad0bce08c46b69457034a0ab49b3952b23ea015c287811b26f24ba4a6082cd02de187c15d93c527a6000c9e540098012003c00d904707720c0c00790650022426406f8f62803700240aa800905fa006c81d8011210618640c3401b80120bf400d80090772055c2e2800a80370024008801b2076420c8378edd00823d7401880f48083004484186191a09006e00483b906060104008801b2152037c7b3401b80820024008801b23ea54ac156821303760e040248f750c320c3c10783070fee06fc7b94049847608c430c8f371dee02648d8401b80820024008801b1d363dd430c85e9018e119c0198f3e8037002400880b10092031c037861921723ee4019801b08ce1faa058c0df1ded01be11d820c808300241dc8ed300820c0c7ab4041a09a00241c083ed00123c7c04c80412a5606ec1cd82b9060e416a020c009018e3e440198f1f08ce1fac453801b20ae072c37f878f108201ba00dc3b9002207a4070801b0ce6485c0d181bb171606ac3b094ec8037193497a819b00362e2a01fd0891ebe13c47ce401b821a4b22004c01b23ea08b400894cb0162006ca9581bb23ea084c156800f018200fc3bd80091e4a41947ae844700823e6c208906f0aee47b460b82331dba0fb49f790e88013006c00894cb23ea084c01f8009018100fe00894cb0162006c8fa8213055a003c78f803f208d030600894cb0162006c8fa8213055a003c84c803f1e6d02c600d91f50426004482a94cb20ee0024859409185fe00d200dc0d5018202440588619003601ec00892df1eba00a411694230e8e03b40628f9a81db539c5bf40d581820244058801b061e186403d8011113e2264230878110ae08cc1078213018a19e40f040c5810a380c2978b5e812303040588619003641dc03d80110122031c2f480291f5a1fe40a384111bea031484f40cd8e8e189a058c0c100360044a6590b30022420c03d80c725be17a47dc8f750ff2051c01580b11bea031618f836906d64c9a060c01b00f60044a659055207608b4990888303764d9c11688990bd2227c42b87f92222031c7c881470056380c3c28e09088209d48268325035a495c22482b1264e3d5a042c147005654f4479407b854e08a40d14041862614ec876403f888e030200dc041002200fc00d903b20ee420c792906f088e01ec2088b7f1f3501ee0088247030d010601f801b0022091c007903b1a0a41dc7928f5d088e15dc95781e908e605c4963403f803600fc0208011299601ec7968f37018e3c342088f0521aa05fa03dc01b007e0104042807b0022031c22380c50822078424d94a90339031600880b11f4e118425192ae816342a42088fb8810b0044a6581a5010a0c3c0e2808721aa083c10981a3033e561497a864d249502166828f7480f70044a6590b3213e3cbc18780871dda031c7d684111eda08ec41b911f013242c43fb92b10f3e11f2020c01129963c7c82a84eb209900fe01f801b0022532c68280c71132435c03d80851e1a3cdc782803507be01041198f3103523122042c5e919d2031c682800f088e4c9410692af28ee0fb41198473010a0f9462481f91f6502167b780851d3501ee00894cb0bd21fe444c90d7018e42cc0488fad061e00d4108820f0466084c99381a32b0a329a01fc01b002200fc82e94cb1e3e415422390eb28ee2dfc29790571f22010469e403f8022532c78f8f570302415200dc065007e006c007908b0822493a00dc03f001e006c7948011001e069484c92251ec6422c1ef8837010e1fdc84b8ee50f3e242c958403f807e01960079064807f0044007801b0c9200fc7b19099061e031c7d1802f006a058c0209093112e11848e88843219a22741198213264e01bc04681a31dca02c4653404182c600bc08280d5063e0254046839906d212f46b180c4806b00d469e403f801e00443248d04806b00bc0b18df50296153c2ce8da70849004601a83b90022179c01f811d055a40ec11883031eb900fe01a83b90022179c08e82ad007e14fc1188303059500fe1708035808200fc01a8e1b20dd010601a80110082165403d4041802200fc15680350bce00ec826823100823d9a01fc035002208d413b80cc806b00d401f822d23e900fe01a8011001e08d407280ed00ca00fc83e406581da003c00880e5006a08d433290b5007f531411f4035807e069401a952b0376041c03281c9047e41f2083c0352a5606ec8fa8213007e00440d28065020e07242f3832d0fee0a3c1074107a0ae08fc29f4065806a0ab400885e7001e15ec823823100823d8a01ac03f0022197c007823502a6039401a907720fa1d4c11f81bb242e067c150821304460ac46058233238a187c1398ca70e4d00d600780e50bce199401a90af216a111c0c2828d03c23524032842102c6139c6d384d4807f00441e781e90bce03b4083903b23da08cc094803e820f03b40a182ad0022179c29f823102520b2a076c011046a1d4c076818281cb06c4832408583e60392024c1cb0f422412008c0490022128402483b906060044024903b07023d7411d83b9103642040079065034a3c940428edd0152041c83e81c907d641fc07281bb044e2afa083c3b91036056c32681f30a3d0216007906507da041c04c8473235e06ec0e59217033e41f415092c9171501260089077001e419481d8085009241bc96f8f5d05ca) (ReplayFast.packedGroup 6 0x5c407e80d31676048c1cc827301ce18e427b876482e30554455804b219a06ac3c88843099a148ca7c817107a2413a0b8c04b2092498c822404180820112098c48f009504560228127008204aa022c127008a045430d8fee808b0114098411b84e2463a037c12700de079408d81710c3601bc093817302f700e47f7417380de532a0b8c06f02e2532a08ac12b299a01d408a8fc082e301d40378131824e079408d406f82620104093812b03ca400c17181551c1a00cc0b88441209a05cc037904682e7055482690470096070423383ed11a21fac1df8473035620e411988430f224b1c1e88f5882e304c40aa904d02620104093812b03ca400c171921100663834823806f20ad055e4428ffe8263049c0aa81e50262048604b81208263049c020812b03ca05540198619205e186402581c11eea04c41c440418096001c40980408277091c0ab81710072045409d41719f96186c7eb4157848e00340958039027504c6025807108ce42a2097cb79064a0b240b280e3026203240d14127824e04bc0a4d581009f457c0274121817a048402541438e8208ac153814906a104f617982f7242d047e89682a101f6034408f80e28277402c30d8ffc825f491c0ed812785ce002408d412188de407a08dd4df2005044e174956e81130a8c1548088822319b436d94c126f24f4c0bc86cb08262ca2081d015018e3e22059c3b90e0d025e0048000809702cc02580750c3600e400480011fdd01be1f581c328de4a243f09111114e43f40ca83ab035a17fc30082d510320cc4129835d094e075a025c04b299601bc01986be80df0e94a65404b8c323bdc05994cb0c32003c173804b04163e92025c00905fa04ac17380f900fe0ee430c806f012e012c08180c71e860dbc7de4103801205cc095404b8016012c11d8f7480971f643ef90cd19d206ac0dd804a816702cc0f2810301660e041c38edd0166040c60183b923920782081c0b30222044c08d810303c9046e30d8ed2822f07645c5917c8227186c76981e503ba067c05482c9171504460598eed020f4a7c0f240b3a006186c059902481e71d4c0bd40ed97164f5a059d0030c32160c8178ec501663e1405ec489202d02ce7c28155077200cc032854d28e6526480f867b08e611040ad8d432052206c20a8090812f086401b8e29033206ec14985bd23c50246a7094f904be07cc0fb85230a564d0a014c0ab0052058c6be80b30492122c040c5a7232101deaab8f8080eb00e40048fce80e3003c84c4065892600cca8d405586ee358a01fc619007e227c15c830f0f0220440c6935e808b00e4a65403f8c32006a01ac3e52649006e00d80bd012e019401a8895111a227c88887e10bd221643c9801b079e02040e091f71a9a1f941098193046619e483e40358036025c01c857f1ab6041a00dd06f00ca025c00d8035007e01fc44c90d71e4a3d7410c91a2807f0bf401ac03520ee00fc0048f5d022203ba01fc03f005601c47ae403f807e46ec03b813a807f3d6c0228f02806b00e40048035007e049c16d403f807e084c03a889521f617a40538edc807f00a48e882ff028e37d201ac067007e0154004803501dd00fe01f805584323c9201fc0390122474201ac89921ae00e48e880a11c4e011483d401b8036025c01c8d6d060e00d404b803900ca015401f80f30646155c325908306262a8c16d40558072014ca2b847b01da206402a40ed8072014ca2b8b8100ab07aca38403f812e00e46b68065006a006c076821300aa00e46b6803f016612641ad403f87763b7401f83ed00ae484441c92c081db00e46b6816301da3b74055811b016612640908d7c81db015c97c403f8012069476e841b03fa283c0e089e4806b006c04b8065006a00e41838d6c806b00e40298f25088e086494b94711ada1b6ca7c8d0317d5006e04b8035022e01fc1dc82fd025a226486b8039003600fc10c91bb1ec203b479e4035a0ee019404b8117006a00e40048113024e0b6c7ae81111f35049e2ab832301de192c84183131545044e44a90fb0bd2029c76e802b028e01c47ae889521f6226486b8119020a084c0ca81a7165d00d644c90d70072044c83d8f230432079c8dd80a105fe3d6c01a8fac822701dc0228f2480ef225c866889921ae17a442c87a30ff208ec8dd847b0226446c92b911f23ca2afc6928217042a01dc2af858f07d20f9c1aa82d71b0e36144194117812e00e42bf411188f6045a04bc0091fb101c60a3889921ae17a43d1823b2376447c10982ff00ba1c6404b8070814f07041f6821f06fd011644a90fb1132435c2f488590f3608646a68e05088e0114023954b03ce47dc0cc81bd08ea029c0888563066643240a041218916464208ec64d27e20ec4280411b8aae169c059854e8233225c64f8843219a06ec0d7952104660f948c94107876e015484040cb89ce032a02bc84300ae0f748a740b3805602ac24e80b2810341bc0408edc820b00a4a3340f59e3e111c82a40ed8c320c4c33191d081ab0dac062c325177e563a020c49500810306126811881634ff44aa8485124101be0d080c71e1d010601980410875015e42190cd10ce516a020c45505e900fe7938f0309e23c2a00dc03f207d00461b88d6280130044004857f055a179c98d823123ea35b4a2b801b01520102024d06f0cd642a2020c0f901a230dc16682388037)))) (q (q (ReplayFast.packedGroup 6 0x2dc59c4055820e004431f863704da524c02a824e802300a40838011127501261db83b909fa0c74131849e802300441db83b9009202e405b80ab052e127c01e859f011603fc8a0408b8006022a024c0110006463c00883b700060ee40a3804900be4c0c28a408b8aca03aa040c02305ee0082024c147076e0ee409b859f009202e46154049876e000c02f808d0fe50046083808b0022127424582450092051c13e8719026e02040e6810b057e23d48a24011820e022c008824f016e0edc1dc91610256041c31a80290bd6000c1278bc104d2049c3c2805d003e008c209838f23160324396811481170edc00183b906ee0a5c04585ad17821f1c24f40818ba6020209bc0032a7504c64c4861515cd04561dc85572ae20452024c029020e24ea014c0070052006c81d4029809204c401483b904b500a624c8028826304440244123876e000c04780eb0b4a1402088c0ab020e0edc00180f928d2434c068851b1cae14048a0808e8093001c1da83b7077204ac02280491ada044407c8123018e03bca2484cd026e04c47b18f731eea4adc43f83e5222204741d64131800e35b407c8137076a0edc0988079211504c600380f9026104de00383b50772423c098d2b708020292091c0451ada0ee47ae9077000e0edc03c906e8223012406640d7876a0edca419344819b041c07c80cd01a2035c715934d05d6008405b81fa81af041c1db9355071a008406b80b728c10346910958d1b4d033607c83b5076e4d7401285cb0a361484a248b308093041c1da85eb076e01241ca839707320b3406682af2442358c27b837b0d921b6c0fd935c819b012416680cd020e01241cb839901a207ec1da85eb076e0444098869e8223041c0248397073207ec16683b50bd60edc6ca935c81a3012416685eb01a21b6c9bc94c102221b2c0bc86591651034602482cd019b0ed42f580f901ae03446ca940280930334091813b024603340248325068a04fa024c0450bd6000c16380ff0242044c17880e902f205dc2738b89029e012403181450ae604da024c2f1004a0f941098293008a04ac0cc8007076e1f6487d8843112a0f5c02440b58bd604ec09f8325058e048408982a5016a05e40bb812503aa380a09fc34906c504ee07c92cf064a0b1c09094f482470114091813b020e0ed41db800301f24f3ca2487c1027e189c1638b992456009209dc0cd020e0ed41db813b02920b1c07c81fb1662172c9a241498bd603ac99886ce8277033427e84f702ee03e408383b5076e4d1407182c703f5048e06683b50bd60edc1178325058e03fc09086cb02f2038c27b817702464d12098d54f26b9033605b80cd04de0e2a066c0b707420334022800300c201742c08149027607d4098802282930ee42e5810109ee153c0428b30827702dc0018061076a0edc4b1925482630ed41db800304f6018432d8962819b01141da83b7000604c41d080b704ce09a4136801f0046018402e810112c616049e880cc8263041c1274127876a0edc00180b704ce008c4b1806082470bc49e74121876a0edc17c82fb0dca1b8c9a2411785f20beca34411594c627d40c88a1e821b0bb41759468821702ac001833d02163914310832482170bcc1789468820b0d1c082410380060dc41b9808c81e30ee482a40e7a02e407c1f590288167001c2f4409782da04d2027d139009d0226ac0808880ef001c8e1406f8d020e4c720404d800e225a025c2a700c90116004803902550106812800902f5001e0038041008a063c02580ee808b001c020804500123df4025c0c70275011602080319276004e01681e4800f012c00380450026116c45d83c902aa00c420f804d09b2004a018c45b0baa173425c8584802705541d2803100260036006802d80ca0e7c0a44013812e0e9401680770026010402280310256230402586191eca12047954013874a00c40958045005a0104009806f0c32012c0e083ed016608ec55f828903c502ce7a180c71ec1004e82683a5005a00c402080b300263d5a059cf09018e3c62009c04b07da38340e08099074646bc009823706ba1e443c787d9107221048fb819727fe0efca2d914f06620b5413f844b089a11fc2828e01106501de0208077008a01040594097808a010400480970167186408140978012010403b406f8256003402586191ed63cdc7d5810b2045011603780452b02025a032d15f2b020c941618064812f53fc0069321022e067a022c045006201bc0068e3704560192022c0b3008901be04b804112750196ac081d9036d011604b804103ca24ea020c0450082049c0f281550241010608a80450066012c09381e500ca01040dd81cf038201bc8028619206501be32694e10c1e04342938204808301140aa804b022a00cc09381e500de084c0ca87d90fbe4334073861900822afc8118467110a4072020c06f0426012c08a81950fbe01140aa804100663dac23380f11ec9039e0378213009604540ca87df008a0554020803301ce3d5423380f11ea5039e0378213009604540ca87df008a0554019812703ca039c800846702ad039e02283b905660114020806f04260454078804b032a1f6486681ab0fbe1e6c3c8884302aa049c0f280e70882455478e83d11e29039e022804100de084c08a8131056203c40ca87d9219a06ac11987df19d201940198127087610f4243854312d2) (q (ReplayFast.packedGroup 6 0x4402c8e030b960d340e68055802223cc19e8084802301640838e03028e00442b9854b076605f42698059020e380c00885730a960ecc02a8b7101f9015602c8e03088201ec0f280110a9a0114812852f00aa214c87081070ae6152c1d988f5020213341e19016802300ac0a3813300be0b64008405f80b2041c70188d9069a15e43c640118056051c09980590f0a46dc00890c504d609e415982970c750046479831b063200ac0a3813300b21e1403d8011064a0abc13c8738802301647018579074e0a9423c84e50022172c184405980be0e5402c88f30636021202cc07f00f6017c109852f00d6168c2cf854b0e320bfc1b5807d08820164049812b015a0a4c04d90ed2636008204dc053013502b6109807f0a5e01ac2d1871905fe01f4220846d0a96236426680ad00a6020484740ada1da4c6c040904680fb017c03585a30e320dac2cf85cd015901ae297805f028e00ac03e85d50ae215cc2a288d9089201ac056c023028e00ac62492c2813702a482a406b8056051c02f807d00fe084c239809b02d20acc38c82ff00d6014c05480f080d7012442d8781004a4c6c035409b8baa4b0c2f6849e80fb01fc02f8395015a0c6c38c837b05b201f4337934080fb0e5c1ca807b055e040a02fc22f004601ec03e812b0426051c01580e90526017c07d82a528920b64266944709ca176c961844123960394010405f80f60794074809b00fa2f040a382af064a2dcc02f827302ce115c16080bf093e18ea074c09b02ce008c03d81e500fa2f040a3802b11b24f3c1a6944701f60ecc192805f04e602fe25b863a815b153c042409b804601ec0f2807d1782051c015871902660bfc19f831f0a5e153439185450a960114812809b069a0ecc0829002813700ac0a381330e320cfc18f8545179a03ec17482a528920b640e3407d805601f41a2816302260c9404d811a80fb236403e84e1069a4f3c0a3802b1bea058c07d833f063e04cc5bc816b00be07fc1d9407d82c603a203dc147005602fc8da80bf00f6168c2cf871900fa068c990899505b501f603d85a30e3216742a580bf028e00ac114831f26f61c2203dc07b045a380a03dc0bf021602b4086801f0ae61fb42a7807b264201f2085c1470215043640980bf828e02fc085c22d22e902fe05f84c31106008ca7240bf817e380c02f8229010a008c06185d50b9a4fd42a740bf8046042c05f8785020e53940cf410b81f60a849e740fd81fa5122083c7850986380a082c6e7083a12f431e410391b213749e7405f828e00ac02f82711c050406015812511b2512407c941c81ff36ec40f40e985b6051c2d9813680370b4c7a74007800e006a06ec0070231036e003824a80f3001c03c40d7800e498206ac00703cd034e003818481a3001c5b540cd800e43ba062c0070405029600380a48173001c0c440b7800e495a05ac007104102be003954a8157001c70240a9800e4742047c0071a7d023600390d88117001ca3b4081800e2382035c00721e501a600390d080c7001c44f4061800e225202ec00711310156003842c8093001c217403d800e1c42012c007041d008e00882b28043001c66c401f80220b6a00bc00b0023004405480110092007c00b802106ee0dcc1bd84d72441008600f83b70172008c0108d63072a26c431f4023803e005c9ab8da6804300440048107003e005c7a785eb076e000c1dc802101d60dc41ba83690c7e18e425d849f0b3e015451e89c500d224aa010c01f0046040428d802080474d5c0088009020e3d3c2f583b700060ee442685010b3a009402a80230079015639681392ae1009656f89c500d624aa00bc0ab02de040c07580170245007e001801f015607b40088bbf018a04140d1401f803e00440128049977e45f406240258bd60b343b086cf009218fa00fc011020e44d40628377003d008e0088107226a035200fc2cd1ac5004608385eb0052004402a808f00ce007c31f863704da093ca49837706d61b3c00b84fd00461cb43aa857502b9008e00183b9004602bc2ab4023800604e449d401f81f2015400f82c700aa007c09080230022017431d85eb0d96193406b401f8046009400f80b700aa1d7c3b08003064a178c0a892cf01a6451c0ea8062804701543b0801f016e008c3af808f00ce020436280611661020602a8761003e02dc011808f00ce038c9998061816a20d49e740238022017431d808f00ce041c5cc82eb05e20344071401f8022017431d8055020e0ed42f583b700461314030808d003e105c4a18b990a360bac36540238022017431d8107291e0204011864d03f50186008805d0c760ed41db84c50a52193420b405d80aa1d7c3b0808f00ce041c001824f04d2099c04580b7004601740308529097e4e92047c055002200a40838003077200dc7a780ab21ee023c6be80db0ea6033494595711255036e00890f7048a000c055808f020e18dc06e810d01b651a404681fa81bb004431b80ab0006023c02a81070bd61b3c36480dd022e1d9c5cc9468819b0ee43a98631251655c42ac8b0880ab044402a40b986ea02e40758101109902e61bd837501c5015602a801101f20334045863b0caa02e41bd83751ac502e607c8107076e02e40128415109a03a46d382d105d203469e793328173041c1db81f701a20c94426815102f902360108609003d022e0838379049e) (ReplayFast.packedGroup 6 0x40ec01f8fcf0012400c0638f910166300c173801119d2415c07a931e804f00fc7e780092006043c01f8fcf0012400c01381df20ad009e81d802f05ce009a017c0491eae3b4c002804501ea00fc7e780092006036c9d4802e80933b4c00283f320aa011478f932510721e4401f8fcf01761bfa022c03f1f9e00240449002800b00fc7e79047008a00fc7e78009200600146019056800b0104769803f1f9e0024801804920b60184026878f1086001402383ef00a1001601f8fcf0012400c0029046809300fc7e790470092057c82c404980c222340208ed3007e3f3c0049003208e1b4c037804707de180c0dd8e40808b057c0a94041807e3f3c004929f2005001634083f707f20b3c00292b109fe03ac2d68040807f063c0f2803f031e01247ab8045008e12441884045831e079401180392636018c3f080b3208e01140538ed2808b01247ab82fd031e0794011903b00724c6c823804501ea01dc1f28d89014901260c781e5004600e4022806720764c6c06380a51f22070c0e090571da61524173804700f24152022c07f20aa063c0f2802300724c6c1888045008e3b4c00f80791ead011603191110fc2384401b818f03ca008c70680b923ee0dfc55a833104a60b541ae882f10060882011d003201a008c01b80448047403478b80c700463e12023c04903ca407c0248feb209a001c01c804703710126004802d203d011e83780110bc9011601a8928808307941d98b710296012c06c403f801e400a01dc7e10f0236bc14180d4804700040ba902e803701fc011905d003603ba01ac0111e2d00ce333803e805f14fc81d4029813e3c92010c0df000d007600e8edc8037031c003401981a6001a00bc1e50b2500560628006801b0024014400b80124092001c93b0003002c00680010006300c806400b801a000c60180010015003600081e5002a002e00683b928e65264219800a802b07948068001808a006c00480390002162c01781a500060054326801900823fac7ec8fe51fee01d415c80211fea016c39c94e9002e084c2bc87ef11e2302c29c83f4804300247ec8ff7057252ec33a806101ba438478880350121006e00480390002162c02281a5000600547f58fd91fca3adc01080f30b26006a010c009000200e47ec80451d6e00547f2858b1fd652ec00dc05700990066001864d0ce21d4c8e28909057a0302001c019003600841e7801900064032010c0190042006c80f402180420064806801900420034a4c844128e611cc05e8d432051008600c801b801200040c58040803307948af8059003201940f2401982860792006c0111e2e003481280191e9e006c0ac800308f6005480b8447016e350c42a879f00e602648148ec502ca07a4076401ba04a00647a78f17001a0084001847b002a405c22380b71a86214c81490f903d2006c03e81608043409400c8f4f000611ec297804910aa210c00a901707b20d4c2738da71d89006e0238043042602649eb8ec480333c5c0069025002a405c0018015088e0f3c094902901ce022c0668665205a14bc0da902a801b3c5c812800303de003400a90170032164c3268447015601dc23983e507da4e240488ec4801b0054006902b0032405a006c003002a199414c800d088e022c814401980b6133439d84470786034441d90e10a5e435c05a939b05fe03545bb9006801b008410c8ffe8007000c1db881b000600341db815b205640b400a80a3003200cca3994990922121422080b10e0e13d409583e100c60a641f287e1032e01dc3c440198022000c006902d204a006478b85bf20050066001800d002a405a006c3b700bd000e80f81e5009e000c00c801b06361cb41bd91b90019006e2a6909e803317ac02f400380060794211804f06361d6c89f8def0c3e193c39387290bd6152c169849e800707942118019006e013c00a831b0036068c00180e10e36059492980c90269000e89c8399072a000c097401b80aa027200cc0111e59005601d800f00360c5c00c81e5091209748158235002a4024809808701ee3afc8078ec3011e01841f290fb2596452478982191ff9005600d800f007600640f28489204a005480f403b80320874095401b801e00640f2801b04ba40aa00dc01903ca12248129475043a035c7a74019801212241da806b204a0974815801928ea035c00d401980d6002480f83ff04b247ec1d9816701060ffc8fd82590766006418c803b064a1df48b5403b87fe47ec12c83b3225a04f403d4019a3f6096407f8139023e47ec12c80ff026a020c035803b0912021c00c850f05a2156a041c3ff23f609641d980ff0912021c00c806b072e0e6418d875d012e143c1008729019e0f340cf40198e8607a403e83ff0032050c0a6816d0eba0ed440d93e7023a0dc4075407d86320c6c0a6407b82ce038a035c3b500bf0b4c0064059a2722de202ac62d0c4e1304982402b83820292008c02b028e01643c28e03020e004402a805f00461c64099833903a6030c035836b012901ae02a88d900b2380c011878500d600ac0a3805f02661ec408380110e32074c06183fd00ce15e419c807b03ca00dc084831f073e0d0c14f870905a6139416886750d4a04c403e808313222b2c581407d93022b2c563405580d6004402c81071c061e140a3802b00aa15cc19c83b30b461c640a283990892008c04a80c280d7))) (q (ReplayFast.packedGroup 4 0xc00d400f800600140008009000e002c007883f00c6005c335802904320a04052801900e254240dd945528e24dc417e83e5264a014a007c007001600040028009007602940638f370052070c78680a301f200840268f31008e009c782400b801200e400040078012001c00240098026008c0004003831e000600180090002004c0128047001e002c0af902b201a51d406b80c71e9e08747c2402584ca0002007c00105c6000c0048030800707bc0078001800200b40008009202e00040048025205e002400140258002009400583b9025a002449d402580120094335900c804b00140048dfb1bee0174059885719d2009401a8447015e4c9404080690a6214d428684a50b8e1f24017830f201900be0028009006a01a4239810900ba1e6404680a90466086c0a0804300da31247a74025800a017446e90d708461bdc0048f852ae22dfc18980a1088200f410992fc800307bc002812b000e3f9401f855d1fde011c0208f11088e031c7be816300020ca40458ff3004a1fdc02b8eb7005e04746d34025800a001c7f2803f0aba3fbc02080471e22111c0638f7d00020ca40458ff30c9a3fe4187802507e2001400092c707963fe2020c005000e031c0088f7c807f0bf4095402f81f2009e2dc8db305621af4065400580823b4c002802702a6) (q (ReplayFast.packedGroup 2 0x3bd400f8f348007002c77b80031e6d0046006800b000a00240088021002a42fa008c00b001a000400480051eea00cc7b9400f801a002c6b6400d80020024003802b0016001c0028001001a007477b80c71d4e018c3c08011098e3a1a006c009000a001c0078037001a000c01082b3018e081a001c00b0012) (ReplayFast.packedGroup 0 0x1e001c0008009000a00340088063014a00ec0e080030066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41673 : (runProg 6 (evenMask 217) (s41673,get4 s41673 0) p41673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h85 h89 h105 h114 h115 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s41673 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7569 u85 85),(R u65 Z29 65)⟩,⟨Z1040,Z4316,Z1040,Z1040⟩,⟨Z1851,Z5230,Z1851,Z1851⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6451 u85 85) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z335,Z3738,(R (R (R Z7716 u41 41) u89 89) u105 105),Z335⟩,⟨Z1258,Z4490,Z1258,Z1258⟩,⟨(R Z2001 u55 55),Z5445,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2967 u50 50),(R Z6720 u89 89),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u75 Z600 75),Z3976,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1471,Z4686,Z1471,Z1471⟩,⟨(R Z2236 u105 105),Z5704,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3114,Z6888,Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4152,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1628 32),Z4929,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),Z6050,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3328,(R Z7411 u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3589,Z7603,(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1119 u54 54),Z4354,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1870,Z5304,Z1870,Z1870⟩,⟨(R u118 Z2776 118),(R (R (R Z6506 u41 41) u89 89) u105 105),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z360,Z3793,Z7773,Z360⟩,⟨(R u74 Z1347 74),Z4534,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2030,Z5507,Z2030,Z2030⟩,⟨(R Z2997 u114 114),Z6746,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z647,Z4020,Z647,Z647⟩,⟨(R Z1515 u89 89),Z4726,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2279 112),Z5771,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3143,(R Z6981 u85 85),Z3143,Z3143⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4186,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1649 96),Z4981,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z6130,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3385,(R Z7443 u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3642,(R (R Z7641 u85 85) u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨Z1180,Z4410,Z1180,Z1180⟩,⟨Z1924,Z5352,Z1924,Z1924⟩,⟨Z2840,Z6569,Z2840,Z2840⟩⟩,⟨⟨Z403,Z3848,Z403,Z403⟩,⟨(R Z1385 u11 11),Z4578,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2070 112),Z5607,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3038,Z6808,Z3038,Z3038⟩⟩,⟨⟨(R Z694 u10 10),Z4058,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1548 96),Z4776,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z5862,Z2329,Z2329⟩,⟨(R u118 Z3193 118),Z7080,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z992,Z4230,Z992,Z992⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5062,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z6316,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3452,(R Z7489 u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3675,(R Z7688 u89 89),(R Z296 u66 66)⟩,⟨(R u32 Z1218 32),Z4450,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1959,Z5396,Z1959,Z1959⟩,⟨(R u49 Z2895 49),(R (R Z6630 u41 41) u105 105),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 Z557 75),Z3872,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1426 32),Z4634,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2181 74),Z5654,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3086,(R Z6836 u89 89),Z3086,Z3086⟩⟩,⟨⟨(R Z749 u11 11),Z4106,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1579 32),Z4904,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R Z5982 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u119 Z3255 119),(R Z7127 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z1021,Z4272,Z1021,Z1021⟩,⟨(R (R Z1815 u67 67) u115 115),Z5170,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2484 112),(R (R Z6373 u41 41) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,(R Z7521 u89 89),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3553,(R Z7579 u89 89),Z158⟩,⟨Z1051,Z4326,Z1051,Z1051⟩,⟨Z1856,Z5263,Z1856,Z1856⟩,⟨Z2673,(R Z6460 u85 85),Z2673,Z2673⟩⟩,⟨⟨Z342,Z3759,(R Z7731 u89 89),Z342⟩,⟨(R u9 Z1266 9),Z4502,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u119 Z2009 119),Z5454,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2973,Z6725,Z2973,Z2973⟩⟩,⟨⟨Z618,Z3990,Z618,Z618⟩,⟨Z1481,Z4696,Z1481,Z1481⟩,⟨(R u48 Z2248 48),Z5715,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3120,(R Z6934 u85 85),Z3120,Z3120⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4160,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1634 32),Z4936,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2402 48),Z6064,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z7422,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3614,(R (R Z7612 u41 41) u105 105),(R u65 Z221 65)⟩,⟨Z1138,Z4370,Z1138,Z1138⟩,⟨(R (R Z1893 u5 5) u33 33),Z5309,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z6525 u89 89),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z379,Z3800,(R (R Z7781 u41 41) u105 105),Z379⟩,⟨Z1351,Z4546,Z1351,Z1351⟩,⟨(R u48 Z2039 48),Z5564,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,Z6787,Z3006,Z3006⟩⟩,⟨⟨Z654,Z4030,Z654,Z654⟩,⟨(R u32 Z1520 32),Z4733,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z5788,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3155 u117 117),(R (R Z6994 u41 41) u105 105),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4198,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z4990,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R (R Z6144 u41 41) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,Z7455,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z275,Z3649,(R Z7646 u85 85),Z275⟩,⟨(R u119 Z1192 119),Z4422,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1933,Z5362,Z1933,Z1933⟩,⟨(R Z2865 u55 55),Z6578,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u74 Z497 74),Z3854,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u75 Z1403 75),Z4586,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2076 112),Z5616,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3047 u115 115),Z6815,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u74 Z703 74),Z4066,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1558 96),Z4785,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2336,Z5870,Z2336,Z2336⟩,⟨Z3211,(R Z7084 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z998,Z4242,Z998,Z998⟩,⟨(R (R Z1761 u66 66) u114 114),Z5072,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2472 112),(R (R Z6322 u41 41) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3458,(R (R Z7494 u41 41) u105 105),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z308,Z3684,(R Z7695 u89 89),Z308⟩,⟨(R u96 Z1232 96),Z4458,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u118 Z1967 118),Z5403,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2908 49),(R (R Z6645 u41 41) u105 105),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3876,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1440 96),Z4646,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2197,Z5662,Z2197,Z2197⟩,⟨Z3093,(R (R Z6849 u41 41) u105 105),Z3093,Z3093⟩⟩,⟨⟨Z764,Z4118,Z764,Z764⟩,⟨(R u96 Z1599 96),Z4911,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),(R (R Z6002 u41 41) u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7139,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1025,Z4280,Z1025,Z1025⟩,⟨Z1820,Z5184,Z1820,Z1820⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6392,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3503,Z7531,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3561,(R Z7585 u89 89),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4334,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1860,Z5280,Z1860,Z1860⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R (R Z6467 u41 41) u85 85) u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z3763,Z7747,(R Z349 u67 67)⟩,⟨(R Z1276 u17 17),Z4512,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2016,Z5472,Z2016,Z2016⟩,⟨Z2982,(R Z6736 u85 85),Z2982,Z2982⟩⟩,⟨⟨(R u9 Z624 9),Z4002,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1485,Z4706,Z1485,Z1485⟩,⟨(R u48 Z2255 48),Z5724,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3130,(R (R Z6952 u41 41) u105 105),Z3130,Z3130⟩⟩,⟨⟨Z894,Z4168,Z894,Z894⟩,⟨(R u32 Z1639 32),Z4946,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2406 48),Z6080,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,(R (R (R Z7427 u41 41) u85 85) u105 105),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3618,Z7621,(R u65 Z233 65)⟩,⟨(R Z1142 u85 85),Z4386,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1899,Z5330,Z1899,Z1899⟩,⟨(R u119 Z2822 119),Z6535,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z385,Z3828,(R (R Z7801 u41 41) u105 105),Z385⟩,⟨Z1360,Z4556,Z1360,Z1360⟩,⟨(R u48 Z2047 48),Z5575,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3020 u51 51),Z6796,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z665 u73 73),Z4042,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1530 32),Z4738,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,Z5827,Z2303,Z2303⟩,⟨(R Z3179 u54 54),(R (R Z7016 u41 41) u105 105),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z967,Z4212,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5011,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z6164,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3399,Z7467,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z282,Z3660,(R Z7657 u85 85),Z282⟩,⟨Z1201,Z4432,Z1201,Z1201⟩,⟨(R Z1950 u54 54),Z5381,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R (R Z6602 u41 41) u105 105),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3860,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R Z1408 u89 89),Z4606,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2158 u10 10) u41 41),Z5637,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z3052,(R Z6820 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z714 74),Z4078,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1570,Z4823,Z1570,Z1570⟩,⟨(R Z2343 u105 105),Z5930,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R Z3236 u55 55),Z7101,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1008,Z4254,Z1008,Z1008⟩,⟨Z1770,Z5113,Z1770,Z1770⟩,⟨(R u112 Z2476 112),Z6349,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3464,(R Z7506 u85 85),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3716,(R Z7699 u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z4468,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1972,Z5416,Z1972,Z1972⟩,⟨(R u113 Z2930 113),(R (R Z6652 u41 41) u105 105),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z3880,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1450 96),Z4658,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2214 u11 11),Z5679,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3101,(R (R Z6863 u41 41) u105 105),Z3101,Z3101⟩⟩,⟨⟨(R u75 Z768 75),Z4134,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1603 96),Z4916,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z6008,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7155 u41 41) u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1030,Z4290,Z1030,Z1030⟩,⟨Z1830,Z5191,Z1830,Z1830⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),Z6410,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3512,Z7544,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3568,Z7591,Z185⟩,⟨Z1101,Z4344,Z1101,Z1101⟩,⟨Z1866,Z5298,Z1866,Z1866⟩,⟨(R u49 Z2699 49),(R Z6489 u85 85),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z354,Z3769,(R (R Z7753 u41 41) u105 105),Z354⟩,⟨Z1316,Z4520,Z1316,Z1316⟩,⟨Z2021,Z5489,Z2021,Z2021⟩,⟨Z2991,Z6740,Z2991,Z2991⟩⟩,⟨⟨(R u9 Z631 9),Z4012,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1502,Z4716,Z1502,Z1502⟩,⟨(R u112 Z2269 112),Z5745,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3135,(R (R Z6971 u85 85) u89 89),Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4176,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z4960,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6112,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3375,(R Z7436 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z261,Z3633,(R (R Z7635 u85 85) u89 89),Z261⟩,⟨Z1159,Z4398,Z1159,Z1159⟩,⟨(R Z1918 u117 117),Z5342,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6548,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z392,Z3832,(R (R Z7822 u41 41) u105 105),Z392⟩,⟨Z1375,Z4566,Z1375,Z1375⟩,⟨(R u112 Z2061 112),Z5588,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3031,Z6800,Z3031,Z3031⟩⟩,⟨⟨(R Z670 u73 73),Z4050,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1534 32),Z4769,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2311,Z5849,Z2311,Z2311⟩,⟨(R Z3184 u54 54),Z7068,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4220,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5055,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2460 48),(R Z6307 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3436,(R (R Z7473 u41 41) u105 105),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z289,Z3668,(R (R (R Z7670 u41 41) u85 85) u105 105),Z289⟩,⟨(R u32 Z1210 32),Z4440,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1955,Z5385,Z1955,Z1955⟩,⟨(R u118 Z2878 118),Z6618,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3866,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1419 32),Z4618,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2177 74),Z5649,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3078,(R Z6829 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z724,Z4090,Z724,Z724⟩,⟨(R u32 Z1575 32),Z4867,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2347 u105 105),Z5956,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u119 Z3251 119),(R Z7112 u85 85),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1016,Z4264,Z1016,Z1016⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5147,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6359 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3489,(R (R (R Z7515 u41 41) u89 89) u105 105),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z328,Z3724,(R Z7706 u89 89),Z328⟩,⟨(R u96 Z1247 96),Z4478,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1988,Z5434,Z1988,Z1988⟩,⟨Z2958,Z6701,Z2958,Z2958⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3884,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1457 96),Z4670,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2232,Z5692,Z2232,Z2232⟩,⟨Z3107,Z6871,Z3107,Z3107⟩⟩,⟨⟨Z777,Z4144,Z777,Z777⟩,⟨(R u96 Z1607 96),Z4924,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),Z6030,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3318,(R Z7399 u85 85),Z3318,Z3318⟩⟩,⟨⟨Z1036,Z4302,Z1036,Z1036⟩,⟨Z1846,Z5203,Z1846,Z1846⟩,⟨Z2647,(R (R Z6422 u41 41) u105 105),Z2647,Z2647⟩,⟨Z3521,(R (R Z7551 u41 41) u105 105),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3531,(R (R (R Z7571 u41 41) u85 85) u105 105),(R u65 Z30 65)⟩,⟨Z1041,Z4318,Z1041,Z1041⟩,⟨Z1852,Z5242,Z1852,Z1852⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6452 u85 85) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z336,Z3741,(R (R (R Z7717 u41 41) u89 89) u105 105),Z336⟩,⟨(R u9 Z1260 9),Z4494,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R Z2002 u55 55),Z5447,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2968 u50 50),Z6721,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 Z601 75),Z3978,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1477,Z4688,Z1477,Z1477⟩,⟨Z2242,Z5706,Z2242,Z2242⟩,⟨Z3115,(R Z6890 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4154,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1629 32),Z4932,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),(R Z6054 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3331,(R Z7412 u89 89),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3591,Z7604,(R (R Z190 u66 66) u67 67)⟩,⟨Z1133,Z4358,Z1133,Z1133⟩,⟨Z1871,Z5305,Z1871,Z1871⟩,⟨(R u118 Z2780 118),(R (R (R Z6508 u41 41) u89 89) u105 105),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z375,Z3794,(R (R Z7776 u41 41) u105 105),Z375⟩,⟨Z1348,Z4536,Z1348,Z1348⟩,⟨(R u48 Z2032 48),Z5508,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2998 u114 114),(R Z6781 u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z648,Z4022,Z648,Z648⟩,⟨(R (R Z1517 u85 85) u89 89),Z4728,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z5785,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,(R Z6984 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4188,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1650 96),Z4982,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z6132,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3388,(R (R Z7446 u41 41) u105 105),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3644,(R (R Z7642 u85 85) u89 89),(R (R Z269 u2 2) u5 5)⟩,⟨(R u119 Z1181 119),Z4414,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1925,Z5353,Z1925,Z1925⟩,⟨(R (R Z2861 u54 54) u55 55),Z6570,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z404,Z3849,Z404,Z404⟩,⟨(R u75 Z1394 75),Z4580,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2071 112),Z5611,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3041,Z6809,Z3041,Z3041⟩⟩,⟨⟨Z695,Z4060,Z695,Z695⟩,⟨(R u96 Z1549 96),Z4777,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2330,Z5865,Z2330,Z2330⟩,⟨(R u118 Z3201 118),Z7081,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z993,Z4234,Z993,Z993⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5065,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2467 48),Z6317,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3454,(R Z7490 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3677,(R Z7689 u89 89),(R Z298 u66 66)⟩,⟨(R u32 Z1219 32),Z4452,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u118 Z1960 118),Z5397,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2898 49),(R (R Z6632 u41 41) u105 105),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3873,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1430 32),Z4638,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2182 74),Z5656,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3087,(R Z6837 u89 89),Z3087,Z3087⟩⟩,⟨⟨(R u75 Z761 75),Z4110,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1580 32),Z4906,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z5994,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u119 Z3257 119),(R (R Z7130 u41 41) u105 105),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z1022,Z4274,Z1022,Z1022⟩,⟨(R (R Z1817 u67 67) u115 115),Z5176,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),(R (R Z6375 u41 41) u105 105),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,Z7522,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3555,(R Z7580 u89 89),Z159⟩,⟨(R (R Z1063 u5 5) u17 17),Z4328,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1857,Z5267,Z1857,Z1857⟩,⟨Z2674,(R Z6462 u85 85),Z2674,Z2674⟩⟩,⟨⟨Z346,Z3760,(R (R Z7734 u41 41) u105 105),Z346⟩,⟨Z1267,Z4506,Z1267,Z1267⟩,⟨(R u119 Z2013 119),Z5455,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2975,Z6733,Z2975,Z2975⟩⟩,⟨⟨(R u9 Z619 9),Z3994,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1482,Z4698,Z1482,Z1482⟩,⟨(R u48 Z2249 48),Z5716,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,(R Z6935 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4162,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1636 32),Z4938,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z6066,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R (R Z7423 u85 85) u89 89),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3615,(R (R Z7615 u41 41) u105 105),(R u65 Z225 65)⟩,⟨(R u118 Z1139 118),Z4378,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5311,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6529 u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z380,Z3823,Z7785,Z380⟩,⟨(R u74 Z1352 74),Z4548,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2041 48),Z5565,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,Z6793,Z3009,Z3009⟩⟩,⟨⟨Z658,Z4032,Z658,Z658⟩,⟨(R u32 Z1521 32),Z4734,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z5800,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3156 u117 117),Z7000,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4202,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z4996,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z6146,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,Z7460,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z276,Z3651,(R Z7651 u85 85),Z276⟩,⟨(R u119 Z1193 119),Z4426,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1937,Z5363,Z1937,Z1937⟩,⟨(R Z2866 u54 54),Z6592,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 Z498 74),Z3855,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1404,Z4588,Z1404,Z1404⟩,⟨Z2079,Z5619,Z2079,Z2079⟩,⟨(R Z3049 u115 115),Z6817,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z704 74),Z4068,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1559 96),Z4789,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2337,Z5871,Z2337,Z2337⟩,⟨(R Z3233 u55 55),(R (R Z7088 u41 41) u105 105),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z999,Z4246,Z999,Z999⟩,⟨(R (R Z1762 u66 66) u114 114),Z5087,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2473 112),(R (R Z6323 u41 41) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3460,(R (R Z7501 u85 85) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z309,Z3708,(R Z7696 u89 89),Z309⟩,⟨(R u96 Z1235 96),Z4462,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1968,Z5407,Z1968,Z1968⟩,⟨(R u49 Z2911 49),(R (R Z6646 u41 41) u105 105),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3877,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1444 96),Z4650,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2206,Z5666,Z2206,Z2206⟩,⟨Z3094,Z6850,Z3094,Z3094⟩⟩,⟨⟨Z765,Z4122,Z765,Z765⟩,⟨(R u96 Z1600 96),Z4912,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R (R Z6003 u41 41) u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7144,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1027,Z4282,Z1027,Z1027⟩,⟨Z1821,Z5185,Z1821,Z1821⟩,⟨(R u113 Z2518 113),Z6393,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,(R (R Z7532 u41 41) u105 105),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3563,(R Z7586 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1095,Z4336,Z1095,Z1095⟩,⟨Z1863,Z5287,Z1863,Z1863⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R (R Z6468 u41 41) u85 85) u105 105),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R Z351 u67 67),Z3764,(R (R Z7748 u41 41) u105 105),(R Z351 u67 67)⟩,⟨Z1307,Z4514,Z1307,Z1307⟩,⟨(R u119 Z2017 119),Z5475,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2984,(R Z6737 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R u9 Z625 9),Z4006,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1486,Z4708,Z1486,Z1486⟩,⟨(R u48 Z2259 48),Z5737,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3131,(R Z6960 u89 89),Z3131,Z3131⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4170,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z4951,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z6092,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,(R Z7433 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3619,Z7622,(R u65 Z238 65)⟩,⟨Z1148,Z4388,Z1148,Z1148⟩,⟨Z1901,Z5331,Z1901,Z1901⟩,⟨(R u119 Z2823 119),(R (R Z6542 u41 41) u105 105),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z386,Z3829,(R (R Z7802 u41 41) u105 105),Z386⟩,⟨Z1362,Z4558,Z1362,Z1362⟩,⟨(R u48 Z2048 48),Z5576,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3021 u51 51),Z6797,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z666 u73 73),Z4044,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1531 32),Z4740,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,Z5834,Z2304,Z2304⟩,⟨(R Z3180 u54 54),(R (R Z7019 u41 41) u105 105),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z984 u115 115),Z4214,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u96 Z1658 96),Z5015,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z6293,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3432,(R (R Z7468 u41 41) u105 105),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z283,Z3661,(R Z7659 u85 85),Z283⟩,⟨(R u32 Z1203 32),Z4434,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,Z5382,Z1951,Z1951⟩,⟨(R u119 Z2872 119),(R (R Z6603 u41 41) u105 105),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3861,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1413,Z4610,Z1413,Z1413⟩,⟨(R (R Z2159 u10 10) u41 41),Z5638,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3054,(R (R (R Z6822 u41 41) u85 85) u105 105),Z3054,Z3054⟩⟩,⟨⟨(R u74 Z715 74),Z4080,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1572,Z4834,Z1572,Z1572⟩,⟨(R Z2344 u105 105),Z5942,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u119 Z3248 119),(R Z7108 u85 85),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1010,Z4258,Z1010,Z1010⟩,⟨(R (R Z1787 u3 3) u33 33),Z5136,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2477 112),Z6350,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,(R Z7511 u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3718,(R Z7703 u89 89),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),Z4470,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1977,Z5417,Z1977,Z1977⟩,⟨(R (R Z2942 u89 89) u105 105),Z6664,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3881,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1451 96),Z4662,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,Z5680,Z2223,Z2223⟩,⟨Z3103,(R (R Z6866 u41 41) u105 105),Z3103,Z3103⟩⟩,⟨⟨(R u75 Z769 75),Z4138,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1604 96),Z4921,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z6020,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7156 u41 41) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1031,Z4294,Z1031,Z1031⟩,⟨Z1834,Z5192,Z1834,Z1834⟩,⟨Z2628,Z6414,Z2628,Z2628⟩,⟨Z3515,(R (R Z7546 u41 41) u105 105),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3572,Z7595,Z186⟩,⟨Z1103,Z4346,Z1103,Z1103⟩,⟨Z1867,Z5301,Z1867,Z1867⟩,⟨(R u49 Z2700 49),(R Z6492 u85 85),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z356,Z3771,Z7757,Z356⟩,⟨(R Z1328 u10 10),Z4522,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u119 Z2022 119),Z5493,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2993 u114 114),(R (R Z6741 u41 41) u105 105),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z634,Z4014,Z634,Z634⟩,⟨Z1508,Z4718,Z1508,Z1508⟩,⟨(R u112 Z2273 112),Z5746,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3137,(R Z6972 u85 85),Z3137,Z3137⟩⟩,⟨⟨Z920,Z4178,Z920,Z920⟩,⟨(R u96 Z1646 96),Z4971,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6114,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3378,(R (R (R Z7437 u41 41) u89 89) u105 105),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z262,Z3635,(R (R (R (R Z7636 u41 41) u85 85) u89 89) u105 105),Z262⟩,⟨Z1160,Z4402,Z1160,Z1160⟩,⟨(R Z1920 u117 117),Z5343,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6560,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z395,Z3842,(R (R Z7830 u41 41) u105 105),Z395⟩,⟨Z1378,Z4570,Z1378,Z1378⟩,⟨(R u112 Z2064 112),Z5597,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,Z6804,Z3032,Z3032⟩⟩,⟨⟨Z671,Z4052,Z671,Z671⟩,⟨(R u32 Z1535 32),Z4771,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,Z5852,Z2315,Z2315⟩,⟨(R u118 Z3189 118),Z7069,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z989,Z4222,Z989,Z989⟩,⟨Z1712,Z5056,Z1712,Z1712⟩,⟨(R u48 Z2461 48),(R Z6308 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,Z7477,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z293,Z3670,(R (R (R Z7671 u41 41) u85 85) u105 105),Z293⟩,⟨(R u32 Z1212 32),Z4442,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1956 118),Z5389,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2879 118),Z6620,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3868,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1420 32),Z4626,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2178 74),Z5651,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3080,(R Z6830 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R Z746 u11 11),Z4094,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1576 32),Z4900,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,Z5972,Z2348,Z2348⟩,⟨(R u119 Z3252 119),(R Z7120 u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z1017,Z4266,Z1017,Z1017⟩,⟨Z1796,Z5158,Z1796,Z1796⟩,⟨(R u112 Z2481 112),Z6365,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,(R Z7516 u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z329,Z3733,(R Z7711 u89 89),Z329⟩,⟨Z1250,Z4480,Z1250,Z1250⟩,⟨Z1990,Z5437,Z1990,Z1990⟩,⟨Z2959,Z6708,Z2959,Z2959⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3885,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1458 96),Z4674,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2233 75),Z5693,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3108,Z6872,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4146,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z4926,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z6041,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3320,(R Z7400 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z1037,Z4306,Z1037,Z1037⟩,⟨Z1847,Z5206,Z1847,Z1847⟩,⟨Z2648,(R (R Z6423 u41 41) u105 105),Z2648,Z2648⟩,⟨Z3524,Z7555,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3533,(R Z7572 u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1044,Z4320,Z1044,Z1044⟩,⟨Z1853,Z5251,Z1853,Z1853⟩,⟨Z2671,(R Z6456 u85 85),Z2671,Z2671⟩⟩,⟨⟨Z340,Z3756,(R Z7721 u89 89),Z340⟩,⟨Z1261,Z4496,Z1261,Z1261⟩,⟨Z2004,Z5449,Z2004,Z2004⟩,⟨(R Z2970 u50 50),Z6722,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u74 Z605 74),Z3982,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1479,Z4690,Z1479,Z1479⟩,⟨(R u48 Z2243 48),Z5707,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3117,(R (R Z6894 u41 41) u105 105),Z3117,Z3117⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4156,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1630 32),Z4933,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2399,(R Z6057 u89 89),Z2399,Z2399⟩,⟨Z3333,(R (R Z7416 u41 41) u105 105),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3595,(R (R Z7605 u41 41) u105 105),(R (R Z191 u66 66) u67 67)⟩,⟨(R u118 Z1134 118),Z4362,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1873,Z5306,Z1873,Z1873⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6512 u89 89),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z377,Z3797,(R (R Z7779 u41 41) u105 105),Z377⟩,⟨(R u74 Z1349 74),Z4538,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2035 48),Z5525,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2999,Z6784,Z2999,Z2999⟩⟩,⟨⟨Z652,Z4026,Z652,Z652⟩,⟨(R (R Z1518 u85 85) u89 89),Z4730,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),Z5786,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3152 u117 117),(R (R (R Z6985 u41 41) u89 89) u105 105),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z936,Z4190,Z936,Z936⟩,⟨(R u96 Z1651 96),Z4984,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z6138,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3390,Z7452,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3645,(R Z7643 u85 85),(R (R Z270 u2 2) u5 5)⟩,⟨(R u119 Z1184 119),Z4416,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1929,Z5357,Z1929,Z1929⟩,⟨(R (R Z2862 u54 54) u55 55),(R (R Z6574 u41 41) u105 105),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨Z405,Z3850,Z405,Z405⟩,⟨Z1395,Z4582,Z1395,Z1395⟩,⟨(R u112 Z2073 112),Z5613,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3044,(R (R Z6811 u41 41) u105 105),Z3044,Z3044⟩⟩,⟨⟨(R Z697 u10 10),Z4062,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1556 96),Z4779,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2331,Z5867,Z2331,Z2331⟩,⟨(R u118 Z3202 118),Z7082,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z995,Z4236,Z995,Z995⟩,⟨Z1749,Z5068,Z1749,Z1749⟩,⟨(R u48 Z2469 48),Z6318,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3455,Z7491,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3680,(R (R (R Z7690 u41 41) u89 89) u105 105),(R Z299 u66 66)⟩,⟨(R u32 Z1221 32),Z4454,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u118 Z1962 118),Z5398,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u49 Z2902 49),(R (R Z6642 u41 41) u105 105),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3874,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1431 32),Z4642,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2183 u105 105),Z5657,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3088,(R (R Z6841 u41 41) u105 105),Z3088,Z3088⟩⟩,⟨⟨(R u75 Z762 75),Z4114,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1581 32),Z4907,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),Z5998,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3260,Z7136,Z3260,Z3260⟩⟩,⟨⟨Z1023,Z4276,Z1023,Z1023⟩,⟨Z1818,Z5177,Z1818,Z1818⟩,⟨(R u112 Z2487 112),Z6377,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,(R (R Z7524 u41 41) u105 105),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3557,(R (R (R Z7581 u41 41) u89 89) u105 105),Z160⟩,⟨(R (R Z1065 u5 5) u17 17),Z4330,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1858,Z5272,Z1858,Z1858⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R (R Z6465 u41 41) u85 85) u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z3761,Z7735,(R Z347 u67 67)⟩,⟨(R u9 Z1270 9),Z4508,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2014,Z5463,Z2014,Z2014⟩,⟨Z2976,Z6734,Z2976,Z2976⟩⟩,⟨⟨Z621,Z3996,Z621,Z621⟩,⟨Z1483,Z4702,Z1483,Z1483⟩,⟨(R u48 Z2253 48),Z5719,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3124,(R (R Z6939 u41 41) u105 105),Z3124,Z3124⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4164,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1637 32),Z4940,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2404 48),(R (R Z6074 u41 41) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,(R Z7424 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3616,(R (R Z7616 u41 41) u105 105),(R u65 Z227 65)⟩,⟨(R u118 Z1140 118),Z4382,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5312,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6532 u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z382,Z3826,(R (R Z7797 u41 41) u105 105),Z382⟩,⟨(R u74 Z1353 74),Z4550,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2044 48),Z5570,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3015,(R Z6794 u85 85),Z3015,Z3015⟩⟩,⟨⟨Z659,Z4034,Z659,Z659⟩,⟨(R u32 Z1522 32),Z4736,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,Z5816,Z2292,Z2292⟩,⟨(R Z3157 u117 117),(R (R Z7002 u41 41) u105 105),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4206,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5001,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z6148,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,(R (R Z7461 u41 41) u105 105),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z277,Z3656,(R (R (R Z7653 u41 41) u85 85) u105 105),Z277⟩,⟨(R u119 Z1194 119),Z4428,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1942,Z5374,Z1942,Z1942⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6600,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨(R u74 Z501 74),Z3858,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u75 Z1405 75),Z4602,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2136,Z5622,Z2136,Z2136⟩,⟨(R Z3050 u115 115),(R (R Z6818 u85 85) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z705,Z4070,Z705,Z705⟩,⟨(R u96 Z1560 96),Z4791,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,Z5872,Z2341,Z2341⟩,⟨Z3234,Z7089,Z3234,Z3234⟩⟩,⟨⟨Z1001,Z4248,Z1001,Z1001⟩,⟨(R (R Z1763 u66 66) u114 114),Z5107,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2474 112),(R (R Z6324 u41 41) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3462,(R Z7503 u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z310,Z3710,(R Z7697 u89 89),Z310⟩,⟨(R u96 Z1236 96),Z4464,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u118 Z1969 118),Z5411,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2921 113),(R (R Z6647 u41 41) u105 105),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,Z3878,Z565,Z565⟩,⟨(R u96 Z1445 96),Z4654,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2211 u11 11) u41 41),Z5667,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3099,(R (R Z6856 u41 41) u105 105),Z3099,Z3099⟩⟩,⟨⟨Z766,Z4126,Z766,Z766⟩,⟨(R u96 Z1601 96),Z4913,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),(R (R Z6004 u41 41) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7145 u41 41) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1028,Z4286,Z1028,Z1028⟩,⟨Z1822,Z5186,Z1822,Z1822⟩,⟨(R u113 Z2519 113),(R Z6402 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z7533,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3564,(R Z7587 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1096,Z4338,Z1096,Z1096⟩,⟨Z1864,Z5291,Z1864,Z1864⟩,⟨(R Z2680 u114 114),(R Z6470 u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z352 u67 67),Z3765,(R (R Z7751 u41 41) u105 105),(R Z352 u67 67)⟩,⟨Z1312,Z4516,Z1312,Z1312⟩,⟨(R u119 Z2019 119),Z5480,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2985,Z6738,Z2985,Z2985⟩⟩,⟨⟨Z628,Z4008,Z628,Z628⟩,⟨Z1489,Z4710,Z1489,Z1489⟩,⟨(R u48 Z2260 48),Z5738,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3132,Z6961,Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4172,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z4954,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z6096,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3359,(R Z7434 u89 89),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3620,(R (R Z7633 u85 85) u89 89),(R Z244 u85 85)⟩,⟨Z1149,Z4390,Z1149,Z1149⟩,⟨Z1906,Z5333,Z1906,Z1906⟩,⟨(R u119 Z2833 119),(R (R Z6543 u41 41) u105 105),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z389,Z3830,(R (R Z7820 u41 41) u105 105),Z389⟩,⟨Z1371,Z4560,Z1371,Z1371⟩,⟨(R u48 Z2050 48),Z5586,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3023 u51 51),Z6798,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z667 u73 73),Z4046,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1532 32),Z4741,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2309,Z5836,Z2309,Z2309⟩,⟨Z3181,(R (R Z7020 u41 41) u105 105),Z3181,Z3181⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4216,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5016,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2458 48),Z6298,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,(R (R Z7471 u41 41) u105 105),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z287,Z3663,(R (R (R Z7660 u41 41) u85 85) u105 105),Z287⟩,⟨(R u32 Z1206 32),Z4436,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1953 118),Z5383,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 Z2873 119),(R (R Z6604 u41 41) u105 105),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3862,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1414 32),Z4614,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2162 u10 10),Z5642,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3075,(R Z6823 u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u74 Z716 74),Z4082,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1573 32),Z4836,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,Z5954,Z2345,Z2345⟩,⟨Z3249,(R Z7109 u85 85),Z3249,Z3249⟩⟩,⟨⟨Z1014,Z4260,Z1014,Z1014⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5137,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6354 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,(R Z7513 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3719,(R Z7704 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),Z4474,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1978,Z5421,Z1978,Z1978⟩,⟨Z2946,Z6665,Z2946,Z2946⟩⟩,⟨⟨(R Z590 u11 11),Z3882,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1452 96),Z4666,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2224 75),Z5685,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3104,(R (R Z6867 u41 41) u105 105),Z3104,Z3104⟩⟩,⟨⟨Z770,Z4140,Z770,Z770⟩,⟨(R u96 Z1605 96),Z4922,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z6023,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7157 u41 41) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1034,Z4296,Z1034,Z1034⟩,⟨Z1843,Z5198,Z1843,Z1843⟩,⟨Z2645,Z6418,Z2645,Z2645⟩,⟨Z3517,(R (R Z7549 u41 41) u105 105),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3575,Z7596,Z187⟩,⟨Z1107,Z4350,Z1107,Z1107⟩,⟨Z1868,Z5302,Z1868,Z1868⟩,⟨(R u118 Z2774 118),(R Z6501 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z357,Z3773,Z7758,Z357⟩,⟨(R Z1330 u10 10),Z4526,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u119 Z2023 119),Z5494,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2994 u114 114),Z6742,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u9 Z637 9),Z4016,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4720,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z5749,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3138,(R Z6973 u85 85),Z3138,Z3138⟩⟩,⟨⟨(R Z931 u114 114),Z4182,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1647 96),Z4979,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),(R Z6122 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3380,(R Z7441 u89 89),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z263,Z3639,(R (R Z7637 u85 85) u89 89),Z263⟩,⟨Z1162,Z4404,Z1162,Z1162⟩,⟨(R Z1922 u117 117),Z5347,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6561,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z400,Z3843,(R (R Z7831 u41 41) u105 105),Z400⟩,⟨Z1382,Z4574,Z1382,Z1382⟩,⟨(R u112 Z2065 112),Z5598,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3035,Z6805,Z3035,Z3035⟩⟩,⟨⟨(R Z692 u10 10),Z4054,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1546 96),Z4773,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2318 u41 41),Z5859,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3190,(R Z7071 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z990,Z4226,Z990,Z990⟩,⟨Z1723,Z5058,Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z6312,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3439,Z7478,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3672,(R (R (R Z7672 u41 41) u85 85) u105 105),(R Z294 u66 66)⟩,⟨(R u32 Z1215 32),Z4444,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1957,Z5390,Z1957,Z1957⟩,⟨(R u118 Z2882 118),Z6622,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u75 Z545 75),Z3869,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1424 32),Z4630,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2179,Z5652,Z2179,Z2179⟩,⟨Z3081,(R (R (R Z6832 u41 41) u89 89) u105 105),Z3081,Z3081⟩⟩,⟨⟨(R Z747 u11 11),Z4098,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1577 32),Z4902,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),Z5973,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3253,(R (R (R Z7121 u41 41) u89 89) u105 105),Z3253,Z3253⟩⟩,⟨⟨Z1018,Z4268,Z1018,Z1018⟩,⟨(R Z1812 u115 115),Z5160,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2482 112),Z6366,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,(R Z7519 u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z330,Z3735,(R (R (R Z7712 u41 41) u89 89) u105 105),Z330⟩,⟨Z1255,Z4482,Z1255,Z1255⟩,⟨Z1992,Z5442,Z1992,Z1992⟩,⟨Z2962,Z6717,Z2962,Z2962⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3886,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1463,Z4678,Z1463,Z1463⟩,⟨(R u75 Z2234 75),Z5697,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3109,Z6873,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4148,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1624,Z4927,Z1624,Z1624⟩,⟨(R u112 Z2387 112),Z6046,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3322,(R (R Z7404 u41 41) u105 105),Z3322,Z3322⟩⟩,⟨⟨Z1038,Z4310,Z1038,Z1038⟩,⟨Z1848,Z5211,Z1848,Z1848⟩,⟨(R (R Z2649 u50 50) u51 51),Z6425,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3525,(R (R Z7567 u85 85) u89 89),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3540,(R Z7576 u85 85),Z141⟩,⟨Z1046,Z4322,Z1046,Z1046⟩,⟨Z1854,Z5253,Z1854,Z1854⟩,⟨Z2672,(R Z6458 u85 85),Z2672,Z2672⟩⟩,⟨⟨Z341,Z3758,(R Z7722 u89 89),Z341⟩,⟨(R u9 Z1264 9),Z4498,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u119 Z2006 119),Z5453,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2971 u50 50),(R (R Z6724 u41 41) u105 105),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u74 Z606 74),Z3986,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1480,Z4694,Z1480,Z1480⟩,⟨(R u48 Z2247 48),Z5711,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3119,Z6899,Z3119,Z3119⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4158,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1631 32),Z4935,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2401,(R Z6059 u89 89),Z2401,Z2401⟩,⟨Z3335,Z7421,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3613,Z7609,(R Z193 u66 66)⟩,⟨(R u118 Z1137 118),Z4366,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1874,Z5308,Z1874,Z1874⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6522 u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z378,Z3799,(R (R Z7780 u41 41) u105 105),Z378⟩,⟨(R u74 Z1350 74),Z4542,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2038 48),Z5551,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3005,(R (R Z6786 u41 41) u105 105),Z3005,Z3005⟩⟩,⟨⟨Z653,Z4028,Z653,Z653⟩,⟨Z1519,Z4732,Z1519,Z1519⟩,⟨(R u112 Z2285 112),Z5787,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3153 u117 117),(R Z6991 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z941,Z4194,Z941,Z941⟩,⟨(R u96 Z1652 96),Z4985,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R (R Z6142 u41 41) u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,(R (R Z7454 u41 41) u105 105),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3647,(R (R (R Z7645 u41 41) u85 85) u105 105),(R (R Z272 u2 2) u5 5)⟩,⟨Z1191,Z4418,Z1191,Z1191⟩,⟨Z1931,Z5361,Z1931,Z1931⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z6576 u41 41) u105 105),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3852,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u75 Z1396 75),Z4584,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2074 112),Z5614,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3046 u115 115),Z6812,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u74 Z702 74),Z4064,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1557 96),Z4782,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2335,Z5868,Z2335,Z2335⟩,⟨Z3207,(R Z7083 u85 85),Z3207,Z3207⟩⟩,⟨⟨Z996,Z4238,Z996,Z996⟩,⟨(R Z1759 u114 114),Z5071,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2471 48),(R (R Z6321 u41 41) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3456,Z7493,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z300,Z3682,(R Z7691 u89 89),Z300⟩,⟨(R u96 Z1229 96),Z4456,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u118 Z1966 118),Z5402,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u49 Z2904 49),(R (R Z6644 u41 41) u105 105),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3875,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1432 32),Z4644,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,Z5658,Z2189,Z2189⟩,⟨Z3092,Z6842,Z3092,Z3092⟩⟩,⟨⟨(R u75 Z763 75),Z4116,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1582 32),Z4910,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R (R Z6001 u41 41) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,(R (R Z7138 u41 41) u105 105),Z3264,Z3264⟩⟩,⟨⟨Z1024,Z4278,Z1024,Z1024⟩,⟨Z1819,Z5183,Z1819,Z1819⟩,⟨(R u49 Z2499 49),Z6380,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3501,Z7525,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3560,(R Z7582 u89 89),Z161⟩,⟨(R (R Z1067 u5 5) u17 17),Z4332,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1859,Z5277,Z1859,Z1859⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z6466 u41 41) u85 85) u105 105),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3762,(R (R Z7741 u41 41) u105 105),(R Z348 u67 67)⟩,⟨(R u9 Z1273 9),Z4510,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u119 Z2015 119),Z5467,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2978,Z6735,Z2978,Z2978⟩⟩,⟨⟨Z622,Z3998,Z622,Z622⟩,⟨Z1484,Z4704,Z1484,Z1484⟩,⟨(R u48 Z2254 48),Z5720,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3125,Z6945,Z3125,Z3125⟩⟩,⟨⟨Z883,Z4166,Z883,Z883⟩,⟨(R u32 Z1638 32),Z4944,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2405 48),(R (R Z6076 u41 41) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,(R Z7425 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3617,(R (R Z7617 u41 41) u105 105),(R u65 Z231 65)⟩,⟨(R u118 Z1141 118),Z4384,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5321,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 Z2821 119),Z6533,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z383,Z3827,(R (R Z7800 u41 41) u105 105),Z383⟩,⟨(R Z1355 u89 89),Z4554,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2045 48),Z5571,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,(R Z6795 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z660,Z4038,Z660,Z660⟩,⟨(R u32 Z1523 32),Z4737,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨Z3158,(R (R Z7009 u41 41) u105 105),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4210,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5006,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),Z6160,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,Z7466,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z281,Z3658,(R Z7654 u85 85),Z281⟩,⟨(R Z1195 u85 85),Z4430,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1948 u54 54),Z5376,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R (R Z6601 u41 41) u105 105),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u74 Z504 74),Z3859,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u75 Z1406 75),Z4604,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2150,Z5624,Z2150,Z2150⟩,⟨(R Z3051 u115 115),(R Z6819 u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z706,Z4074,Z706,Z706⟩,⟨(R u96 Z1561 96),Z4818,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2342 u105 105),Z5879,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R Z3235 u55 55),(R (R Z7100 u41 41) u105 105),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1005,Z4250,Z1005,Z1005⟩,⟨Z1765,Z5108,Z1765,Z1765⟩,⟨(R u112 Z2475 112),Z6348,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3463,(R (R (R Z7505 u41 41) u85 85) u105 105),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z320,Z3715,(R (R (R Z7698 u41 41) u89 89) u105 105),Z320⟩,⟨(R u96 Z1238 96),Z4466,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u118 Z1970 118),Z5414,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2924 113),(R (R Z6648 u41 41) u105 105),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3879,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1446 96),Z4656,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2212 u11 11) u41 41),Z5671,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3100,Z6857,Z3100,Z3100⟩⟩,⟨⟨(R u75 Z767 75),Z4130,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1602 96),Z4915,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z6005,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7152 u41 41) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1029,Z4288,Z1029,Z1029⟩,⟨Z1828,Z5189,Z1828,Z1828⟩,⟨(R u113 Z2520 113),(R Z6404 u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3510,(R (R Z7539 u41 41) u105 105),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3566,(R (R Z7590 u41 41) u105 105),Z184⟩,⟨Z1100,Z4342,Z1100,Z1100⟩,⟨Z1865,Z5293,Z1865,Z1865⟩,⟨(R u49 Z2698 49),(R Z6472 u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z353,Z3767,(R (R Z7752 u41 41) u105 105),Z353⟩,⟨Z1314,Z4518,Z1314,Z1314⟩,⟨(R u119 Z2020 119),Z5488,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2988,Z6739,Z2988,Z2988⟩⟩,⟨⟨(R u9 Z630 9),Z4010,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1490,Z4714,Z1490,Z1490⟩,⟨(R u48 Z2261 48),Z5744,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3134,(R (R Z6964 u41 41) u105 105),Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4174,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z4959,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z6110,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3372,(R Z7435 u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z247,Z3632,(R (R Z7634 u85 85) u89 89),Z247⟩,⟨Z1154,Z4394,Z1154,Z1154⟩,⟨Z1912,Z5338,Z1912,Z1912⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R (R Z6544 u41 41) u105 105),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z391,Z3831,(R (R Z7821 u41 41) u105 105),Z391⟩,⟨Z1373,Z4562,Z1373,Z1373⟩,⟨(R u112 Z2058 112),Z5587,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3025 u51 51),(R (R Z6799 u41 41) u105 105),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R Z669 u73 73),Z4048,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1533 32),Z4760,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,Z5837,Z2310,Z2310⟩,⟨(R Z3182 u54 54),(R (R Z7021 u41 41) u105 105),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4218,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5053,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2459 48),(R Z6304 u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3434,(R (R Z7472 u41 41) u105 105),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z288,Z3665,(R (R (R Z7667 u41 41) u85 85) u105 105),Z288⟩,⟨(R u32 Z1209 32),Z4438,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1954,Z5384,Z1954,Z1954⟩,⟨(R u119 Z2876 119),Z6606,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3863,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1418 32),Z4616,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2176,Z5646,Z2176,Z2176⟩,⟨Z3077,(R Z6828 u85 85),Z3077,Z3077⟩⟩,⟨⟨Z721,Z4086,Z721,Z721⟩,⟨(R u32 Z1574 32),Z4848,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2346 u105 105),Z5955,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3250,(R (R (R Z7111 u41 41) u85 85) u105 105),Z3250,Z3250⟩⟩,⟨⟨Z1015,Z4262,Z1015,Z1015⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5143,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6357 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3488,(R Z7514 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3721,(R (R (R Z7705 u41 41) u89 89) u105 105),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z4476,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1984,Z5433,Z1984,Z1984⟩,⟨Z2956,Z6672,Z2956,Z2956⟩⟩,⟨⟨(R Z591 u10 10),Z3883,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1456 96),Z4668,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2225 75),Z5686,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3105,(R (R Z6868 u41 41) u105 105),Z3105,Z3105⟩⟩,⟨⟨Z774,Z4142,Z774,Z774⟩,⟨(R u96 Z1606 96),Z4923,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z6024,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7161,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1035,Z4298,Z1035,Z1035⟩,⟨Z1845,Z5201,Z1845,Z1845⟩,⟨Z2646,(R (R Z6421 u41 41) u105 105),Z2646,Z2646⟩,⟨Z3519,(R (R Z7550 u41 41) u105 105),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3579,(R (R Z7598 u41 41) u105 105),(R (R Z188 u66 66) u67 67)⟩,⟨Z1112,Z4352,Z1112,Z1112⟩,⟨Z1869,Z5303,Z1869,Z1869⟩,⟨(R u118 Z2775 118),(R Z6502 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z359,Z3774,(R (R Z7769 u41 41) u105 105),Z359⟩,⟨(R Z1333 u10 10),Z4530,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2025,Z5505,Z2025,Z2025⟩,⟨(R Z2996 u114 114),Z6745,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z646,Z4018,Z646,Z646⟩,⟨(R (R Z1514 u85 85) u89 89),Z4722,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z5752,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,(R (R (R Z6975 u41 41) u85 85) u105 105),Z3141,Z3141⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4184,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1648 96),Z4980,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R Z6126 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3384,(R Z7442 u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z267,Z3641,(R (R Z7640 u85 85) u89 89),Z267⟩,⟨(R Z1173 u55 55),Z4406,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R Z1923 u117 117),Z5351,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6568,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z401,Z3847,(R (R Z7832 u41 41) u105 105),Z401⟩,⟨(R Z1383 u11 11),Z4576,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u112 Z2067 112),Z5602,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3037,(R Z6807 u89 89),Z3037,Z3037⟩⟩,⟨⟨(R Z693 u10 10),Z4056,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1547 96),Z4775,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2319,Z5861,Z2319,Z2319⟩,⟨Z3191,(R (R Z7075 u41 41) u105 105),Z3191,Z3191⟩⟩,⟨⟨Z991,Z4228,Z991,Z991⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5059,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2464 48),Z6314,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3451,Z7487,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3674,(R Z7676 u85 85),(R Z295 u66 66)⟩,⟨(R u32 Z1216 32),Z4446,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u118 Z1958 118),Z5395,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2893,Z6625,Z2893,Z2893⟩⟩,⟨⟨(R u75 Z548 75),Z3870,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1425 32),Z4632,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2180 74),Z5653,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3082,(R Z6833 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z748,Z4102,Z748,Z748⟩,⟨(R u32 Z1578 32),Z4903,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z5977,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u119 Z3254 119),(R Z7125 u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z1019,Z4270,Z1019,Z1019⟩,⟨(R (R Z1814 u67 67) u115 115),Z5163,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2483 112),Z6370,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,(R Z7520 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z334,Z3737,(R (R (R Z7715 u41 41) u89 89) u105 105),Z334⟩,⟨(R u9 Z1257 9),Z4486,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z1995,Z5444,Z1995,Z1995⟩,⟨Z2965,Z6718,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z599 75),Z3974,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨Z1466,Z4682,Z1466,Z1466⟩,⟨(R u75 Z2235 75),Z5701,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3113,Z6887,Z3113,Z3113⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4150,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1627 32),Z4928,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),Z6048,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,Z7410,Z3326,Z3326⟩⟩,⟨⟨Z1039,Z4314,Z1039,Z1039⟩,⟨Z1850,Z5217,Z1850,Z1850⟩,⟨(R (R Z2650 u50 50) u51 51),Z6440,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3527,(R Z7568 u85 85),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41673 ok41673)
