import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25455 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 7379517368183718068248) (lf 1138821) (lf 1138821)) (node (lf 163830319906859) (lf 909818394999078950) (lf 163830319906859) (lf 163830319906859)) (node (lf 122609439662223) (lf 747675611388231694) (lf 122609439662223) (lf 122609439662223)) (node (lf 3187075) (lf 1044926380800540710) (lf 3187075) (lf 3187075))) (node (node (lf 43432789811215) (lf 8043537107742221467678) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987297813) (lf 137449758998646) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384921) (lf 765693308432629780) (lf 14564384921) (lf 14564384921)) (node (lf 3359023) (lf 107760059318340) (lf 3359023) (lf 3359023))) (node (node (lf 117658348617879) (lf 981886981670387770) (lf 117658348617879) (lf 117658348617879)) (node (lf 12684992669) (lf 9224281838754483224584) (lf 12684992669) (lf 12684992669)) (node (lf 1827033) (lf 891795197376643094) (lf 1827033) (lf 1827033)) (node (lf 3424633) (lf 137447141720180) (lf 3424633) (lf 3424633))) (node (node (lf 122606218043535) (lf 88520216444942) (lf 122606218043535) (lf 122606218043535)) (node (lf 48933166964805) (lf 945864778902454284) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438094895) (lf 84670315135002) (lf 69826438094895) (lf 69826438094895)) (lf 7600770206279531741200))) (node (node (node (lf 319503) (lf 7526983236581629083676) (lf 319503) (lf 319503)) (node (lf 59926403964965) (lf 1062942977795899425) (lf 59926403964965) (lf 59926403964965)) (node (lf 981902380739748034) (lf 7748524301755060109326) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 3457297) (lf 882798993372381226) (lf 3457297) (lf 3457297))) (node (node (lf 927837190414786698) (lf 7527091324072197799966) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819292311) (lf 7748299118475156291592) (lf 12819292311) (lf 12819292311)) (node (lf 121510733439131) (lf 945837293527777300) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195205) (lf 1044943973120802886) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 891787501667663880) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 693632409685573644) (lf 516153) (lf 516153)) (node (lf 15906676933) (lf 8781695096670051434518) (lf 15906676933) (lf 15906676933)) (lf 3506559)) (node (node (lf 29140078370853) (lf 738672804677034006) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595131529) (lf 1126015363751493644) (lf 128106595131529) (lf 128106595131529)) (node (lf 974965) (lf 765702104525652004) (lf 974965) (lf 974965)) (lf 774698309201002512))) (node (node (node (lf 92918464454789) (lf 7527046286976412385308) (lf 92918464454789) (lf 92918464454789)) (node (lf 25841409253391) (lf 1126007669787672644) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 1071934784425279502) (lf 121510330785941) (lf 121510330785941)) (node (lf 3244315) (lf 8707809052178392956970) (lf 3244315) (lf 3244315))) (node (node (lf 29139004497941) (lf 9150566932148176764958) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 693629117324804104) (lf 12416524441) (lf 12416524441)) (node (lf 6241869853) (lf 8560027923010472411158) (lf 6241869853) (lf 6241869853)) (node (lf 3440975) (lf 1044946172009840714) (lf 3440975) (lf 3440975))) (node (node (lf 120407194820747) (lf 91262015512588) (lf 120407194820747) (lf 120407194820747)) (node (lf 1614019) (lf 945838390622994444) (lf 1614019) (lf 1614019)) (node (lf 15638257865) (lf 7231871359099246788634) (lf 15638257865) (lf 15638257865)) (lf 5829855753602429288464)) (node (node (lf 1324087980348211239) (lf 765696601867165722) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8634004080183119200394) (lf 6124994650483552600078) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528440393833) (lf 1062939679798427684) (lf 66528440393833) (lf 66528440393833)) (lf 6346382606463792283672))) (node (node (node (lf 11476885643) (lf 837755300919853084) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260774) (lf 111058459639841) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441649815) (lf 8559982885914686996500) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309861) (lf 9224263857341322543172) (lf 3309861) (lf 3309861))) (node (node (lf 954848893111279748) (lf 918828890305691692) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16845856923) (lf 765686711362863112) (lf 16845856923) (lf 16845856923)) (node (lf 14967070935) (lf 765694407810039830) (lf 14967070935) (lf 14967070935)) (node (lf 3539297) (lf 1062964968700084306) (lf 3539297) (lf 3539297))) (node (node (lf 121506572230805) (lf 137447141023756) (lf 121506572230805) (lf 121506572230805)) (node (lf 8412670172895966150788) (lf 90167738400780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943787) (lf 891797396399898650) (lf 16040943787) (lf 16040943787)) (lf 6346382602065745772560)) (node (node (lf 101716168335525) (lf 765702107411333156) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062970472097464516) (lf 8781343811501069385742) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846241978) (lf 7453367402570055188518) (lf 16846241978) (lf 16846241978)) (lf 6641539518842936737816)))) (node (node (node (node (lf 10000343173) (lf 7822320290746845429784) (lf 10000343173) (lf 10000343173)) (node (lf 96218878664843) (lf 1071947981584711718) (lf 96218878664843) (lf 96218878664843)) (node (lf 1071970524325265550) (lf 7748398200965493506062) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 3482023) (lf 9224434977634488516646) (lf 3482023) (lf 3482023))) (node (node (lf 43433863667727) (lf 7527046288075924013086) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622741) (lf 945830694041518088) (lf 12416622741) (lf 12416622741)) (node (lf 14564270233) (lf 7453376399873705295892) (lf 14564270233) (lf 14564270233)) (node (lf 3359035) (lf 8560199086184591867974) (lf 3359035) (lf 3359035))) (node (node (lf 13745439023113) (lf 93469293944874) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341791) (lf 945830696323792904) (lf 4228341791) (lf 4228341791)) (node (lf 1777825) (lf 8560199059796312801302) (lf 1777825) (lf 1777825)) (lf 3219847)) (node (node (lf 8191210140627843104910) (lf 747686058761961492) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 108859570569228) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943791) (lf 7231871364596804927524) (lf 16040943791) (lf 16040943791)) (lf 711647914283483152))) (node (node (node (lf 581671) (lf 8043492070646436053020) (lf 581671) (lf 581671)) (node (lf 90673421238059478307651596) (lf 93469293854762) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 909805197839646734) (lf 1744981) (lf 1744981)) (node (lf 3195157) (lf 8707755008982864412714) (lf 3195157) (lf 3195157))) (node (node (lf 9346855575561) (lf 7600896314765679738910) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655833) (lf 7231799291609604079624) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356819) (lf 81371780251668) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211591) (lf 1071965570885075014) (lf 3211591) (lf 3211591))) (node (node (lf 50031738740763) (lf 1062938031873163272) (lf 50031738740763) (lf 50031738740763)) (node (lf 499745) (lf 882783596853706764) (lf 499745) (lf 499745)) (node (lf 16040927463) (lf 1062931983217033238) (lf 16040927463) (lf 16040927463)) (lf 878288798419763216)) (node (node (lf 99517413531813) (lf 765700457405693974) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874296242312) (lf 129750291808268) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974931) (lf 8707755005684329529380) (lf 974931) (lf 974931)) (lf 8043564121643404345360))) (node (node (node (lf 92919001391241) (lf 6862972507520915324956) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026049777679) (lf 1044943976006484038) (lf 61026049777679) (lf 61026049777679)) (node (lf 990910679573217476) (lf 6124994653782087483412) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3375389) (lf 8707908131370195288106) (lf 3375389) (lf 3375389))) (node (node (lf 1243022086335823893) (lf 7527046293573482151976) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 11585104751533025091610) (lf 738665113598590984) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369885) (lf 9224110709665224228886) (lf 8389369885) (lf 8389369885)) (node (lf 3539285) (lf 1062960570653573194) (lf 3539285) (lf 3539285))) (node (node (lf 981871590655615114) (lf 107756703195148) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 82471156891660) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 747682208323780634) (lf 15638241449) (lf 15638241449)) (lf 6641512492847125954576)) (node (node (lf 100067236446375) (lf 909811792090505242) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551710789) (lf 7453160223793056235534) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904768684216) (lf 9224443983734231646244) (lf 136904768684216) (lf 136904768684216)) (lf 7379400274593406222360))) (node (node (node (lf 24740957921293) (lf 9150485866255372320796) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719405) (lf 1126010968322555978) (lf 3288719405) (lf 3288719405)) (node (lf 122609976533143) (lf 6272640663966070390804) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227943) (lf 909834884653596740) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 7896134300734210031662) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 882780301674709000) (lf 4094124061) (lf 4094124061)) (node (lf 14967038111) (lf 7453367393773962166294) (lf 14967038111) (lf 14967038111)) (node (lf 3178861) (lf 1126015363751772242) (lf 3178861) (lf 3178861))) (node (node (lf 990879889489084564) (lf 725164211931660302) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1468220762757857351) (lf 1062940778772611084) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9224444023324234301610) (lf 909811795043631130) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 7600761199080276983824)) (node (node (lf 128105521160359) (lf 891802896977936420) (lf 128105521160359) (lf 128105521160359)) (node (lf 129757137707204) (lf 6272631653468280750094) (lf 129757137707204) (lf 129757137707204)) (node (lf 68727732084845) (lf 882796794349125670) (lf 68727732084845) (lf 68727732084845)) (lf 7600770210677578252312)))) (node (node (node (node (lf 13221666949) (lf 8043699234030272217112) (lf 13221666949) (lf 13221666949)) (node (lf 837765199746654346) (lf 1125991177113255974) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465169) (lf 765690009763528718) (lf 5436465169) (lf 5436465169)) (node (lf 3178765) (lf 1125991174495977510) (lf 3178765) (lf 3178765))) (node (node (lf 96217938927759) (lf 8043555122140730982430) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 5534662808028219293704) (lf 101716973625493) (lf 101716973625493)) (node (lf 67626072694859) (lf 891794097865015316) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375425) (lf 909835984299442246) (lf 3375425) (lf 3375425))) (node (node (lf 84628054252200188107210760) (lf 725157614459142152) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 1044909888260341768) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 909809596020375574) (lf 1876163) (lf 1876163)) (lf 3441021)) (node (node (lf 270365) (lf 891794094777704468) (lf 270365) (lf 270365)) (node (lf 99135754527527676485861384) (lf 1071967769371164684) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131407411798191) (lf 8707610890496253411364) (lf 131407411798191) (lf 131407411798191)) (lf 8043537100045640073232))) (node (node (node (lf 4899086345) (lf 6862945485923151052828) (lf 4899086345) (lf 4899086345)) (node (lf 130304812884139) (lf 909834887673495620) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327403610181) (lf 8707809036785230168078) (lf 64327403610181) (lf 64327403610181)) (node (lf 3326229) (lf 9224263843047671382058) (lf 3326229) (lf 3326229))) (node (node (lf 26939175837705) (lf 837756400431480862) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639513) (lf 8559964864919107715080) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 7748326147769501958166) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162443) (lf 1126008766682021958) (lf 3162443) (lf 3162443))) (node (node (lf 1270064576834273307) (lf 1125988426656464904) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 96718788214909369626001440) (lf 78073244532748) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16040911015) (lf 1071939182606008342) (lf 16040911015) (lf 16040911015)) (lf 954870333855924252)) (node (node (lf 125906229502117) (lf 909815645481811990) (lf 125906229502117) (lf 125906229502117)) (node (lf 181425459003467) (lf 137447141703692) (lf 181425459003467) (lf 181425459003467)) (node (lf 8389566517) (lf 909817292467552292) (lf 8389566517) (lf 8389566517)) (lf 7527172381168909221904))) (node (node (node (lf 756688309946753156) (lf 6862999529118679597084) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 96218744414351) (lf 108862456643654) (lf 96218744414351) (lf 96218744414351)) (node (lf 990909030104334484) (lf 7453160227091591118868) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3490077) (lf 93466408157226) (lf 3490077) (lf 3490077))) (node (node (lf 117108525703317) (lf 783720901484331052) (lf 117108525703317) (lf 117108525703317)) (node (lf 16845873339) (lf 747672312719130632) (lf 16845873339) (lf 16845873339)) (node (lf 14832804045) (lf 747680009434742806) (lf 14832804045) (lf 14832804045)) (node (lf 3539291) (lf 1126010965705261130) (lf 3539291) (lf 3539291))) (node (node (lf 1286173) (lf 111061479538700) (lf 1286173) (lf 1286173)) (node (lf 178126521434181) (lf 945840589646282764) (lf 178126521434181) (lf 178126521434181)) (node (lf 15638012073) (lf 765696606833295386) (lf 15638012073) (lf 15638012073)) (lf 7600743184681767469072)) (node (node (lf 1384489) (lf 1062938033081122842) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 675618017350172686) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827377979483) (lf 7231889380094826070054) (lf 69827377979483) (lf 69827377979483)) (lf 7895909108658213191704))) (node (node (node (lf 1206988891270283277) (lf 8043708243428550230044) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288670225) (lf 1126015366369067090) (lf 3288670225) (lf 3288670225)) (node (lf 999917878962077846) (lf 747678909788897300) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3162411) (lf 8781596042767016542276) (lf 3162411) (lf 3162411))) (node (node (lf 3691192343) (lf 7822320306140008218676) (lf 3691192343) (lf 3691192343)) (node (lf 4094009373) (lf 8781541966586139164680) (lf 4094009373) (lf 4094009373)) (node (lf 778273) (lf 882787998121885718) (lf 778273) (lf 778273)) (node (lf 3342701) (lf 9224435013918372233320) (lf 3342701) (lf 3342701))) (node (node (lf 17044242358287) (lf 765690004797399054) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023109831) (lf 891806189405683724) (lf 127008023109831) (lf 127008023109831)) (node (lf 200118431744044) (lf 945840591928442906) (lf 200118431744044) (lf 200118431744044)) (lf 702640715162943504)) (node (node (lf 828755251310133384) (lf 1044925284308811812) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197556239) (lf 8781388847497343172622) (lf 61028197556239) (lf 61028197556239)) (node (lf 114852675792889672121417788) (lf 891803993603883046) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9150296712871999160344)))) (node (node (node (node (lf 188425) (lf 6420178592157042720796) (lf 188425) (lf 188425)) (node (lf 1053944579064422538) (lf 909820588183601185) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033618231379) (lf 8560172033800502018062) (lf 50033618231379) (lf 50033618231379)) (node (lf 3293453) (lf 8560172049193664806954) (lf 3293453) (lf 3293453))) (node (node (lf 113810124955787) (lf 7822203200455068467230) (lf 113810124955787) (lf 113810124955787)) (node (lf 65424633159703) (lf 7305550239107557474312) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 8560235087493820203028) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3506497) (lf 8781596043866528170054) (lf 3506497) (lf 3506497))) (node (node (lf 101715094446217) (lf 765700456466169864) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292335) (lf 74774710485000) (lf 12819292335) (lf 12819292335)) (node (lf 128658297356482) (lf 8781596017478249103382) (lf 128658297356482) (lf 128658297356482)) (lf 3359103)) (node (node (lf 1319069) (lf 945837291111456788) (lf 1319069) (lf 1319069)) (node (lf 128107668906183) (lf 1062964968028782604) (lf 128107668906183) (lf 128107668906183)) (node (lf 15973843176) (lf 7231889378995314442276) (lf 15973843176) (lf 15973843176)) (lf 7527046280379342618640))) (node (node (node (lf 40133852274697) (lf 756690507761254428) (lf 40133852274697) (lf 40133852274697)) (node (lf 129754989961386) (lf 1062957275004371012) (lf 129754989961386) (lf 129754989961386)) (node (lf 102762974726248130400518164) (lf 9224317870850037137422) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3490073) (lf 8781559999676346351658) (lf 3490073) (lf 3490073))) (node (node (lf 82209907429036952849055752) (lf 7600977379558972555294) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 675614718815289352) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 6125057705276382412822) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293515) (lf 945866980207509578) (lf 3293515) (lf 3293515))) (node (node (lf 102814874558603) (lf 88520752545804) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548473) (lf 738672804676943884) (lf 1548473) (lf 1548473)) (node (lf 66527500509225) (lf 7748371185964799000602) (lf 66527500509225) (lf 66527500509225)) (lf 918841536971112478)) (node (node (lf 1026919682362613892) (lf 88520753315862) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 120410282221707) (lf 7748299121773691174926) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528305913909) (lf 945846089486581796) (lf 66528305913909) (lf 66528305913909)) (lf 8043708236831480463376))) (node (node (node (lf 900812294652559497) (lf 7527109337371195686940) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 131403384971407) (lf 945866983227408458) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003799) (lf 675621315750838292) (lf 65426781003799) (lf 65426781003799)) (node (lf 3178789) (lf 7748524331441874059332) (lf 3178789) (lf 3178789))) (node (node (lf 99516339626117) (lf 7527172396562072010796) (lf 99516339626117) (lf 99516339626117)) (node (lf 16845889723) (lf 7748398197666958622728) (lf 16845889723) (lf 16845889723)) (node (lf 8523604059) (lf 7453250300183650320406) (lf 8523604059) (lf 8523604059)) (node (lf 3440993) (lf 1044950570056351826) (lf 3440993) (lf 3440993))) (node (node (lf 85835946946058649289785356) (lf 130852689133580) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8412670172896167502018) (lf 765702099425329164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906726091) (lf 882790197145141274) (lf 15906726091) (lf 15906726091)) (lf 9150269686876188377104)) (node (node (lf 31338833158153) (lf 84671053348890) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793849541) (lf 7231817309306648477710) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523833403) (lf 765703203903062054) (lf 8523833403) (lf 8523833403)) (lf 702645113209454616))) (node (node (node (lf 1171471) (lf 981870488995971100) (lf 1171471) (lf 1171471)) (node (lf 1523892) (lf 1126029660020228204) (lf 1523892) (lf 1523892)) (node (lf 8120901657) (lf 7305676346494193844244) (lf 8120901657) (lf 8120901657)) (node (lf 3326251) (lf 1044942873474957380) (lf 3326251) (lf 3326251))) (node (node (lf 100615985504407) (lf 8043699252721969889338) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107373) (lf 7748542312855034740744) (lf 12685107373) (lf 12685107373)) (node (lf 1056849) (lf 7748524306153106620438) (lf 1056849) (lf 1056849)) (node (lf 3342703) (lf 129750291873900) (lf 3342703) (lf 3342703))) (node (node (lf 52231030431771) (lf 909815644944941070) (lf 52231030431771) (lf 52231030431771)) (node (lf 1035945575462789314) (lf 93466273333260) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676909) (lf 1062934182240288794) (lf 15906676909) (lf 15906676909)) (lf 6641539514444890226704)) (node (node (lf 1044936279962452104) (lf 90170758971428) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122609439695047) (lf 7231871352502177021966) (lf 122609439695047) (lf 122609439695047)) (node (lf 115457138711701987074490430) (lf 9224281855247157641254) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 7379454317788934766616))))) (node (node (node (node (node (lf 1597573) (lf 7527091320773662916632) (lf 1597573) (lf 1597573)) (node (lf 163831125213227) (lf 945847192018108454) (lf 163831125213227) (lf 163831125213227)) (node (lf 131405532684431) (lf 7231889366900686536718) (lf 131405532684431) (lf 131405532684431)) (node (lf 3252619) (lf 1044926380934758438) (lf 3252619) (lf 3252619))) (node (node (lf 43433863553039) (lf 6420241643651337650206) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950966136852) (lf 675614712372756488) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14564368585) (lf 7305793440084505690132) (lf 14564368585) (lf 14564368585)) (node (lf 3457327) (lf 1126007667170377796) (lf 3457327) (lf 3457327))) (node (node (lf 117659959230615) (lf 981886981804605498) (lf 117659959230615) (lf 117659959230615)) (node (lf 851282596235411612) (lf 8560235080896750436360) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1826977) (lf 891795197510860822) (lf 1826977) (lf 1826977)) (lf 3449251)) (node (node (lf 7010483411371519295630) (lf 88520216461326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57729259987013) (lf 1062958370958917644) (lf 57729259987013) (lf 57729259987013)) (node (lf 201219084509262) (lf 1125984577426194458) (lf 201219084509262) (lf 201219084509262)) (lf 7822131135164449013776))) (node (node (node (lf 581647) (lf 7600770212876601507868) (lf 581647) (lf 581647)) (node (lf 59926403964941) (lf 1071950180607967274) (lf 59926403964941) (lf 59926403964941)) (node (lf 117661972979906) (lf 891790799330131982) (lf 117661972979906) (lf 117661972979906)) (node (lf 3490065) (lf 7453376411968333201450) (lf 3490065) (lf 3490065))) (node (node (lf 927837191354318991) (lf 8043600158137004769310) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12282290327) (lf 6051207670890045292552) (lf 12282290327) (lf 12282290327)) (node (lf 138003542139083) (lf 1044916485195890708) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227973) (lf 1062958371496099910) (lf 3227973) (lf 3227973))) (node (node (lf 32437673631771) (lf 909815644542287880) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 738668406630367244) (lf 516145) (lf 516145)) (node (lf 15906676901) (lf 1044917584707518486) (lf 15906676901) (lf 15906676901)) (lf 3539327)) (node (node (lf 160531650773029) (lf 738678859641421846) (lf 160531650773029) (lf 160531650773029)) (node (lf 1044953874296258756) (lf 127551134302220) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1007733) (lf 882795694703280164) (lf 1007733) (lf 1007733)) (lf 7379481334988652527632))) (node (node (node (lf 110510650499205) (lf 8043555121041219354652) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049810471) (lf 909835981346619425) (lf 61026049810471) (lf 61026049810471)) (node (lf 117112149942421) (lf 78073245368334) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277083) (lf 8781596028473365381162) (lf 3277083) (lf 3277083))) (node (node (lf 46731190542357) (lf 981871588507598878) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 6125057697579801018376) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 8707601875600417259542) (lf 8389369941) (lf 8389369941)) (node (lf 3490127) (lf 1044946172144058442) (lf 3490127) (lf 3490127))) (node (node (lf 120409073901723) (lf 91270269943820) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630403) (lf 1044917583901540364) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 7305658335394219212826) (lf 15638257833) (lf 15638257833)) (lf 6198790635077291409424)) (node (node (lf 100617059377319) (lf 765700457674129434) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058123378647646346) (lf 6272568603073497448462) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 113643749955257345633878072) (lf 1062939679932645412) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6420169582758764707864))) (node (node (node (lf 13624369291) (lf 837755301054070812) (lf 13624369291) (lf 13624369291)) (node (lf 1071952929991475342) (lf 111061479882826) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122609976631495) (lf 8781343814799604269076) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326245) (lf 7748542345840383574084) (lf 3326245) (lf 3326245))) (node (node (lf 954862087519273109) (lf 8043618181331607306286) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 138001260044443) (lf 7305793433487435923464) (lf 138001260044443) (lf 138001260044443)) (node (lf 14967070927) (lf 765694407944257558) (lf 14967070927) (lf 14967070927)) (node (lf 3211625) (lf 1071972167820623954) (lf 3211625) (lf 3211625))) (node (node (lf 121508719730843) (lf 137449758998540) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630279) (lf 90167872618508) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 891797396534116378) (lf 16846250187) (lf 16846250187)) (lf 6420169578360718196752)) (node (node (lf 92919941079177) (lf 882795691481792545) (lf 92919941079177) (lf 92919941079177)) (node (lf 120960038027460) (lf 693632415725469710) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846110906) (lf 7748515307749944885286) (lf 16846110906) (lf 16846110906)) (lf 6862900447727854010392)))) (node (node (node (node (lf 11074084997) (lf 7896107267041817853976) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 91267250044961) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071978770998050958) (lf 8560054940210190172174) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 3514795) (lf 1071947978564812838) (lf 3514795) (lf 3514795))) (node (node (lf 87420906365067) (lf 7600833264370896437278) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685058213) (lf 1062924286097981448) (lf 12685058213) (lf 12685058213)) (node (lf 16711884953) (lf 7748524305053594992660) (lf 16711884953) (lf 16711884953)) (node (lf 3506491) (lf 8707773038774536716358) (lf 3506491) (lf 3506491))) (node (node (lf 31337759285257) (lf 74769005379592) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341883) (lf 945830696458010632) (lf 8523341883) (lf 8523341883)) (node (lf 122060556402848) (lf 8707773012386257649686) (lf 122060556402848) (lf 122060556402848)) (lf 3375485)) (node (node (lf 8191210140627843072142) (lf 765693303332282388) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57730333745221) (lf 1126008766681628684) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911055) (lf 7305658340891777351716) (lf 16040911055) (lf 16040911055)) (lf 6346436645261274316816))) (node (node (node (lf 9666409167489918418952) (lf 9150296715071022415900) (lf 9666409167489918418952) (lf 9666409167489918418952)) (node (lf 90673421238059478307602444) (lf 1125993373518610465) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 64327135158341) (lf 909805197973864462) (lf 64327135158341) (lf 64327135158341)) (node (lf 3227925) (lf 8781541985277836836906) (lf 3227925) (lf 3227925))) (node (node (lf 26939175854093) (lf 7822257243650597011486) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639465) (lf 7305586267904576503816) (lf 3825639465) (lf 3825639465)) (node (lf 122610245066907) (lf 6272586621870053474326) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424585) (lf 9224444002425929318470) (lf 3424585) (lf 3424585))) (node (node (lf 1270046982769180699) (lf 1071945231127920648) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 466993) (lf 945833992576417804) (lf 466993) (lf 466993)) (node (lf 15638257863) (lf 1062931983351250966) (lf 15638257863) (lf 15638257863)) (lf 878287699444989976)) (node (node (lf 95119098552453) (lf 882787994900373526) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 130849669234700) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 8781541981979301953572) (lf 1007699) (lf 1007699)) (lf 8043618164838932889616))) (node (node (node (lf 110511187435657) (lf 7527055294175667142684) (lf 110511187435657) (lf 110511187435657)) (node (lf 91277957943850287122169870) (lf 1062958370958917665) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117540287063797563540) (lf 6272568606372032331796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3391773) (lf 1044928579823796266) (lf 3391773) (lf 3391773))) (node (node (lf 1243039678521868309) (lf 8043618178033072422952) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 94905178124558541550600218) (lf 7231871349203642138632) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853205) (lf 6272640665065582018582) (lf 14832853205) (lf 14832853205)) (node (lf 3359067) (lf 1071967769774112842) (lf 3359067) (lf 3359067))) (node (node (lf 981886983952629915) (lf 107762944606220) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 46734412161093) (lf 82471291109388) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108474212521) (lf 747682208457998362) (lf 128108474212521) (lf 128108474212521)) (lf 6862873421732043227152)) (node (node (lf 126455515512999) (lf 909815645750247450) (lf 126455515512999) (lf 126455515512999)) (node (lf 42336231399437) (lf 8707538820807587446798) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904768684216) (lf 90167873273892) (lf 136904768684216) (lf 136904768684216)) (lf 7526974227183351070744))) (node (node (node (lf 42333143965709) (lf 7600977378459460927516) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719401) (lf 1062964971585765458) (lf 3288719401) (lf 3288719401)) (node (lf 999917878962176198) (lf 7231871355800711905300) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3309863) (lf 9224281871739832057924) (lf 3309863) (lf 3309863))) (node (node (lf 2080579607) (lf 8043708253324154880046) (lf 2080579607) (lf 2080579607)) (node (lf 8389107771) (lf 7453376393276635529224) (lf 8389107771) (lf 8389107771)) (node (lf 14966972575) (lf 7748515298953851863062) (lf 14966972575) (lf 14966972575)) (node (lf 3195245) (lf 1126015363751788626) (lf 3195245) (lf 3195245))) (node (node (lf 8117414157133615939732) (lf 738668406630522894) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393167559) (lf 91267250044940) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 8560235090792355086362) (lf 1941613) (lf 1941613)) (lf 7822122127965194256400)) (node (node (lf 128104447402121) (lf 909817295487451172) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 7453223274187839537166) (lf 1695823) (lf 1695823)) (node (lf 68727329366109) (lf 9224254833649393369126) (lf 68727329366109) (lf 68727329366109)) (lf 7822131139562495524888)))) (node (node (node (node (lf 13221798021) (lf 7896134288639582126104) (lf 13221798021) (lf 13221798021)) (node (lf 1053944579064430763) (lf 882798990016725025) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436448785) (lf 765690009897746446) (lf 5436448785) (lf 5436448785)) (node (lf 3195149) (lf 7305793452179133595690) (lf 3195149) (lf 3195149))) (node (node (lf 113810124972175) (lf 6862972508620426952734) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996881045) (lf 5682236760618164142088) (lf 103915996881045) (lf 103915996881045)) (node (lf 50033349713947) (lf 891794097999233044) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408193) (lf 9224281872839343685702) (lf 3408193) (lf 3408193))) (node (node (lf 84628054252200188107194376) (lf 725162012505718792) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 1062924286635638792) (lf 12819325111) (lf 12819325111)) (node (lf 1925351) (lf 9224281846451064619030) (lf 1925351) (lf 1925351)) (lf 3473789)) (node (node (lf 270361) (lf 891801246838079508) (lf 270361) (lf 270361)) (node (lf 119310502125765) (lf 111058459639820) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143362735) (lf 747687705881919524) (lf 131407143362735) (lf 131407143362735)) (lf 6420241635954756255760))) (node (node (node (lf 4899151881) (lf 7895963154052764991516) (lf 4899151881) (lf 4899151881)) (node (lf 130304812884133) (lf 945863679390810145) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327672045637) (lf 8781596013080202592270) (lf 64327672045637) (lf 64327672045637)) (node (lf 3211543) (lf 7748542331546732412970) (lf 3211543) (lf 3211543))) (node (node (lf 82208726765350394861289480) (lf 837756400565698590) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639157) (lf 8707538817509052563464) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 8707556839604143472662) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195211) (lf 8560235117180634153034) (lf 3195211) (lf 3195211))) (node (node (lf 87421711769739) (lf 88520215609356) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564861) (lf 675621309442588684) (lf 1564861) (lf 1564861)) (node (lf 15503777959) (lf 82471291879446) (lf 15503777959) (lf 15503777959)) (lf 981891931620196380)) (node (node (lf 810742502202318980) (lf 945838390623084566) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 181425459019851) (lf 137447141720076) (lf 181425459019851) (lf 181425459019851)) (node (lf 7852433461) (lf 909817292601770020) (lf 7852433461) (lf 7852433461)) (lf 7600959357463881646096))) (node (node (node (lf 900803498022609028) (lf 7379517370382741323804) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403384971431) (lf 1126008766681628705) (lf 131403384971431) (lf 131403384971431)) (node (lf 990910679573102740) (lf 7748308132271480815636) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3522845) (lf 1125993373519216682) (lf 3522845) (lf 3522845))) (node (node (lf 99516071190661) (lf 7379508371979579588652) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916399583387) (lf 747672312853348360) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 9224119716864478986262) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 1126010965705277514) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 115454224113676) (lf 15944730714125) (lf 15944730714125)) (node (lf 178126521466949) (lf 84670180179980) (lf 178126521466949) (lf 178126521466949)) (node (lf 9150634525732254580904) (lf 765696606967513114) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 7822104113566684741648)) (node (node (lf 22542605918217) (lf 88521021751322) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 9224047654872394416142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69827377979451) (lf 7305676356389798494246) (lf 69827377979451) (lf 69827377979451)) (lf 8043483061248158040088))) (node (node (node (lf 1207006483456327693) (lf 7896161312436369653788) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12550856885) (lf 1071984265468428392) (lf 12550856885) (lf 12550856885)) (node (lf 999917328870719638) (lf 747678909923115028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195179) (lf 945863681672626244) (lf 3195179) (lf 3195179))) (node (node (lf 3691241495) (lf 8043618185729653817398) (lf 3691241495) (lf 3691241495)) (node (lf 8389107757) (lf 891787500795248648) (lf 8389107757) (lf 8389107757)) (node (lf 761937) (lf 882787998256103446) (lf 761937) (lf 761937)) (node (lf 3211631) (lf 127551268618344) (lf 3211631) (lf 3211631))) (node (node (lf 34636696870935) (lf 765700456868823054) (lf 34636696870935) (lf 34636696870935)) (node (lf 8486466157489772093634) (lf 945849385739436044) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441399271468) (lf 945840592062660634) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 6198817656675055681552)) (node (node (lf 1044936279962468516) (lf 1062939679260966945) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028197523471) (lf 738668411999256590) (lf 61028197523471) (lf 61028197523471)) (node (lf 114852675792886373586534460) (lf 8560199068592405823526) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 711652312329994264)))) (node (node (node (node (lf 319497) (lf 6641539521041959993372) (lf 319497) (lf 319497)) (node (lf 1417261) (lf 909820594022334506) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 8781532962685419290638) (lf 6107603027) (lf 6107603027)) (node (lf 3326221) (lf 8707746001783609655338) (lf 3326221) (lf 3326221))) (node (node (lf 113811198828687) (lf 8043564129339985739806) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639143) (lf 639585921662042120) (lf 12416639143) (lf 12416639143)) (node (lf 104576584825608357357895706) (lf 8707809040083765051412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522881) (lf 945864781184254022) (lf 3522881) (lf 3522881))) (node (node (lf 7969822190145161576596) (lf 882794046778015752) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292319) (lf 1125974681821544456) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 945838392905187350) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 1319065) (lf 945844442366623764) (lf 1319065) (lf 1319065)) (node (lf 119310502125705) (lf 1071972167417741324) (lf 119310502125705) (lf 119310502125705)) (node (lf 1949932) (lf 7305676355290286866468) (lf 1949932) (lf 1949932)) (lf 7600833256674315042832))) (node (node (node (lf 40134926016521) (lf 6420241642551826022428) (lf 40134926016521) (lf 40134926016521)) (node (lf 129754989961380) (lf 107759924707361) (lf 129754989961380) (lf 129754989961380)) (node (lf 119311307530437) (lf 1044913186661007374) (lf 119311307530437) (lf 119311307530437)) (node (lf 3522841) (lf 909820591002435626) (lf 3522841) (lf 3522841))) (node (node (lf 10738606222) (lf 8043699237328807100446) (lf 10738606222) (lf 10738606222)) (node (lf 12416622761) (lf 9224047651573859532808) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 7231862349700968775702) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3342667) (lf 945866980341727306) (lf 3342667) (lf 3342667))) (node (node (lf 120407060603019) (lf 84664610144268) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548449) (lf 882787994900283404) (lf 1548449) (lf 1548449)) (node (lf 197920146923592) (lf 738675009069023258) (lf 197920146923592) (lf 197920146923592)) (lf 954870333990141982)) (node (node (lf 1026919682631049348) (lf 88520753332246) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120410416439435) (lf 666610817961197582) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727329169461) (lf 945846089620799524) (lf 68727329169461) (lf 68727329169461)) (lf 79173293932560))) (node (node (node (lf 10403045515) (lf 7600896313666168111132) (lf 10403045515) (lf 10403045515)) (node (lf 105015105872015) (lf 1062960573539254346) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426780905495) (lf 675621315885056020) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195173) (lf 8781541999571487998020) (lf 3195173) (lf 3195173))) (node (node (lf 117108525670533) (lf 7600977387255553949740) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001528610987) (lf 8560054936911655288840) (lf 138001528610987) (lf 138001528610987)) (node (lf 6376087583) (lf 7748398205363540017174) (lf 6376087583) (lf 6376087583)) (node (lf 3473761) (lf 1044950570190569554) (lf 3473761) (lf 3473761))) (node (node (lf 85837127663781805736280084) (lf 7784898572) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7822338331541218279556) (lf 891802890870751244) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726059) (lf 882790197279359002) (lf 15906726059) (lf 15906726059)) (lf 684626316519211024)) (node (node (lf 57727112224777) (lf 1125988427864424474) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 7305604285601620901902) (lf 130305886871749) (lf 130305886871749)) (node (lf 69827243499579) (lf 765703204037279782) (lf 69827243499579) (lf 69827243499579)) (lf 6198817661073102192664))) (node (node (node (lf 2080514063) (lf 981870489130188828) (lf 2080514063) (lf 2080514063)) (node (lf 1523894) (lf 130852689199214) (lf 1523894) (lf 1523894)) (node (lf 14564384981) (lf 7453250299084138692628) (lf 14564384981) (lf 14564384981)) (node (lf 3391789) (lf 1062957271984472132) (lf 3391789) (lf 3391789))) (node (node (lf 118209782161559) (lf 8043708259921224646714) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107357) (lf 8560199052099731406856) (lf 12685107357) (lf 12685107357)) (node (lf 663585) (lf 8560181045397803286550) (lf 663585) (lf 663585)) (node (lf 3482023) (lf 1126029657402949740) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798358) (lf 945844441963970574) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1035945575865442498) (lf 93466407550988) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906480301) (lf 1062934182374506522) (lf 15906480301) (lf 15906480301)) (lf 6862900443329807499280)) (node (node (lf 1400875) (lf 765703206922960934) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 7453232281387094294542) (lf 131405532717255) (lf 131405532717255)) (node (lf 1056895) (lf 8781596026274342125606) (lf 1056895) (lf 1056895)) (lf 6420241640352802766872))))) (node (node (node (node (node (lf 1597579) (lf 7379535382582227583000) (lf 1597579) (lf 1597579)) (node (lf 163831125229611) (lf 1044926383820439590) (lf 163831125229611) (lf 163831125229611)) (node (lf 1071978770998051014) (lf 7305676343195658960910) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3350935) (lf 1062940779310055462) (lf 3350935) (lf 3350935))) (node (node (lf 3154370575) (lf 6862963501421172195358) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025198314593222676) (lf 765686706262343688) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885013) (lf 7453367392674450538516) (lf 16711885013) (lf 16711885013)) (node (lf 3506479) (lf 1126007667170394180) (lf 3506479) (lf 3506479))) (node (node (lf 117659959279767) (lf 10805583884) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228341815) (lf 8707809033486695284744) (lf 4228341815) (lf 4228341815)) (node (lf 1810649) (lf 9224263832052555104278) (lf 1810649) (lf 1810649)) (lf 3506553)) (node (node (lf 8191075032088930599054) (lf 1125988427059118094) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 40136939708425) (lf 1071965570347876364) (lf 40136939708425) (lf 40136939708425)) (node (lf 201218077605934) (lf 1125984577426210842) (lf 201218077605934) (lf 201218077605934)) (lf 7895918111459421437968))) (node (node (node (lf 319511) (lf 7822131141761518780444) (lf 319511) (lf 319511)) (node (lf 59926403915789) (lf 93466273333281) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860996235458) (lf 891790799464349710) (lf 119860996235458) (lf 119860996235458)) (node (lf 3522833) (lf 7748524317148222898218) (lf 3522833) (lf 3522833))) (node (node (lf 927837191354310794) (lf 7379535385880762466334) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105015642742935) (lf 6124994647185017716744) (lf 105015642742935) (lf 105015642742935)) (node (lf 138003542139035) (lf 1062930883705405460) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293509) (lf 1062958371630317638) (lf 3293509) (lf 3293509))) (node (node (lf 50029859676187) (lf 945844441561317384) (lf 50029859676187) (lf 50029859676187)) (node (lf 516129) (lf 747675606019325964) (lf 516129) (lf 516129)) (node (lf 15369543845) (lf 1044917584841736214) (lf 15369543845) (lf 15369543845)) (lf 878285499884830736)) (node (node (lf 160532187643941) (lf 747686058896179222) (lf 160532187643941) (lf 160532187643941)) (node (lf 972888033719779464) (lf 127551268519948) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 958547) (lf 882795694837497892) (lf 958547) (lf 958547)) (lf 7527055287578597376016))) (node (node (node (lf 92919001325701) (lf 774704906136551452) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026049810447) (lf 909835987185123398) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311307415701) (lf 1125977980356427790) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293467) (lf 945849388021465130) (lf 3293467) (lf 3293467))) (node (node (lf 46732801155093) (lf 981871588641816606) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624193450011) (lf 7453223270889304653832) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369933) (lf 738672810045767702) (lf 8389369933) (lf 8389369933)) (node (lf 3162451) (lf 8781713139655863271498) (lf 3162451) (lf 3162451))) (node (node (lf 120409073868939) (lf 93461307203596) (lf 120409073868939) (lf 120409073868939)) (node (lf 1663171) (lf 1062931982679457804) (lf 1663171) (lf 1663171)) (node (lf 128108608430249) (lf 7748380193164053757978) (lf 128108608430249) (lf 128108608430249)) (lf 6346364587667236257808)) (node (node (lf 127005875314855) (lf 882790193923629082) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 7231799294908138962958) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712007896) (lf 1071946879053185060) (lf 16712007896) (lf 16712007896)) (lf 6641530511643681980440))) (node (node (node (lf 13624500363) (lf 7527172387765978988572) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 111061479899210) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 122609976631447) (lf 693635714394570772) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162407) (lf 8560199085085080240196) (lf 3162407) (lf 3162407))) (node (node (lf 954862087250813060) (lf 7600959373956556062766) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227824150619963546) (lf 7748515291257270468616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070879) (lf 9224137731262988501014) (lf 14967070879) (lf 14967070879)) (node (lf 3228009) (lf 9224444009022999085138) (lf 3228009) (lf 3228009))) (node (node (lf 121508719730837) (lf 725160913396727822) (lf 121508719730837) (lf 121508719730837)) (node (lf 47834058006599) (lf 765703198936973324) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250155) (lf 9224263834251578359834) (lf 16846250155) (lf 16846250155)) (lf 6862891436130552741904)) (node (node (lf 128104447402149) (lf 882795697723179044) (lf 128104447402149) (lf 128104447402149)) (node (lf 129756131049668) (lf 693632415859687438) (lf 129756131049668) (lf 129756131049668)) (node (lf 138004414546106) (lf 8707745999584586399782) (lf 138004414546106) (lf 138004414546106)) (lf 7379409281792660979736)))) (node (node (node (node (lf 13221568645) (lf 8043681219631762702360) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 91270270582822) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998018190) (lf 8707628892800135020558) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 3547567) (lf 91267384901670) (lf 3547567) (lf 3547567))) (node (node (lf 96216999387275) (lf 7822194193255813709854) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058197) (lf 74774575415304) (lf 12685058197) (lf 12685058197)) (node (lf 1794139) (lf 8707754996888236507156) (lf 1794139) (lf 1794139)) (node (lf 3522875) (lf 8781560015069509140550) (lf 3522875) (lf 3522875))) (node (node (lf 48932092846101) (lf 88519812939784) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228309023) (lf 9224317867551502254088) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 8781559988681230073878) (lf 1892581) (lf 1892581)) (lf 3391869)) (node (node (lf 1318945) (lf 765700457271476244) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 945866977925742604) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 7453232293481722200100) (lf 16040911023) (lf 16040911023)) (lf 6420223621556246741008))) (node (node (node (lf 1122313) (lf 711654511353249820) (lf 1122313) (lf 1122313)) (node (lf 103915460059301) (lf 1125993376136511530) (lf 103915460059301) (lf 103915460059301)) (node (lf 46734814781461) (lf 9224281842053018107918) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277077) (lf 891806192492920874) (lf 3277077) (lf 3277077))) (node (node (lf 44531361898509) (lf 8043618172535514284062) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825541145) (lf 7453160220494521352200) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356811) (lf 7231817313704694988822) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490121) (lf 108859570946118) (lf 3490121) (lf 3490121))) (node (node (lf 1270064574955225115) (lf 88519813791752) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 466977) (lf 1062927584632881164) (lf 466977) (lf 466977)) (node (lf 15638257831) (lf 9224434968838395494422) (lf 15638257831) (lf 15638257831)) (lf 878288798956634136)) (node (node (lf 99517145063557) (lf 891801246972297238) (lf 99517145063557) (lf 99517145063557)) (node (lf 50033081294923) (lf 130849803452428) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121131093) (lf 891802893958037540) (lf 8121131093) (lf 8121131093)) (lf 837748703850086416))) (node (node (node (lf 110512261177481) (lf 7600842270470639566876) (lf 110512261177481) (lf 110512261177481)) (node (lf 91277957943850287122137102) (lf 1071965573770756166) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990910679573217428) (lf 7231799298206673846292) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3440925) (lf 8781713122063677227050) (lf 3440925) (lf 3440925))) (node (node (lf 1243039680132513813) (lf 7527055302971760164908) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12685107371) (lf 7453232278088559411208) (lf 12685107371) (lf 12685107371)) (node (lf 14832853197) (lf 7231871356900223533078) (lf 14832853197) (lf 14832853197)) (node (lf 3391835) (lf 1071967769908330570) (lf 3391835) (lf 3391835))) (node (node (lf 981886983818403978) (lf 108856349040652) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1459212463857270853) (lf 1125982378402168844) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16712016073) (lf 7305676349792728727578) (lf 16712016073) (lf 16712016073)) (lf 7379382255796850196496)) (node (node (lf 126456052383911) (lf 945844442769276954) (lf 126456052383911) (lf 126456052383911)) (node (lf 59928551710733) (lf 8781325797102559870990) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056315) (lf 1125990074984333348) (lf 2056315) (lf 2056315)) (lf 7600761203478323494936))) (node (node (node (lf 42334217707533) (lf 8043699236229295472668) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 115456506216481) (lf 3288719377) (lf 3288719377)) (node (lf 999917878962176150) (lf 7305658332095684329492) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3506473) (lf 8560235113882099269700) (lf 3506473) (lf 3506473))) (node (node (lf 30238650343447) (lf 9150512897748741242926) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 7748524298456525225992) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 8560172038198548529174) (lf 778333) (lf 778333)) (node (lf 3244397) (lf 1062977063193772136) (lf 3244397) (lf 3244397))) (node (node (lf 990895282853224602) (lf 738678859104550926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127007486189767) (lf 91267384262668) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792233005) (lf 8707809043382299934746) (lf 68726792233005) (lf 68726792233005)) (lf 7895909104260166680592)) (node (node (lf 101716168319113) (lf 945846087204503585) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556295) (lf 7748371179367729233934) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329366077) (lf 8707755006783841157158) (lf 68727329366077) (lf 68727329366077)) (lf 7895918115857467949080)))) (node (node (node (node (lf 882795696851320965) (lf 6198817663272125448220) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1053937981860438154) (lf 882798996258062378) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436416017) (lf 7305793436785970806798) (lf 5436416017) (lf 5436416017)) (node (lf 3244301) (lf 7453367404769078444074) (lf 3244301) (lf 3244301))) (node (node (lf 113811198713999) (lf 7379481342685233922078) (lf 113811198713999) (lf 113811198713999)) (node (lf 846777897163456660) (lf 6124958618387998687240) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 67626072629275) (lf 8781559987581718446100) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440961) (lf 8560235114981610897478) (lf 3440961) (lf 3440961))) (node (node (lf 84122774184073) (lf 738678858701897736) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325103) (lf 1062924286769856520) (lf 12819325103) (lf 12819325103)) (node (lf 1892547) (lf 8560235088593331830806) (lf 1892547) (lf 1892547)) (lf 3506557)) (node (node (lf 270353) (lf 909808493555621908) (lf 270353) (lf 270353)) (node (lf 128106595147973) (lf 111058593857548) (lf 128106595147973) (lf 128106595147973)) (node (lf 1076488969238724782) (lf 747687706016137252) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 6862963493724590800912))) (node (node (node (lf 4899282953) (lf 8043537106642709839900) (lf 4899282953) (lf 4899282953)) (node (lf 103365704237220) (lf 945863684692525124) (lf 103365704237220) (lf 103365704237220)) (node (lf 64327135043605) (lf 945833994858676238) (lf 64327135043605) (lf 64327135043605)) (node (lf 3408153) (lf 8560199070791429079082) (lf 3408153) (lf 3408153))) (node (node (lf 82209907429036952849072140) (lf 7600959365160463040542) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 8781325793804024987656) (lf 12416639145) (lf 12416639145)) (node (lf 138003407790235) (lf 693636813771980822) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244363) (lf 8707809069770579001418) (lf 3244363) (lf 3244363))) (node (node (lf 102815008792731) (lf 88520618311692) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 909808493555515404) (lf 1564857) (lf 1564857)) (node (lf 1071984270166769830) (lf 1125982378402938902) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 878296495940796446)) (node (node (lf 1026919682631073957) (lf 1062931982679547926) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 120410416455883) (lf 5682263785514463297550) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867093) (lf 9224281854147646013476) (lf 68727597867093) (lf 68727597867093)) (lf 7600977371862391160848))) (node (node (node (lf 900812294115631236) (lf 8043600157037493141532) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 105015105904783) (lf 1126008769299300422) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 8559964871516177481748) (lf 1761367) (lf 1761367)) (node (lf 3359007) (lf 1125993373519233066) (lf 3359007) (lf 3359007))) (node (node (lf 117108257235077) (lf 7527109346167288709164) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325099) (lf 9224119709167897591816) (lf 12819325099) (lf 12819325099)) (node (lf 14832738461) (lf 7231889371298733047830) (lf 14832738461) (lf 14832738461)) (node (lf 3375457) (lf 8707908153360427843666) (lf 3375457) (lf 3375457))) (node (node (lf 33537051025421) (lf 115459526115340) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747322053) (lf 84670314397708) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040960235) (lf 7305793443383040573466) (lf 16040960235) (lf 16040960235)) (lf 7895891089861657165840)) (node (node (lf 57727112241189) (lf 84670314455066) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 6125012664882062114830) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389615675) (lf 7748398214159633039398) (lf 8389615675) (lf 8389615675)) (lf 9150287705672744402968))) (node (node (node (lf 1207006484530069517) (lf 8043735265026314502172) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12483739828) (lf 129750157590561) (lf 12483739828) (lf 12483739828)) (node (lf 5973385289) (lf 9224119715764967358484) (lf 5973385289) (lf 5973385289)) (node (lf 3244331) (lf 945863681806843972) (lf 3244331) (lf 3244331))) (node (node (lf 5838725143) (lf 8043699250522946633782) (lf 5838725143) (lf 5838725143)) (node (lf 8389107741) (lf 891787500929466376) (lf 8389107741) (lf 8389107741)) (node (lf 761889) (lf 9224254824853300346902) (lf 761889) (lf 761889)) (node (lf 3244399) (lf 1126027458379677800) (lf 3244399) (lf 3244399))) (node (node (lf 52228882915351) (lf 882794047180668942) (lf 52228882915351) (lf 52228882915351)) (node (lf 963883583378350274) (lf 1044928579017981964) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15906726061) (lf 1044919783730774042) (lf 15906726061) (lf 15906726061)) (lf 6346391609265000529936)) (node (node (lf 1044928033423917192) (lf 90167738400801) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 738668412133474318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69827243729007) (lf 909818391979180070) (lf 69827243729007) (lf 69827243729007)) (lf 711652312464211992)))) (node (node (node (node (lf 581641) (lf 6862900449926877265948) (lf 581641) (lf 581641)) (node (lf 26941055131661) (lf 945849385739436065) (lf 26941055131661) (lf 26941055131661)) (node (lf 1522266157846528083) (lf 882783600075374606) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3375377) (lf 8781532978078582079530) (lf 3375377) (lf 3375377))) (node (node (lf 783713206245908618) (lf 783713205037154334) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639127) (lf 639585921796259848) (lf 12416639127) (lf 12416639127)) (node (lf 121510733439179) (lf 8781596016378737475604) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 945864781318471750) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161576584) (lf 891787497707937800) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819226783) (lf 1125974681821560840) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 945838393039405078) (lf 15638241477) (lf 15638241477)) (lf 3441023)) (node (node (lf 1319057) (lf 1071945231933227028) (lf 1319057) (lf 1319057)) (node (lf 128106595147913) (lf 115456506216460) (lf 128106595147913) (lf 128106595147913)) (node (lf 1949928) (lf 7748398213060121411620) (lf 1949928) (lf 1949928)) (lf 8043555114444149587984))) (node (node (node (lf 40134926082057) (lf 6862963500321660567580) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 107762944999492) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 1062927585170522126) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162395) (lf 909820591136653354) (lf 3162395) (lf 3162395))) (node (node (lf 10738606216) (lf 7896134291938117009438) (lf 10738606216) (lf 10738606216)) (node (lf 12416622745) (lf 7305604282303086018568) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029609626) (lf 7453223278585886048278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3457357) (lf 9224317903835385970762) (lf 3457357) (lf 3457357))) (node (node (lf 120409073885339) (lf 88521021014028) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515681) (lf 891795194289242124) (lf 1515681) (lf 1515681)) (node (lf 197919140020264) (lf 738675009203240986) (lf 197919140020264) (lf 197919140020264)) (lf 981891933633462330)) (node (node (lf 1368103) (lf 1125988427595989014) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456770) (lf 5682272792713718054926) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147447) (lf 9224317882944665042980) (lf 8121147447) (lf 8121147447)) (lf 5829873772398985314328))) (node (node (node (lf 11476787339) (lf 8043618171436002656284) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 1071967772794011722) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 9224047658170929299476) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227941) (lf 891820486144081988) (lf 3227941) (lf 3227941))) (node (node (lf 117110136348821) (lf 7822338316140471222316) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550758555) (lf 8707628889501600137224) (lf 12550758555) (lf 12550758555)) (node (lf 8523604047) (lf 8560054944608236683286) (lf 8523604047) (lf 8523604047)) (node (lf 3490145) (lf 9224416987425234813010) (lf 3490145) (lf 3490145))) (node (node (lf 85837127663781805736280076) (lf 10805477388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412634141899923931268) (lf 945846087204503564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846282987) (lf 7748524308352129875994) (lf 16846282987) (lf 16846282987)) (lf 5829873768000938803216)) (node (node (lf 89464347826477860678582280) (lf 747687700647411745) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130306960629963) (lf 7748326143371455447054) (lf 130306960629963) (lf 130306960629963)) (node (lf 138004481663163) (lf 9224137740059081523238) (lf 138004481663163) (lf 138004481663163)) (lf 6346391613663047041048))) (node (node (node (lf 3154255887) (lf 6862945487022662680606) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 10805493876) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 7748398204264028389396) (lf 14564384969) (lf 14564384969)) (node (lf 3457325) (lf 1071964471239229508) (lf 3457325) (lf 3457325))) (node (node (lf 118209782210711) (lf 8043735281518988918842) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 909801899304763400) (lf 12685058221) (lf 12685058221)) (node (lf 106390194915959185433296928) (lf 8707754997987748134934) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3252619) (lf 1126030756914561134) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550765582) (lf 1062938032275816462) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 945863679390810124) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 1071941381495046170) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 7379409277394614468624)) (node (node (lf 32438747504683) (lf 882796797234806822) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 7748380186566983991310) (lf 113813078204559) (lf 113813078204559)) (node (lf 1056893) (lf 945847188998209574) (lf 1056893) (lf 1056893)) (lf 7527046284777389129752))))) (node (node (node (node (node (lf 13020250244) (lf 8043618169236979400728) (lf 13020250244) (lf 13020250244)) (node (lf 102816082665643) (lf 1062940782329954342) (lf 102816082665643) (lf 102816082665643)) (node (lf 999912930287337614) (lf 7453250295785603809294) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 3449251) (lf 1062940779444273190) (lf 3449251) (lf 3449251))) (node (node (lf 5301854223) (lf 7379472335485979164702) (lf 5301854223) (lf 5301854223)) (node (lf 12416622757) (lf 891787497707765768) (lf 12416622757) (lf 12416622757)) (node (lf 14564368537) (lf 8707745989688981749780) (lf 14564368537) (lf 14564368537)) (node (lf 3424565) (lf 7748542346939895201862) (lf 3424565) (lf 3424565))) (node (node (lf 1253401) (lf 88521021857818) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 8781596009781667708936) (lf 4228341807) (lf 4228341807)) (node (lf 1810593) (lf 7748542320551616135190) (lf 1810593) (lf 1810593)) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 738671705165406228) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 108859436351500) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648386740299874350) (lf 6272640672762163413028) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 8043492064049366286352))) (node (node (node (lf 581655) (lf 7895918118056491204636) (lf 581655) (lf 581655)) (node (lf 90673421238059478307651620) (lf 93469293838378) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119861130453186) (lf 9224263827654508593166) (lf 119861130453186) (lf 119861130453186)) (node (lf 3178773) (lf 8560181056392919564330) (lf 3178773) (lf 3178773))) (node (node (lf 1187857) (lf 7527109338470707314718) (lf 1187857) (lf 1187857)) (node (lf 855785096552431766) (lf 6272568599774962565128) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610245066955) (lf 9224434967738883866644) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342661) (lf 1071965570750857286) (lf 3342661) (lf 3342661))) (node (node (lf 50031738724379) (lf 1044923633363648520) (lf 50031738724379) (lf 50031738724379)) (node (lf 499761) (lf 765690004797243404) (lf 499761) (lf 499761)) (node (lf 1062977070777794724) (lf 8781713111068560949270) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 878287698908119056)) (node (node (lf 160532187676709) (lf 765694402843910166) (lf 160532187676709) (lf 160532187676709)) (node (lf 1044953874296258696) (lf 129750157590540) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1007735) (lf 7748524313849688014884) (lf 1007735) (lf 1007735)) (lf 7600842263873569800208))) (node (node (node (lf 110511187370117) (lf 774704906270769180) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637770711055) (lf 945864784204152902) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510330671253) (lf 1125977980356444174) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326235) (lf 945849388155682858) (lf 3326235) (lf 3326235))) (node (node (lf 46732801187861) (lf 86869875327006) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924883483) (lf 738665113464373256) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241755165) (lf 738672810179985430) (lf 6241755165) (lf 6241755165)) (node (lf 3424597) (lf 1062960570519355466) (lf 3424597) (lf 3424597))) (node (node (lf 837756402579759242) (lf 93469293232140) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1728707) (lf 1071939182068416524) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 8707610884998695272474) (lf 15638241481) (lf 15638241481)) (lf 6420151563962208682000)) (node (node (lf 127005875364007) (lf 891801247240732698) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 7305586271203111387150) (lf 1679437) (lf 1679437)) (node (lf 16711876792) (lf 1071946879187402788) (lf 16711876792) (lf 16711876792)) (lf 6862891440528599253016))) (node (node (node (lf 909820593553129611) (lf 8043681221830785957916) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1071961176664227982) (lf 1126010965704917025) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 6125057704176870785044) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211559) (lf 8781560013969997512772) (lf 3211559) (lf 3211559))) (node (node (lf 954862087519248516) (lf 7822338317239982850094) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094124077) (lf 882780301540491272) (lf 4094124077) (lf 4094124077)) (node (lf 14967038159) (lf 7305793441184017317910) (lf 14967038159) (lf 14967038159)) (node (lf 3309929) (lf 115456640712786) (lf 3309929) (lf 3309929))) (node (node (lf 846764701413228692) (lf 725162012908371982) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5302198343) (lf 882796790993436684) (lf 5302198343) (lf 5302198343)) (node (lf 15772246187) (lf 909811794909413402) (lf 15772246187) (lf 15772246187)) (lf 7379400270195359711248)) (node (node (lf 101716168335497) (lf 891802890870751265) (lf 101716168335497) (lf 101716168335497)) (node (lf 129757137707210) (lf 6125057700878335901710) (lf 129757137707210) (lf 129757137707210)) (node (lf 138004414546106) (lf 882796794214907942) (lf 138004414546106) (lf 138004414546106)) (lf 7526983234382605828120)))) (node (node (node (node (lf 11074183301) (lf 900803496814116888) (lf 11074183301) (lf 11074183301)) (node (lf 129205167055019) (lf 91270270599206) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465225) (lf 8781415869095107444750) (lf 5436465225) (lf 5436465225)) (node (lf 3358983) (lf 1125991174495961126) (lf 3358983) (lf 3358983))) (node (node (lf 113809185431691) (lf 7895981169550786134046) (lf 113809185431691) (lf 113809185431691)) (node (lf 12148056213) (lf 74774709633032) (lf 12148056213) (lf 12148056213)) (node (lf 52232909905947) (lf 8781541973183208931348) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 909835984165224518) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107210772) (lf 74775447830536) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341871) (lf 1044909888126124040) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 909809595886157846) (lf 1925349) (lf 1925349)) (lf 3416479)) (node (node (lf 270367) (lf 882786895388745748) (lf 270367) (lf 270367)) (node (lf 99135754527527676485877768) (lf 1044946171204288524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040714415) (lf 7748380198661611896868) (lf 16040714415) (lf 16040714415)) (lf 7527028265980833103888))) (node (node (node (lf 1677860873) (lf 711654511487467548) (lf 1677860873) (lf 1677860873)) (node (lf 130303739125925) (lf 891820489163980868) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135158293) (lf 8560235084195285319694) (lf 64327135158293) (lf 64327135158293)) (node (lf 3293461) (lf 891806192627138602) (lf 3293461) (lf 3293461))) (node (node (lf 26939175854089) (lf 9150422816960100646942) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639529) (lf 7748308125674411048968) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855819) (lf 7305604289999667413014) (lf 138003407855819) (lf 138003407855819)) (node (lf 3539273) (lf 1126008766682005574) (lf 3539273) (lf 3539273))) (node (node (lf 10404369013426501156891) (lf 88519813808136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 401441) (lf 78073110315020) (lf 401441) (lf 401441)) (node (lf 16040911047) (lf 1071939182471790614) (lf 16040911047) (lf 16040911047)) (lf 878288799225069596)) (node (node (lf 99517413499013) (lf 909809593067249686) (lf 99517413499013) (lf 99517413499013)) (node (lf 181424653697099) (lf 7919796236) (lf 181424653697099) (lf 181424653697099)) (node (lf 8389566549) (lf 891802894092255268) (lf 8389566549) (lf 8389566549)) (lf 837748703984304144))) (node (node (node (lf 110512261243017) (lf 8043564128240474112028) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015105904807) (lf 108862456627270) (lf 105015105904807) (lf 105015105904807)) (node (lf 972894631594852500) (lf 7305586274501646270484) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3473693) (lf 1062942978333311018) (lf 3473693) (lf 3473693))) (node (node (lf 99516339658901) (lf 7822203208151649861676) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107355) (lf 8707610875103090622472) (lf 12685107355) (lf 12685107355)) (node (lf 14832853149) (lf 747680009300525078) (lf 14832853149) (lf 14832853149)) (node (lf 3490139) (lf 111058594201674) (lf 3490139) (lf 3490139))) (node (node (lf 981886983952621706) (lf 108862456250380) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 178125984563269) (lf 891797393312530444) (lf 178125984563269) (lf 178125984563269)) (node (lf 16712016041) (lf 7748398207562563272730) (lf 16712016041) (lf 16712016041)) (lf 7526956208386795044880)) (node (node (lf 126456052433063) (lf 1062934181702803482) (lf 126456052433063) (lf 126456052433063)) (node (lf 51132458639373) (lf 675618017215954958) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523849851) (lf 1125990074984349732) (lf 8523849851) (lf 8523849851)) (lf 7822122132363240767512))) (node (node (node (lf 42334217805837) (lf 9150503880653881835548) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 115459526410322) (lf 3288702993) (lf 3288702993)) (node (lf 972895731106496662) (lf 7748380189865518874644) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3522857) (lf 8707809066472044118084) (lf 3522857) (lf 3522857))) (node (node (lf 47830836387863) (lf 8043618184630142189620) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 8707754990291166740488) (lf 8389107765) (lf 8389107765)) (node (lf 778321) (lf 8781532967083465801750) (lf 778321) (lf 778321)) (node (lf 3309933) (lf 1062977063327989864) (lf 3309933) (lf 3309933))) (node (node (lf 990895282853224596) (lf 747686058359308302) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 127008023060679) (lf 1125991174495322124) (lf 127008023060679) (lf 127008023060679)) (node (lf 200119438647340) (lf 8781596019677272358938) (lf 200119438647340) (lf 200119438647340)) (lf 8043483056850111528976)) (node (node (lf 128104447385737) (lf 945846092506480676) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 8707601871202370748430) (lf 43435743043599) (lf 43435743043599)) (node (lf 114852675792889672658288700) (lf 891803993469665318) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043492068447412797464)))) (node (node (node (node (lf 122889) (lf 6346391615862070296604) (lf 122889) (lf 122889)) (node (lf 1053944578930204810) (lf 891806195512819754) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1728595) (lf 7748515294555805351950) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 7748515309948968140842) (lf 3260685) (lf 3260685))) (node (node (lf 96217938911371) (lf 7527055295275178770462) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 6272532570977943535624) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 909808496374530068) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3473729) (lf 8707809067571555745862) (lf 3473729) (lf 3473729))) (node (node (lf 119307280507017) (lf 747686057956655112) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325087) (lf 1071931486024613896) (lf 12819325087) (lf 12819325087)) (node (lf 1925315) (lf 8707809041183276679190) (lf 1925315) (lf 1925315)) (lf 3539325)) (node (node (lf 1319071) (lf 909815645347594260) (lf 1319071) (lf 1319071)) (node (lf 110514274869385) (lf 1044950569250865164) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960233) (lf 9224119724561060380708) (lf 16040960233) (lf 16040960233)) (lf 7379472327789397770256))) (node (node (node (lf 22541666230281) (lf 9150341751067296202780) (lf 22541666230281) (lf 22541666230281)) (node (lf 129753983303844) (lf 1044942876494856260) (lf 129753983303844) (lf 129753983303844)) (node (lf 102762974726248130400632852) (lf 945833994992893966) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3424537) (lf 8707773023381373927466) (lf 3424537) (lf 3424537))) (node (node (lf 82209907429036952849072136) (lf 8043681222930297585694) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 675614718681071624) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 693636813906198550) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260747) (lf 8781596046065551425610) (lf 3260747) (lf 3260747))) (node (node (lf 120407194837147) (lf 82465586855948) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564833) (lf 81371645247500) (lf 1564833) (lf 1564833)) (node (lf 1908841) (lf 1125982378402955286) (lf 1908841) (lf 1908841)) (lf 900827138461597726)) (node (node (lf 1026915284316102788) (lf 1071945232067444758) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 113813212455051) (lf 6124985643284297842702) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727597867061) (lf 8707809048879858073636) (lf 68727597867061) (lf 68727597867061)) (lf 7896134284241535614992))) (node (node (node (lf 900812294652502148) (lf 7379535384781250838556) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458746027) (lf 945866977925742625) (lf 131404458746027) (lf 131404458746027)) (node (lf 65426781003847) (lf 8781325800401094754324) (lf 65426781003847) (lf 65426781003847)) (node (lf 3490079) (lf 7453376426261984362564) (lf 3490079) (lf 3490079))) (node (node (lf 117110136316053) (lf 8043618180232095678508) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325083) (lf 7305676339897124077576) (lf 12819325083) (lf 12819325083)) (node (lf 6376087631) (lf 7305676347593705472022) (lf 6376087631) (lf 6376087631)) (node (lf 3408225) (lf 8781695129655400267858) (lf 3408225) (lf 3408225))) (node (node (lf 51129237069837) (lf 127554154201100) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907840311429) (lf 747687700647411724) (lf 125907840311429) (lf 125907840311429)) (node (lf 16846266603) (lf 7748515301152875118618) (lf 16846266603) (lf 16846266603)) (lf 8043465042451602014224)) (node (node (lf 57727112241161) (lf 88521021767706) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114897932) (lf 6272586617472006963214) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727731871803) (lf 8707628905994274553894) (lf 68727731871803) (lf 68727731871803)) (lf 702645113075236888))) (node (node (node (lf 1207006484530167821) (lf 9150566931048665137180) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1491124) (lf 1126029657402867745) (lf 1491124) (lf 1491124)) (node (lf 5973286937) (lf 7231889370199221420052) (lf 5973286937) (lf 5973286937)) (node (lf 3309867) (lf 9224317900536851087428) (lf 3309867) (lf 3309867))) (node (node (lf 10256777044239291973655) (lf 8043681238323460374586) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685107381) (lf 9224263824355973709832) (lf 12685107381) (lf 12685107381)) (node (lf 729121) (lf 7453376400973216923670) (lf 729121) (lf 729121)) (node (lf 3285391) (lf 1126027458379694184) (lf 3285391) (lf 3285391))) (node (node (lf 52228882915343) (lf 891801246435426318) (lf 52228882915343) (lf 52228882915343)) (node (lf 1035941177416278210) (lf 1071950177184858124) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15906676941) (lf 1044919783864991770) (lf 15906676941) (lf 15906676941)) (lf 6420178585559972954128)) (node (node (lf 1044936279962468488) (lf 90170758955044) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 9224110705267177717774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 115457138711704186097745982) (lf 909818392113397798) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 6715371531134182948888)))) (node (node (node (node (lf 188431) (lf 7379409283991684235292) (lf 188431) (lf 188431)) (node (lf 24741897609229) (lf 945849391041364010) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 882783600209592334) (lf 120410953392339) (lf 120410953392339)) (node (lf 3440913) (lf 882798993238163498) (lf 3440913) (lf 3440913))) (node (node (lf 927828394321764490) (lf 7379517371482252951582) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819292327) (lf 7305577260705321746440) (lf 12819292327) (lf 12819292327)) (node (lf 138003542139091) (lf 945837293393559572) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178821) (lf 1044943972986585158) (lf 3178821) (lf 3178821))) (node (node (lf 7969822190145161560200) (lf 891801246032773128) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516157) (lf 675618010907656204) (lf 516157) (lf 516157)) (node (lf 15638241445) (lf 8707908120375079010326) (lf 15638241445) (lf 15638241445)) (lf 3473791)) (node (node (lf 1351717) (lf 81371645354004) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 115456640434188) (lf 119310502109321) (lf 119310502109321)) (node (lf 1933544) (lf 765702104391434276) (lf 1933544) (lf 1933544)) (lf 774698309066784784))) (node (node (node (lf 84122371432581) (lf 7379472334386467536924) (lf 84122371432581) (lf 84122371432581)) (node (lf 34637770743847) (lf 107762945015876) (lf 34637770743847) (lf 34637770743847)) (node (lf 121510330785989) (lf 1062927585304739854) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195163) (lf 8560235099588448108586) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 8043708244528061857822) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 693629117190586376) (lf 16711622837) (lf 16711622837)) (node (lf 8389369947) (lf 7748371183765775745046) (lf 8389369947) (lf 8389369947)) (node (lf 3490125) (lf 8781695125257353756746) (lf 3490125) (lf 3490125))) (node (node (lf 102815008776331) (lf 90170758299660) (lf 102815008776331) (lf 102815008776331)) (node (lf 104466222612640) (lf 909809593067159564) (lf 104466222612640) (lf 104466222612640)) (node (lf 1621361843598065704) (lf 6272640667264605274138) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 5756068777307456864272)) (node (node (lf 3154452519) (lf 747686059164614682) (lf 3154452519) (lf 3154452519)) (node (lf 8043708269824413548682) (lf 6051207674188580175886) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69827109511255) (lf 1044925281288912932) (lf 69827109511255) (lf 69827109511255)) (lf 6198808653873847435288))) (node (node (node (lf 13624270987) (lf 9150422815860589019164) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 1071967770646528074) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748119) (lf 7305604288900155785236) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260709) (lf 891820486278299716) (lf 3260709) (lf 3260709))) (node (node (lf 810733705035423876) (lf 8043699245025388494892) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16845856939) (lf 765686711228645384) (lf 16845856939) (lf 16845856939)) (node (lf 8523603999) (lf 8707628897198181531670) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 1062964968565866578) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736230924) (lf 10805493772) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412670170696942895236) (lf 1062939679260966924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943819) (lf 8707755000186771390490) (lf 16040943819) (lf 16040943819)) (lf 6198808649475800924176)) (node (node (lf 89464347826477860678565896) (lf 747687708901818404) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130306960629957) (lf 8559982882616152113166) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846242010) (lf 7305793449980110340134) (lf 16846242010) (lf 16846242010)) (lf 6420178589958019465240))) (node (node (node (lf 25840603766799) (lf 7379454321087469649950) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524299813) (lf 137447141703713) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711885015) (lf 765693308298412052) (lf 16711885015) (lf 16711885015)) (node (lf 3506477) (lf 1071964471373447236) (lf 3506477) (lf 3506477))) (node (node (lf 100066162573463) (lf 9150566947541339553850) (lf 100066162573463) (lf 100066162573463)) (node (lf 12685058205) (lf 909801899438981128) (lf 12685058205) (lf 12685058205)) (node (lf 1827037) (lf 8781541974282720559126) (lf 1827037) (lf 1827037)) (node (lf 3408249) (lf 1126030756914577518) (lf 3408249) (lf 3408249))) (node (node (lf 87421577519247) (lf 1071945231530573838) (lf 87421577519247) (lf 87421577519247)) (node (lf 44535120453701) (lf 909835981346619404) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1071941381629263898) (lf 1957999) (lf 1957999)) (lf 7526983229984559317008)) (node (node (lf 1342104577880981547) (lf 891803996489564198) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 131405532717199) (lf 747675611254013966) (lf 131405532717199) (lf 131405532717199)) (node (lf 1056889) (lf 945847189132427302) (lf 1056889) (lf 1056889)) (lf 7379481339386699038744))))))
set_option maxRecDepth 524288 in
private def p25455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b637b862c8db71bf437646158dfa185236cc7090dc513f637084fc8daf1b6c27e46998db213f234bc6d709f90cc634c83308c1f1a5c198402b8c1e00aa0bdc18f02f502de0ca80b6a00306648004ff786823fda7fdc2f91ff53fbe1778fee9feb0d047fa468786821a1a0b6c19902d93dd61a08f74817b067405e416b833205aa1aec34106b902ee0ce80ba82d306640b441678332059a1e0c3450781062e0cb818a830f065c0c3435b86820d6a1b0c34106c1108e1a3842288430d1c210435986820d621bcc34306f10dd61a1837486ef0d0c1bb4425868e1092213c347084d0ef61a283bc878b0d141e2411f8336047a08dc19b02350efe1a283be87870d141e14185832e06120c4c19703113f1e1a08fc69fdb066c7f64f3f86023dda380c0651e7d1a6e19884fd0e021a6a348c33105921a24348502386621a7434d50218a5e100c1bd501f82fe3e82340c71b0d013fa602e8fe8a03b018416e8218a00f1594803501b84a2073a80cc0d9052921ee1a2887aa02f12cc2ef501589620f1206ac00701aa040237ac6fd0de9404e24a83b2a023002414a45878bea161a379c7090de5173e2e78900a01f0f341118f30a01b0e0c1a7500b83c606da798cf31040540263d287b501121dfa803c2df0bc11ea6803878701121ea2803c0810106226a3d9c8b50f65401606d83011ff905be284850505fe05ba801c2a104f60c5c07f5001801205a27ffc4cd0a153ff60cc816e9ff7081c11c4ff985ea17c27e3c00d0a3a3f1a7f6c0fb056e3fb27fbc52106b93fd629083609fe713fc1f34ff188fa1b56273850a82fb13f436a817c91cb003c47244c7832a01ac263815e9fdf17f426185bb0be53fb6240811a9fd70044003435f86b60d7c29083e69fd3094410c4fe7854609da7dfcfbf06a10abe151810483bf0abc0ef46238dbe188a069c0d3000d3f9623381009fc70d0c006839706b93f7e29583a892070e5c02b487b8ace1462431c90310f6218c094882e92073f7c459812512053c161a18f049fc3155c2f04fdf824e048c4624847858e080a3d0c8470ee201bc3d0484780d601b44234fdd8012001a7edc00d08a53f662b185de9faf107c2364fd5841617827e7c193099203047e746378e0618da34ac6950661187e31b87030c3d18e636f86389fa7017c0034fd181f63d227e7c2f502bd3ed62db8fb48dab195436a462189fa18dc38186d88c13182431046558e3619520a0c141000d3eae7d586c69f9b023c0034fcb80ca001a343c01106c10a0e34382829f9304540814fad9f5a0d427e3c3a106b93f161a98fc39f5a0692312c05d000d183630686249f830d3c7dfcfad0345192e325870f0c693ef600580068cdf18343374fbb83de06da7dcc063000d3ede05f84529f6b0bbc2f946ff8dfe1c36387870c9f670d4c7d8c6a71f5f19640d34fad8cc21a9636986a48d0f1a1c7d5c7030e2118ee306863a9f530a5413b4fa785ba09ea7d2c061000d3e8e170827a9f43016c0a74f9f8aba17827cec2e1028d3e6e297837a9f3305fc0a44f9788ce0dea7cac05b000d172e14081a682db133c09d816c85e7153c2e542e785e60bac173884485e720f4179886086f70d0c1bd4f5d9eba057a7c9c139000d3e4615e82769f1f0bec13c4f8d83860a9a7c5c19905f63e26189833e9f0f06640b64f85857a0adc13b4f838a4a06e2472c51f0371152e1aa84d107c515162a2854b0a311a4e3498330916b22d40418081112922d645a807f11c93e060f881f90a5a073a7bfc34106bd1c6638c83309efb0c6c18b827a8ca306a40fc460b8ca20b24305868a8e03183437046078c0e1c027aec4fd0c961c3c36b41599eba056233dc70f0cf53dee15d82b504ed3dde0cc8f768dbb182c36e84fc9ef30664269816c8d7f0bcc35f4f7789aa05b235fc4c50ada08ac1eb867f0dbe1afa38cc6910e361c6231fc63f0c671c2431946418dfa19027bac51d06bd3dce12782189ee314cc28c4f6f85b20a7c13d4f6d8fe616dc3f8493f927e0cfa7b5c2f904f13da638186869ecf159428c4f658a5a14627b1c51b0a313d8617e833e87c3148c29283e08307065c0c14f5f8aae14627aec6510662182c34c4f5b93120cfa7acc9fb067d3d5e2ae8f429eab169463f4f539b6636c62d08db09ea3121c7a44f4f851e037a7a6c98d067d3d2e1d78f15040504760cd848902393d260cd811c9e8f0c541724f45832e0c5c0c14f438a5e146279cc2f51e713d0615982a69e7f0d142b383c49e7b159479e46898e361a2279ac3471e693cf616f82189e77157428c437386860dca2fcc5fb0bf13ce62fe84c90662057c3498f378e1e192a79ac44308493cce27e86cb0e361b522b7c56f0e0f19c4374c7070dd13cc678a83b08cf30b0c13d46058c0a19e2797c3b31e5b3c5410246b5801e001a33ac00d000d198e37e86b48c0719d40d186030cb9196630286628c03180432c81a69e57069c794cf1d0ce11b1634f86c49e4f054c09880cd0c7a189e38386269e4b054c0984f2384860802790c15301993c7e003820b03753c7638386588c231c1c3084f1b8022110c0734f198d720eca78bcf11069d3c5633b86b98da61ae2789c3b106a63c46358869f8e0e1a7a787c3ed0b093c3611283cd1e17054c03b4f0987920d4a354c7090d513c1e37e86749e0b119c21346678e12199a781c36b0745) (q (ReplayFast.packedGroup 6 0x6cc291823888e70ac423c81110c3e02da237c4730a0211ba8bbc343068a139c203517586820d0c28483a2a2e711f42355171856a070c0fb516fa2e209ec7a2cf45062e0624232916ea2e30c6c88f818922df1394213516d890611ec1bc423384660cfa373c6a50dcd45ae02f83fd078145a6299911106f6459e23e83a8a02b14c480a5165879a0ec28b1c55f07fe0f02152c2a5039d458631886a6a2bf073418c82b31ec144e6005915d057a0adc89c81b8a2bb02ec028515b812a02ea8acc22f07d1455e2b38319062643528aac567227a1c041bb837b224f1384893515387960d3a84dc4e9213545461e5903ba0760d4a8a7c56721ae085418a833ea29b13547fe514b89a63ff20f6c00b03da06e28a4c38d069d451e213842508f611c2323c6470d75451600581e3227d450e298825d039d4506268850aa27f06dc17e81b8a27b01941e0513ba016078c89cc50d039940de0059036a26f012408f5135870a0d3a899c1e7039144c629981cea25f138c2738426a25b12bc213512b84320be410a512983d6072a893c47d1ffd449629981cb224608621ecc3d90726142a891c21506260ad488e51218432447410a511f863603f4274818aa1af159c86b511d85f20cfa4d1c1cb0392144c18982189227268c4899117833a066c88b511b9286434449c4989937e054c4c451178016445a868c1970336434288cc19703320b740a3511783c6014288ac19d032e444a7a7c00f0332066c7a7511384a202723fbc37d00b10a6614c87f6902706640cd80e08eab06740cb819b10261d5404087eca22314cc1bb510f8012148422186871efe108c212839f09c23ffa886c47b0da9442e25783c2a2130f241d74fd7862e13940a181869ed7017c2b183c29e6f11fc2e4467b88f63f5a114c2fd1ed50576264870d1e6e19ec2f8815d058e08a2883c0f90235441605180a109d203f418d805b030d440e2b390ff8432085417c823a907f00bc0394797907e01ac0378796907f20fc03687668a8343fc88085190a8216342ce51018aea16242cd50ff8af2151c2cf50fd80123ff2325c64b021d43ee2578424a1f3134c21250f7899a13442124f638aae3d8a87ac1cb039e0ad419f4fc3a1d2230a430c12510c11bd67e183508dcb0ff41e2453b8a76161437a86e4a1e721b445d812311f143c62598148a1df23544208123111143968728840910b205c4488127110943b6040807f20a143ae2b282e3042d43a6480812310f1439e030814ea1cb049444450e384464142870c5111f29437e0338006a1bb10ac1a850cb847a432a86dc6db0ae143662e888b2a1af019410b50d580ca0862805c00b2015434e79683aea1a30a8c07f50cf85020692866c34f0d3e19c2865c3eb1e5d43261a390aaa18f155428c5051a0a20eba862c55b0a31430e2ad90aaa183010c04f4fb19f620d3a85fc603040542f602180bca1771c3434b4f199e3219da85cc09d081542de10f8f1d034542d60f181caa167051400350b19e0e0812857c48d0bbd42b62ab85dea157148c28c50a9852a09e2853c2b90b9142960b48f8705fe0392851c4d305f63e1a850c4cb0979427e009835ca13b0c0411c509b863a062284cc04f0582047a84bc9750a1542562598424a127006c576509180362b92847c01b004a2aaa846c3ed075d422e30d86baa113120408f508787920d4c842c3b1210710a424684248d870a3c13c468b85921264361868aa10314a428c507f8966109a83ec3471f2941ee2978376a0f3255419f50778b8214fa83ac42b18e141ce1459034a0e314b48384f339e661262838c1e503951c6638c85f6a0df198c1d8506d82a201da835c22300e9414682886baa0d314341bb46f98c0a1be27bac3a11ee9418e2339062a0cf0d4c2148424a0cb08f4102506386f2109c1cc9058a0c31094211845d20b1417e15c85c6a0bb19747838202a0b71104212470986fa1c2282cc49f0952142a82bc0fb00ad415630d86a6a0a73c5c1d750518c0a0802827c00d072e3dfa826c52b072a0dda825c24504013dd60068f74a08b14ac8225049803a2a92823c3ed06d1195e32b8330a08b0e541bc50439e520802820c3410a3a146281fc115207b002402b503b9e220eba81cc48d076140de0f181b2a06b0b4413c4293852606ea819c2c3040540c60548074a05f088481447098e120dda816c3c9205710b41a9502983b6068a813c203034e1bde16186f6a04b186433b501584ba072a7fcc2c31f6b0a8c13d4f5d8d461b6c2b94f398402074411e81ca92070454070471b8dba1c82387c223079a15ca384c3eb075d1c0e17082788dfb0e5c02946fb879a0eba37bc27d04f11bb60c88f5c82b306440ac435f86820d7a371c1911e711b8603190148dbf003448146d38bfa3fe2367c5ff1f691a7615d8f608b8717fc2e1415d832205720adc19102b5057e0c8815e8bef17ec2fb40b3832a02ca05cc195017102d60ca80b48227064c089410f8326043a088c193022117be2fe85ee8be717f42f945f18bfa17c2346c69d0d19194e34e86528d871b7c36746ad8dbe1b0a347c6df0d59195e36f86568c8f1a3c32346318d1e18c230dc68f0c35191636986448c5f1b4c31746198da6186235ec6fb0d791a0e37d86828cfb1bec33e46c78e061b1a355c7030d551b3638786cc80571c6c01546cb8e361b2a321c6f70c85) (ReplayFast.packedGroup 6 0xac431c8197033217b440e84c1033a1dec2e7818d10c6136436e84fd0e42183431d859b0afe17dc19191c10e0a229401b91c310f91c1631d860d237d18e60cb85ed0bfa22c2303c54d0b3d17ee38285c28bdb065c0cc88630bf618e40ce81d9024a1d9426d91bb0b9e066c2cd859f0afe14dc2fb88610bc61c743908723097e29e430385ed10be46cc2a691bd106117b60ce81990eca063415884790b861b742f684112046216c136858f109118e60cc8197118107660cb819903b222b431c88c18622218a31cc19903b221740cb88ad0b3643a417a84c90afe066c403887911fe11e41588639033a1eac2e7818d10c6137c2fb87210e461b74811841104da23ec2c788e28c7307640cb88ad033217f4874430d832e22b4186871b11e517ae31c862308ee47020ecc197236a17ac09181d908f2230443cc509067a171a26ec197060a1c6c45141d9832e17ac09185cf033213744408863236a0ab40ce819702461e1c138803705d206342fd830b03b2408c19881530e46188c05c84ef0bee15fc2cd44dd832e17ac09191b509ba0aa415888a311821c6e284905e89bb065c0cc84dd0616218a34ac5650bc913762f5812310f206740cb87870b9e06340cc869504da226c2cd91c30afe163c45b88bf10c6105426e85f7236e1c6a34ac5eb0246065c8da819d0f0e063443c82e90d2a18dc1988623238222dc8e1c5510b3d470601c8415237f044c0a980b890f3065c2ff91b3118121de2b185188bd706642f5887883b300dc13881d9022517ae0cb819910520c248da82eb237e21dc15884790bc606640cb85cf14f2218c2f585370b3d17ae0cb81991052137c2fe819d0ede06342cd857f0bee1c7439087230c0e408c2e1826d0bd6213c36e858f082221c28dfd1b50a120cf42f185c90b9e06640ce876f033646cc2a68835237b016401b893090bf065c0cc88af024a217a430c197033221828ddc1970332066c3e381250fc546e643b8123118146de09184c9118546d60cb819903361fbc09187d2a367153c2cf45cf832e066443191b32362173a8d9c1970332176c2e98fc2a363065c0cc85d110c3218445851af939646b649e83cd13a146ae267816aa3530b3c13c51a7843e068a8d2c191032a063c3ae804b103d468e0c8819500e1468615e80d7233f121c08f519d84a2072a8cdc1372333133c7c3519781fa13a40c3513d8ace44f28cac56104b208628c9cf9b224e41ea795cf2b0405463e1458278a23700341ad510d8db2196a343c52508861a1a84bc39706f13f9616e86c29f3300047cc483f907e032a7efc00b0c4929f6258842684ab095419f4a7184f20acc13d4a6f8a020dec7ef837492bf43dc213910d084924e62af83c48cbf087c79081a70c5a197a482c225034523c602c88d380a6002c0f9489f8b52257a43fc5a91305203e2d485a514f9203628390410a32146c1f4480b833a065c04f48098b46258a402c509033a066c0288059001a0e8a400c19d032e0ff404f47ff94e2169c53747f9930a168c4c0476793b6168c4e9474d8bd2274a32ac1d31f81192e2ea85728c93065c0cd8fe48b1329a42d18a62863f056c0bd86550c910bb628485030a0e425c216897a83b318dc34a41ad863e0c84325815e818f0bd42f740c58a12140c2998470818306740cb80c50efa066440f80c111e2227c063815910fe070c44a8001013a01f449940c5818e03ac49c8199033a03140d68766818b066c0cb80c701d624e407f82970b12252c000833d033a0cec19b880d02b201ec0178933121a02740058059001224fc0e18935018a250c33281c0835b434406040c58d3e3c741a880c5034905660ce819b03a200dc02c890c818f066c0cc87c9018223c40cd8801033a1d340cb87e5101a1ffc0e380c7037a140c868911b12be06b433d81590622203a0d6c19b10160de422d894e82b3066c2c4894b101206b40ce819b0e9a03044788801032e1f9440687ff03861fe41388059121a0cf40cc833b066e24d400780e3127e09cc0ec8805024624d400789050002065c0cc833b127a05640a382dd05da0bc4139823511a523c60cb819b052e03fc49c8197033603cc07887e4818306740cd89430182016400d890c901b00040ce819711e106b621a895c818f066c0cb87e5000206640a4880d024a24f2060c943067a0cec8c7893501820a5c13b81ad052903060e88001033a065c0cd80c10e9a1f9406388f1847a01fc04e8932818f16244a5833d06760cdc00d890d001624fc0e0866b0cca1a9478e8351018e0692060c1d10b12252c284833d032e0cec28383370336030c06086f5127e002c0d6890d11e2042422489390202119c8c8c029129d463e19e800f001207c22c4c00d121a0cdc19e833b002624fc8c781d103a616244a1518f801a24340088935231e0424006890d0036446a8c7c00d121a004c19e819b0ff207c486880191271162619b833d0676004c49f8011037a000c0cd919103b6255c296851d0396463c4af85190b1225642cd8557101e17d44b1518fa31e24d28c8c93503361fe48c7c1092235463613980fe871b0e341c1891ea3170b442f05189856e07328c3c2bb056607328c2c38d0b820d44373853e91cb0a3c4725183859e0cfa8c0c05b02fe407c8bfc14722fb133c7fe517b873a0dda8bcc27705ee09ea840c51b2101187e19c82b30372))) (q (q (ReplayFast.packedGroup 6 0x2ac28485030a0e0cdc03c817100fe02044de884f10e2056420682650816192486b820907b6112c4b180a91fba1a5a0acc0b30332065c414819d0ede0204438807f0b1e213a091c68d024602d60cb81990bda1a3405980b510b9048e0cc80b310ba0bac2fe819710520c240cd87d3015615ac284833d031a17c438b9023021f0ac42e38652818b0664059885d032e20a4184819b0fa606743b785ed015615ac284818d09f213cc20990f30af61a3417380c50be21c5c81182ad05520ac441a88550ca6153c85340c58bda065c0cc80b58ba6218a059c5ed015615ac0ce8197016a46d40918787021e05640628321058a137432984790d1a46dc36987110e2618dc304815d022604440a9801f016505762f680b50246065c0ce8787236a043c0ac80c5064202ac2b582c5236e1a3436987150bd622dc183889b060a228c0168037110215448b84159832e17b405a81230bfa230a087c19d032e17b405a81230f0e02ac0cc826f110a15ec45d806b0d1a178c1c88962818b17b405a91b5018a11e443c8652818b065c2f680b5024646d406282a90562228c38d8652818b065c2f680b505d2063481186930e2e031408791b70d35043e2f680b50246065c17480ab0ad613b434683910be103160ce81970bda02d4091878705d202ac2b58199082643cc2bd868d110a01a40ae40b5818a06743d5810f016a235c034895c821f066c403810f0ca611e42ff80c505ea06743d58197115a17b4055856b031a066413788d70af61a3447c8863099217cc20984df2175043e062819d0f56066c4038509067a1724179854d1196016401b892c818b24040ce87ab018a235c034826f0336201c0cb88ad0bda13240ac865308f20ac408780bf0dc605cc0d6410f82b2194c2da88fd0b6e23bc0cd88070562043c0ce87ab018a235c034826f05ea17b4055856b0a120cf419d8507052a114c0cf8355045623dc2f5867e82b306743d580c511ae09bc2fe82f50336201c2f68509067a06342e4830d05e6153446588f7055a17ac198410f833a1eac06288d700d2066c4038509067a23e408786530b920bcc2a681591195043e0ce87ab0826031446b806904de0bd40cd8807032e22b42f68509067a0cec28385b70b6a11e415888ef11fa043c05f829508a6067c1a486be821f13242fe86e302f21bb2062c2f5033a1eac0cd8807032e22b42f680ab0a120cf419d868d0bfa132405a832b04e2232c179857b0ca623e42db8479082601ac47781a9052a02fc0af86ed0c9a05d431b810e816b1a34264819d0f56065c45680ab0ad6140c2bd88f9082601ac06286090d7a02d41ea807900fe02041d588e311f6163c20540c5833a1eac055868d0af623e403585750af217f417a819b100e1cf4284833d031a0cec283864f098e3f3c05f80c311de0a5447e822f035206bc229844d128e232c1ae80c5055a15044a1860f047e238a17ac2f512011a5e498892f0bea24aa329c5ed0ca623fa346c5ed032e06647e1466d845e084a329c197033246e231cc19703360402303c529208117b60cb81990296274c2d089d689df06740cb88bf0f7201fc475449b8aaa4202191c33704be14c413240c5868e09ec28c8427054603120ecc1d90bae17443d741d98f5a176c3dd410d8d120b22055c0ab03b2065c0cc814b09de270c4e8819d0676141c49e8239044604341f391af0f3104360cb81990296076405584ef067608e44e889c3127a088c0ce87950f3a04342e6876105d2130419184db06120eac24d86d10d1a0b22086c19d13b6175c3cf40ab83b2065c0cc814b09de0c8c05591ad1396043402f85ec821b0f1c1e1856313b6270c4e8819d03320cec49e823900d6088c3d088430ba22112055c1970332052c0ec89d109de270c0558223127902ae28380ab07ce065c0cc814b03b227442778323138617b408685f68bdb01ec4b4410d80be06740cb80ad847a0272055c1d9032e06640a584ef13860c8c4e88907031a0cec0cd893d047221043fe88df11aa130426d830905d217b44e586070b9a3dac24d89690da21b3405580ad0ca6408c34b810d02b5181e4ed85d711c117b62f6830f0bef08042e7c5cf0ce117b61d786b10b9f1ba42b844ef8332065c0a581d913a61a542d189da88ef0fc4122905087230e442eb85d311890e4686c88ac861f08f40ce819707d60c3a191c1d9032e06640a585e313b60c8c46188b10bb6231a191c1970bc607640cc814b13b61d344e8430f8146020c4b441df92ee00a44b741d983b2065c0cc81df09b2218a0efc1d9061e04a409384770646065c0cc859f105a0bac25f85fd0a6e06743ae819b0f7a173c284833d031a1b7427e86990e2a19b431d86ab0bde077c40f803907220d2427785c7105513be0cb819b03321ef42848507056216d40898fb71049077e23b81970332167c4168537033a1d740cd87bd067a0cec30391c31056205415885b7006e09c40ef881b0226067c05f829488ef065c0cd81990f7a11dc23c881f0c0e20aa191c30f032e076409481270332166c41682eb0bfa15fc0ce875d03361ef42e7818d09de104420a8823103e163c3038863103220ac185826d05621c62187c1d90b9e06740cb818d033246ec2f6881d0ef618e443c885f05620c8c27784111152166c2c7857f10c6224c430830f04da0bd438c432383b246ec43c885f08f2) (ReplayFast.packedGroup 6 0xa0421a87b89153088410047b987961ee2451cf39234d226e21a8c7c9127393c28d8e4a910b30f428d8c3a9103443429e487d879221b243cc245040921d6200850a90e31984436c6a50d721c26384834e90cf12d41e148638b4a3582430c22507a2054c3d5835290bf18dc1a9485d8b4a2eea42dc25d03f20136810840304ba450c80a9105009a0dda42cc31904bd215e0b280e290ab168473a48518b423b82427c3cd1e1a422c1d848498b4a3b02422c5a51ae9210e18b81868dab1b5428e85211dd920a641485230a3636fa420cf11201920f6694851b1a4520d60c88193019120c6702851b1c0120a66e0851f1dd9207e71f851b1c81201e652851b19452006760851b1d8d1eee1c18e348f733c848b083528f5f186433047ad8446080a3d5d05500ed1e8628d8ba28f3f08947d7479d89d6061a3cace730a3a3b623b0cd750a3635e23a6ced90a363b7a39ec3d1044a01da399c1d5234d1c8e1118f0a8e43087c2e5471d8502197a38dc5a516911c662d28b368e2f059c17d87158602085a386c42d08563292382c3d120191bb66eb822516c91b8e0fb81b28dc3009c65c46dd84423caa36dc2210cc219dc79c81a28daf008c0148bf88dab39ec28d8e788da709f40d246d18a1e1434128901b233a448c7f445498a9240520fcc1cb039e0ad40fc46cd80a601441be81d11f8115e62bc85708d8b10ac7df46bf8b4a340234dce9f0a363a8a34cc5a515e51a5e2d28e8e8d271694687468d8b4a34ea33fc4351dbd19ee16f82168cdb169464b46538b4a33c2327c5a5157d19362d28afc8c7716946624637a1b61a8a31ac5a31ce518863108edc8c471684774460f8c1e3baa310c5a71db5187e2d18ee28c1f168c773441d86a61b1420e460d8b4a397218ec31d030d17fe249902d079241bc35145fd8536073a2f9c4e3214117b628782d504f60c6410c45eb857a12047a445c588f6114a2c7c1d1034915e636d865c86570c647b0431186220caa2a8c3130aa11536286854c8aa30c54898454f85f605aa2a6c45d22da108a2a0c6d5078913f627f850108a513e628785de89e70a0462044ed856e046a26ec42309ba109a26fc19b0332037a26ec4cb08a5056622e839902b11366897840689930fec1e291930781131e1218c08898b0e642308378897f132c26883c288ff12142e2447988be108a228c2df04f1113e2578271089b257c1e244138996142a1ebc39d06f10f5616e827887231144282844e8663449c1e2432b977210d461a411d9e9204742408372864f037c7a880e686431b6c3514311885610b45dd430d8626460a185c52b20c50c260f19138860b01948a742f580ca440a179d12522610b9e15a861e858b093c4d142b18ab619b2058c5210161031e26480c6855b0adc88342a989c219ea138c563221509be02e91148457088c100420980ba444a0d6c2dd21cd05e61a386e0816b159c05a41778636465a0bac301229905ce02e919482e3017c400415f8a660dea0aec52b22f5056629983788253018488c412388fe417a089c06121d504462b390d4821f122484c40ed8a4a427a05cc4d3200902d603283c281670d0c7b840b187b63f8a057d18704ed02ae13d82f7052900e61668254806f0c640e1825e805f065c0cc85ed10c602bc2f6802f006e049c0cb819b033204a43de82b108f206743ae85ff015615ac0c685db09b20c2c41684bf05d617c438a87170dba408c209826f104215ec4424037833200bc2f680b3024a136c05791bb08f217fc055856b032e06340768037106202d427e86d70dba183431d86bd0e2a00e441e80b910b2043c0588860807303b40ce81990eca46ec15884790ad60cf419d88610d9e21440d48295017e044c016803903f2154442b40b9833a06643b2850904de01b405c83d7005a00e41a488570aa20ea2087c0ed0ad606642bd82e70be2218205ac02f0bda02cc0928199033a1d9405791bb056217fc0558197082621642bd883d04de218c18891b1016900de05585ed005e066405791bb056211e42ff819710c200dc058c5d110c500de0928199033a1d940c691bb09b603b4058841310b221842bd82e7006e09c42b580b50be205cc3888637022103b625f8860816300dc13880b109fa031630680b6816b06740cc87650ad60634279841310b215ec173886120461c5c2f840b38bda00bc055819d032e06643bd881d10c602cc8d88413114e15ec44285e300d2258a059c5ed005e065c0cc88632362136440e84c1015e46ec23c85ff015615ac0c686dd0e2a1b4c43040af8bda00bc0578127032e049443c88ae815f00bc2f68879032e066442f8129105500be284833d033a0664059876f005e09c441a80af05e6194a057c0b3005e06640ce876f015e09c441a826d109e0cac0cb882903361f4c19e833708f202d408880e901da3e3442a40b5816600bc3468199033a1dbc1378843015615ec43684c5064e15ac31a870d016a17c2058c17102ee188408840af833206743b78271106a09b4427819b0fa60cf40168039016202bc433855103ee167412e8932805f03140cc80b3033a1dbc091802f021e02da017c19b03321f4c0ce802f0edd043e0cc80b310ba1a3417585fd032e20a4184819b0fa6142419e818d0c46043c19841238bc6065c0cc85ed10c6048c05a80b30d1a130c43a84c521e620a40ce876f0e66)) (q (ReplayFast.packedGroup 6 0xb4c31e87150e5e189405d471589a605a47fe806105f6001c28b87148c7b06440ca818f0e521d7400384d30c790b4e0ca818f001a002c022803f20461dcc05c84d30eea1e2487e900120aa0bec169877921ae0f940d0877f0ada27ca31fcfed032a063c31f800d007e20bc3c1481d832a063c26a84cf0efe1e1c34ac34b083228ca31fc191032a063c31f8783104a1cec025800700c2017440d881c8c7f1a547f68423105a3dfc1b0804b0c7d20be211882c90373fb40b484cf08411a567f68195031e144431284231036018440e837d009646943c1816702d20bfc17d84cf0ef21dec34a87890f0e16ec2eb8a7e903b2074416911b017618fa416c82d1466266421a8a6c905b20b44c7842f147520b6215842d133d20760ca818f01761e0a40dc511000d18fe0c88195031e1ca43ae800709aa18f603081688c53185431545b786020cfa0a0cf8b04f104f6299890081bb037450e85a5144904be180816681bb0a5c09e8141138204bc144828d0b6e18a406e9199084918a60c98191031a063c3de831b067d16de0c98191031e035c08a8423084a269c22a848d01ee18fc096412f828204f40048279025e109407382fb233104be09e81410c5228940978427024616da097c48d1382063c0c88279058604bc31e8611103625c400490a301be045400f89a6903700241a38191032a001c4a2805f00e6288450c462984f200240bb842708463f5c851811501bd050609e8009068e050413c9005084e109451281230b6e04fc00345b78322063c2da80d1103620b42db882a8b6b064c0c78f6d0fc1050609e83470326063c1398a250a9e12cc51581410c52037406784230fd61fcc09185b50fe118a60c8818f103a20b42e9882e828300240a0454f84e6109c21280dd0296053402d911e827b04f413e898b032606440c78297106a18a4319854f1426108c21284551fda128407b9055134e03f43de4a13931604f413e88350a9e25143158615032206340ca902d096212ac2508a1900e60f2c509843b0a15415617f8ffca05b153c4c5813d04fa20d4314863304e6064c0c78297084e115407b89a701fa052c313c2ff2295153e4c5813d04fa20d43158641032606440c789c1025a1234213842502ee3fb43de82ff02d504f60c8818f04f20b0c09e89c1025618f4313902d0a9e133c87c502d931604f482a8177205941564c581930322063c3de8fed205b108c2148bb8827b09e41a38703145604f481681450286408c003502d884e3fb42e8413d84f246a409e914b0849408e0c98191032a063c3de803f0eb93f2e15b8fca8ba3064c0c887d30fae17443ec5005801242ca510c18d07960f34509910f14413e261598f8886570acc33d832b1e793de606f8f7901c93f3e161827896033f3c5808d129fa314ac28c4b01801600645804fcf9fce37e4005801b16013f2e2408fd09f87035c08d4fb7853e0a8c0c34faf853644ca7b9c56700ca0b547b945c58b8a10927c1c0131f05150614f81c8897f12fc2a04f9b80ca159c10a4f8d85363e3413b4f418de6161a6f1c27b1e8209e238ac0610e2a051a637cc6f1bc6379c2178c6a98df3e6c83a8c6e9f3710d42168dfc9f1b0a7415e80fe9ee311bc236847d06ed3dae0a3831b04f51e7604e879d01413d4611d855b043105ae269816a9e730a8c0e44f1185ba01841084eed86320cfa775c1e50a3e06d48809070889b144c22683c28a8311ec2a04ee9899611ec270850a9d7b3af47bf4ee387960ec275ec361224e109275cc4e30a153a5e7bf835d08f645026fdc241048a37ea44dc42b113539e62d48b7a9c9f16ac5d84e4b8b4a310243bc51b10ed23960f788e49b8303648a6485b8a5e216a0f4c05d03d12c2e2998b0a90ef0d1443b433180be0cc2227c563089d2fe628f8bf8845b003c1164dbf868e3d9a33dc5650cf51bf600686fc90cf018c43342d380c20b4a262c52b09890f5e29583d69a470d147e5404d8a660132179c04103f109be137805d05e532e61fd8f9a8da309bc36848fd8a3e23f20f4c5650a5a07a2652c3431fb9328e7a485051f0d327e2ad8fe8992f002c0dc46d180ba1b425fcc00311f9257e02f83fd12bd2c2e0ae839d03d600245854bbb868a3f4a16dc3fd06f507a613782511fd2467410a82db03d24472162d145222e078c16248678ac6219a2c7c27d0b1d0b2e34482ca977306440c980ca858b0b1419f48fd8a5a23f25a2c52d03d64672169c55b04620b4c10b4b378b4a16a46c04b0b8396456c02a404d88064084026916706ed29e61208c3290b7165c42d49db87360dd24ebc4b9005d274e0f281b693a30f2c10f8f30937b0f2c5a245798af2068a4d1c1a3037e0802384c6a70d761c224afc37706620dea149c5a90b4a372a116c22d0525240688b8900866305c41fe833122d5241e24a83b09203451485a81e3039a06e418c9187067d23fe201815c8e130f2438448fda0e207940dc915f036d23ee8c38f6085e7094417944c98abe132247ccdff0b4237f247bcd1d11e7168468d48ef9c8e168472248eb973e16845ce461f8c3e3b92311c6231dd5238e65085a1193d237e6b885a11ae5183e30785a10b4e3ba246bcebb11ab168475c48cb9d7a168c75c48c79d2a146c74b48c5885a230e2498f129183124c1e48f12917f0bec0b348b787962e62458c5a1161522be43e86da915b) (ReplayFast.packedGroup 6 0x6540c780f70e821dd418080b481ef00dc02f8001007207ec0c9818f011e03dc1808f3f025e427411a816d05ce148c7c585e3026e1fa43f387ef0fe61f8c2eb8218826f012406781b881ef00dc047805f0002064c0c787dd056e012c7c580f7022713540b483e301a20d7a07bc18f03261f7401b805f00020a5c444813701ee044c08a816704970bfc13c40f7831e03dc44542278a4a06da09bc93b13920f2c1e689c51fee273a089c937135e0f2c1e689ab1fee26d207bc027004a03dc8d1894d2222250207bc1930322063c30986170c66190c07b812d08aa0eb41ba8a4281bb00fc0034037817600da05cc735000d00de05c8195031e00dc7f6816702d21e1417f84d3099e1e243bc878310361e1c2dd841914d900de0ca818f01ba1dd405c82b7007207ec0048115019e044c01b877703fa3e2c3bd4113831e06543bc87750ee606cc31f40dd817200e418080bb016b07ec27a832d065206540c78167233202fc06780d10f0e1de43c187890b7603743bd831305ca173405a40dd8b7613d419683290bae02d614185ee808b174c0b3403981ba00e4022805d016a02e60c78193032a02ec3a040b5816a0374022805d00c2019400080390326065418d818909fe139427590a5214602ec3ad85e300a61d5c3a8874b0bae152c53383ad0e9d02d606e804500ba00e40c981910137065408940458072037427d832f064a13c40c98191032a011404d80b50e561cfc05c813700f202440498fdf0c4a1f0c17a87cd001a0f943ec87cb0b02092c34286ad07ea0eb43e9859b028605ca09bc1910326065401c80b5022702ec39f40b9808a05dc0c88193032a00e405a873f0136037405d819103261f440ca873f0e5602440498fdf0c4a0bd43e6800d00860f943e483750f960d944a68a4b079a290a05ac045063603740c680b5026e02e4004811302ce024417d82d2817304dc05a8045007203740c680b905f6059c7c48f7881730c6c05c4137808a02d40c680dd063604d405cc2cb05a502d604d8045007203740c981950e4a02d411381370eae16dc312800d017116de022803903260654392813702ee16dc00680092002134c2fd45b78072064c0ca8725000d04de09b84cf04634004003422781ba00e4022831b016a064c0ca87250136001c0068113026e02e43ab4113831213fc80040b9832606543a28113026a1d2c86b875b07ca175c3a7856d14ed02d604d8045063600e40c680b5017108661d68a668173014415a85b6816b0c04005823a8137011418d803901ba06342ad82270432085c118833f05720acc15a85c3059602e404d800900a1026e8cd8193032a1d5c3ac874902ea3ff43a780b509fe134c0c58753013616e43a883ad14c102e601c8193032a011418d80dd044e156c10c82170462063419f82b50b860b2c392919b01fa3f74028800d017217ee210882d0ea5170e0c98191032a0b2c39f422781ba156c0228039032606440c68195044e08c47c485fb0b861cfa2fdc1350e2e174e851800901c9170e022831b01ba089c0c68231067e0ad415c8f89045e00e40c981910e561f143ea87bf0b8605dc05d8093000e06440c987cd0fa213ec27b832d005a002402187c906ea14e41b28991071e279c140868f0bf5170e16e80dc844f03742ad8045042a089c165c0910175089e2b5803909ea0cbc1948193032206340ca873f0e8a0bec7c58f8905720ad43a487590e860684113867d0e261b3c3ad4045808a0b2c2b58193007206440c787bd05f606543a080dd031a3e2c7c482b9056a1f843f887db0ba61f74117863d0b8614dc0ea80bb0b3a40542da8a0a8b87064c0c787f10fc215ac27b84f5065a1fcc2da86cf0dfe170a31ec5b513e9174e0c9818f09ea0cbc19481a1044e19f438986cf0fe50b2e0c980390322063c3de804505f6037416587e709aa0b747c342cb807201140c7819303221ef417d818d05961f7411d8f8b1f1207b415c85b50a4a29d44ad83d114750b2e01c8045031e064c3f981910f7a0bec0c6856d1f163e2415c85b514e907667c990a2808b00e40c78193031a03740c887bd03b21f8c3fa80450ab6085c31e82b905661fc43f082cb031e064c15c82b30ba50b2e0c98191031e1ef4180856b0fc613d419483250b9a1fcc2f186cf23321c2c09082ca808b064c0c780390fea063406e81910f7a07643f180450c7a0ae415985e10326063c2e9c7f30b6a174a169c2190422143c2ad830104760cfc15981ec83b30c6418982190ab601162b0859a807303740c6804500720b4c199915706320c4c0ec82190a2e3f722e9c5d314fd0766030805d017602fc27b84f5065206440ca818f0eba033c068816d1f0e1de43c1878709aa07643bf87890bc6299c2dd8961079610e47d585ee85a703741698045032a063401c818f03221c543ae8141819e0adc0a0463f834218fa38ac05d017518fe4d0801f12d50b4e0c680dd008a00e415b8191031e0b4c28b872f1f1618f62db821685a703747ee804484ab033c13c4039822a0c6c01c81830316139403082dd04f2033c0a640398636045415b805d05a618f401c80a109d61c540c3403984aa00e4146827885a7002428b8624808b0adc0c682d306360ab407c85010316061c38a85170c7e0114312471580ba0b7413c8f61042d18fe289919d054d18f602e809122410b4e0c8818f0c7e)))) (q (q (ReplayFast.packedGroup 6 0x3eea01fc5570aba166a01cc31b0206061201bc3451f7100ae01c831b00560adc07c82a7032a064401b802b016a00e402481bd01f2024c003800d001200fc7f682ad090e20bc3b54093863601e427d832f064a13c40c88195012e026402d808b0ec605dc0c3876d0ed2139421387710b02093434286830d5a1c7c1fb85f908ae116c4d940498a2a1c9c0248091039500e605a8037032206540c7875d20461cbc01c808d000d00e60c88037031e00ac0ca875d009220548d2809b031e064401b80b5204606543ae872f017203f436080370322063c40c802b032a1d740248815016a469403c803909f613dc197832d09e200b404980f70d5e19bc0ee824301a20fda07ec18f032200dc016802b016a408c8d281950eba012440a84fb09ee1aac08680fd104504360c8818f0e5e06547e6875c81fb024c07bc0d101360e3a068c2b706c60d9441380fb090211c423782a709c20c4c2128fc304f102e67e68822816b00dc0c88195031e02d405d875c816b00ac07c831b0306062c28082ad0012447c09084e5006e13d4194832509e206440ca80bb0e4e1db43b8876f000e04fc3b285db0eca0adc13c8fc30d1610643b5409b8a6e14e4415848b214d024e0e585310a5a1672022c523036d00ae0c98191006e026c0c88193006e065439f818f0f7a1cac01c81fb005a01e4048809301161f0c3e6804501d203f47ee80070fa2002c02080430f7e1f241ba8365129a26444f3821f0f82468c11a82370c2e0bf42b5862d0fae1f145dc81bf00561c2c7f74045806e06440c9818f0f7a065439f80930f9a02443e1808b06361cac01c818d008a1f040fe87c71fae02d419f82cf05a2001c0bb80430fa217443e4837506ca294a05ac191032600dc15987c5008a1f0415a87bf0342065439f818f0f7a022c395829b0172001a022c03903f6011419c80b4808b00dc0c88193031e1ef418d818d04520cfa01bc0370636063402282b305fe0cfa067c00b2021012e0998188808b012c01b8f8f04f204d402240b98016277401289a0816b08d400582e6809700dc05a804b026a09e205ac0cf02de0ab2025c037063603e40c384ff02d2033c7c78f86806f064c0c7804b016a002c0ca87410e5a050401b40b5807200dc025818f032607ec05c87dd016a1cb47c98039006e012c0c7819303f602e43ee80b5032a1d0439680bb026e3e8205cc301046902d60c78193032a1d0402087db00861f94004800d0002063410c80b502c60bec17f87e3029e1f840fe81a10fbe261c8ad87e901721fac77487ed06ea0d944f340b9831e064c1a5842d0fce27b425883e2816b064c0c781950e82010c3f2800921fa453426987e706961faa025c0370072012c0048161019e034407b80b504f204e405c40f78096063c0ca8729006e00247c98255009502e60978007068a0d041f140b583f603dc089404b816a012401f8037007207ec086813b0172012c0d981b90a46427205cc18f09a63ff418080f70171012e09d810d016a012c01f8037007207ec0b2911b235245320b2cfed031e05947fe83010e6a223409b8421105905967f684d5099e058c2108235031e223c443888911221a54446413b856e04ea086c2b7021a04ee17f816f0276046a0a0cf95017504ee0c682a1067d043601b91a9016a00dc01c8ffd229a134c09780f780b602ea06ec10d0e1502d615b8195031e02d43bb80f701b904de09d800681bb0c640c6833e816b3fb401b8039032a063c09b80dd0efa011c05a40dd9ffa134c8a6837d2236037209bc30105f61dd40fe877a81bb063c0ca87851ffa45f426987830842207205ac18f032a3fb43c28729024213d419484f11f261dec0fe81370eea018c09d830102ea1e1c7fe877f09a61e0c21087890832175c4a98a5709320f34365870b0be1013e18982a6806f00e40fd8037009e02d40898195031e059c18087750e6a0372089c18f0012033c05c81370602012411c82350a4606e205ac04f006e00e40fd8193031e1cb43ee830102ce1ad411a404f806e064c0c7804f05fe02d43968fdd02cd02d617f80cf02cd013e01b8039016a013c800816901a204dc025812f02260d140034137832a063c3948006809f02d401b803909a6135409b8165025e013a09bc4d509a602d401b8039032a063c7f6881b025e1ca43c18785000e0034023881d0ef904be10d818f007e012402581b306b60864097813706961ce400341378e76001a097c737000d02d601b8039032606540c787410fc202d43f181fd0fbe0c648ad812f0282134c26a87eb026e1f9a0a0c037031e064c3968230826f063c0c987f30e5a15b47f7870b0e261b2c35e8231078e063c0c987f30fd213ec27a84f102ca133c1df87ef075a175c4ca8497085a0f4a097c18f03261fa40c68f7723320cfc3f383bf0fde0ae41d685b514c102d617d8044806f00dc01c8193031a06540c780b5025e1d0404687df03fa1f8c17d8f89008904be05a821b006e017c0008039031e0adc097808d0092012c7c58113026e05040b3816905fe134c0d9835b02da08641a588a503fa225210cc949043e278a0b6c8ab03fa226209bc89703fa229a097c0b5009e03de17d824a809f13dc27a832d065206540c781671f0e02fc06780d109aa1de43c1877f0f1215b42dd8fef0e223da43638285087206841a58773009e1df205ac0390326) (q (ReplayFast.packedGroup 6 0x6740cb833b1e9e434420c81e5027211c411c80010846109c291829905ea155c214848d028210140ca84dd0372028c1ae827d038e0f1c13d82c3065a3cc409b89b0835704240d58503032e0664283823b0972016c7ce423b821206ac19d90ad0471079619d83430a660c020d5c503032e0664283832f096e04ee02d81488213021408485330686068419d83370276072c1e98264827704ec04281090a660d0c86881a1222e140c0d581e5000e0ab4205911106fa04dc0ef8019123224bc493892b125a0fc412285c10a7504de00c89228213021486881a1033e0424489801d135904260d08f4f010a434409b85090a0611c42039117004e04220d4c92f028b16a44924109923e25dc5288993148e042422c8754826f021486881a1222e04dc1fa413b810a4344142413783423d3c2848507010a434428184710846109c203813b08a614941a39117043606740cb80070282051428985310646065407683c703be08ec0d4813708b622f43db807f11d104de09b89b083532994514847714f5051619b81cb055a09920a0c347010a06840d4810d04f2051428c413b868e434488b850906760cdc00983a504720a641329071028204ec0ef4141890a050451742998a620e3a0efc9670032244209ac53305e902160428299026a077c4d6802513fd077e0428299026a00a423741358a12140c0cb819b08d60402042c08514ca1684531408587e61064284813503423d3c0ef8529067a172404280010532086c0ce819706760cdc0cd8497054e040422a848b13f627fc7ad8a0f137e250c4c4849900a2014c0d4837d04f20b0c10186730cee1aa430c864506d201dc1d68f24893328144ff850903320e9c48b8387141a1704434449787e6106409a81a11e9e077c294850d010a000414c821b0a12140c0ce8197033603fc13b827b08e209f40d482c30846109c02884dd085212341d3835d065a0f1c798448b805204fa242c141146e0e1c48d43f387e60214000832f20fa1fe21f9c29907e512060108a0088330b84259802e83bf0a640ef83f38042008c4ff423b87e6291411d8a4c87e70fbc1f98a5c83bf06740cb8503080a0cdc13080a303bd04d60d0808500020a640ce8197033604d407f82770352014420c89a50032245a20cc02907eb26b4169c019123d05160a285dd065d04d60d08085055a04d419e83370336065c08082a6855b00141fa41358532086c281819d066e10141309105026a00a42818405140227ec1568a08826b140c2028a17148a0ab4526408585321424281819d032e066c09a80850832027440585910b260404169846a8833106414c89ff08df009c4d24457866e378a20cc299005200944d642d3868e0b4a042c08512f20a640118a44810b106414c8503080e0cdc12f816f010a0fbc222c02113fd021610d8085088a01f48284445888a111e0cb8199109a01fc4114085833a065c3d380850f01106614c8337067a0cec7ac8029142d04d614c8503080a202c09a8a17004625ca09ac50305321014405833704c2086c0ce8199083204d41568a4d141225fc4ac83ef0482111a156c135066e09840ce819904760ab44b789330486111e426806b0f4d0ab619b8261033a0664156884d0f4e11160358439a322250a09ac13512ee11dc5264419940200844bc429986760a6411c438586863d5a165ca3f0b5228d214cc1a1070a0cbc1658343067a06740cb833703363d3c17a852b0a5e29cc1308a09133a29ec010897f014602741b683710002014c080892b03ee0a9c4db810903ae0a62197c5030676141c19b832e870b0b2c1a181a1067610e420c838488730b2c1a181a10676008450484198a5e0f4a1fbc52f071d0fd61c7833b04710f4e11c838f8aaa42aa1c6c19d032e100c04f4385833a065c19b826112fe0d9602d809c8697283c2d08a0c865f0b9425e802e865b26344e18f27128d0ca651485a9143d0c963248182860308e417ac55721550b4e0d0833b215608e2165c57f068606842ce859b0a5615d485542ad867a0cec19b82ac8573065c0cd836f02010ab612282491eb10a164dc85a11375065628480b303290a0e2e088ec84ab289c2d08a28849706740cb87a909dd08ee1f683f112ed08c678c820084333c1c7e782028417260421a896483fb24b42d0892e83bb280c2d28a0c838b27dc2d089f8837f140c0cb81990a0e05240a382e3096d068619d8234832b14b41d341758a06141c105806113ad04b60ba83490a0e456419d857b047501ee0ce819902a601dc30b8643025a01ec0438768832725dc00f89ac832309f426f418f949e168c16f8a5482db05b40c1418588563f120c1c87f12f505d619d857b047105be4c085a1130505b600b8021122d059e1a290aa827706740cb813a82cb0ffc1304161833a066c029414f88a610920a0c38d124e0e14524413f94a21684527413b916a04ec3d180890ef904ee0ce81970f6504e6281819d032e027404f825d080904de4db89a908ee259a09ac13512fe25bc12183ed20a104d61f7847720a209045044133833a066c366412f888a111c2854113850e09da086c1c504ed03f613d831520063ce408a8f8081f30ec4331862a81ef0f2c78940d18132046a05cc013223a06ea05ac427084a11ec27384708137172479b84850845026624084870845025e2438fc2812711f478140498a3e) (ReplayFast.packedGroup 6 0xde528894f005e00dc01ec5a714a900de2468a2f0a12140c0cd8197020211ac1a380030252271c2b284af007a00dc26c8a45000200244bb83cb0cf6264c10d807a81030cf419d86490102000404483250352329400590a921a2000c16f80a90042280a054c5a90b562a02044c001032e066c08086490686000c0ce8507101602741b58371018205c40f28207041e0eb428c835707c502060cd8197020219241a180030252140c0ce85071a46001c25c805d02ea00bc16f820d0102058437e836b07c605bc19e833b066e01fc125907912a212444b140818c9206a201ec509033a066c0b080510a8a0e8a01bc0030a0606740cb805d1016027412c8404800700dc8688003087100de001864908b1000e01b85090a0606740cb8507066e066c01e810121a20204001809d04c20e342358347084a3f747ed8006800700dc01790d10102065c0cd80ff04e6040400185090a060cf40ce85070002058402884df03e60e741d0814e8107065c0cc813a8103020448b892f0052247c32481448103006c1a5403d82da00f448890d1003625ba01ec16d0006030c042803701d20cf40ce8197031a066419d83370336434412f81f1007a24247ac891913c2074c05487910ebe1d0c3b9878d0f161304178812509b609a4123831f02f6042c32b403d80060cf40b690d103e20cdc12f81330102030c0428037005e0b0c0ce819b0106277c48a8029048202a44f4878d0e8e00f40b383950f45020e0ce81970332087c10186770ce2186478e8083122e09043c98883107601ac8764083843e140c0ce8197033602a4041903120521dd43a2878b011209041e38137140a00f42038395075905b60408003067a06740cd800d02c201441d090d103e504ce061897921a21202040c0030186021401b802f05860674283833707c6434412f8081026601fc1f581ab02da286c5008923034227aa0b6c3cb02d906ae0ce8a1513fa246c4f281a18482020a0b6c33d03e206740b689df122a278412080a90f4905b619e819d06760cdc0b28f591232074c054878e82cb087c7a54133867a07c428383e3010a24444b6896f12e625e44ba821f03a60f2c4644081866e434412f850701860f8c0018085006e00bc161819d032e0664040896d12e625e44ba821f13a20f2c0998799119a43947a5800102920c3a040c19b032e030c0808037066e434412f850707c6000c0428503033201fc1f59177080e102c324836b02c20c040008009093605240ee80811396265c5188a5914b627ac21688608103141c284844b05960ca41e581ab048229ac38688e6800743440b680c3010a00dc01782c30a1206740cb8507066e066c00180ff0016058402881ef02020a5c1be809322ea07441d1800704e619240dd83e10a46020403c806704be0b84125807f0342258c2488954810311640ce819702de028c11e834b038219ac33486a51e0e02041028a1a8103454c165400382da14240cb8199006e02040a4800306c63d3c2818507033604040a7c14f08d502060618085006e00bc19e81970336000407f8273037606cc28f81f68007030c0428037067a0cbc0b2800303ee13e40da4003806e00bc19b80c3065e05b404282c30a0606740cb85070a3e06ec000800303ae0f8c130809d08160204324852b1ec6116403f897912f606bc24989688573264c0a9894e83af14a479d416d8186021400985250376059601b802f032e066c8c640c382ca00dc01783370676018c061416783a6075c4f84165806e00bc19b833b032e06640a480c39fb20b9201bc19d032e0cdc86883f5006e017c04e8165013d00de86880370c920204014803721a21924040802312dd02062228976806f0cdc868825f0a12140c19e819d03320cec283819b006e18e423581670dfa002c004844b046a07740408a1f12f641e44cd89ef0482087c46787fb018620ea0b3d0d102d9020e054821f0f2502062d4845a806f0cdc868825f0102060c1fa833b0472156411a85231e9e43442848503067a06740cb81990a0e0cdc0cd8101006e11ac25d8167070a0ae40b0880f143e41e449289cd1bf6266c05481530ec50206242833721a2097c1fa8345000e0ee41dd80810b5225ea040c46f00ff06740cb81990102402403f88cd00d2212a03fc07f010622e2242d0d1141e116e010898287eb434428181970332141c1fa84b9096e3e7402d845a888f1234223446f8b52255222dc1dd0042060a22cc89f12a9111e1d883b307d602021fac3f30c9204fa1f9c02907a743441a543ad833a06643cb88650f6201a446c43698a3e274a196c5030a0e018469184bc8647159410685e086030cf40ce819b11e10bd60318146855b1924528423b870a0cba0f2c0010a06065c0cc8507005e051c25c41af92f225cc807897c83570f3412090e28343021450d8a0114b6298c53489510482088c2f488d0828320244ae4081833a065c0a08081034201bc3ba80890f2506860ce819703321d8c044875c8103065c0cc806d010201ac40b4141826e01ac2234137833a06643cd806f0ed1042628181970332141c0028347096e0522042c1a1010a445c0ce81970332042409b832f00b6027404f81470292434411e83eb058612340a08f2f1352065600c89188283042409b832f0356068483e81af14ca169c580413783560d1c04281090342445c10d85090a06))) (q (q (ReplayFast.packedGroup 6 0x88c0548129123e245409a89288253445c0e240f1833a021409b8019004a066c50d89511246280488b89eb043e05940758194811301fc0418035010a04dc00c8025024202244a189fb122e05d41e581a9043e088c4ef8a070016148c024823b0b3902260ce807f010600d409b80190a12065c2838089013a027c09c823d07d603c41e58947121a3cbc246849312aa1094652845281e308f409b8019033a065c0cd80f121a624641d786b10d3e0d3c1be8059038622840758802811301fc0418035010a04dc00c8027000202241b49117123e033e026859c811301fc0418035010a04dc00c8089121a246448a83cb043e06a2044c00100fe020c01a8121033a066c028805303a207ac1be8001067a0cec19b808912ba24fc4ab80cf0cb6198436c86a50a7e16b41a840cf92ba433c0d28191126902261e5834f0d421a9c36c8659011214f44f8408980020cf419d83370336469c0d28a2704fa0a047bc8f4c810704dc00f8019004a06740cd896f122225e488b896d01060004028805303a20df44c08933079622b41a789650d4e137c32c86d2810704dc00f802512de0064488802712ee0d0c499911712da26044568fdd12c901fe044807f0106251a056c019003e2442041c137033a065c00f8933041200944a1407f819e01fc19780ad026e06740cb8083041204a401289be8253033c03f832f015a020c2818507097a04a40a7819d032e082409b8003067a0cdc01280f11422125415388f4829f033c2c4412987961622041c13701060f2c0b74111803e25a2041c13702de140c28384bd026e065c0cd8083031a25a424a88bb01d62042041c111026d01fe06780ad0112140c19b8129145a021450d83cb029e020c4b98265081601fa041c1291446286c0ce819700b6020c405848d07d60ec4359809d0de608f42c38a28829f033c0a7805b071a04e40ba414f811204a40b640cf8112063c0b880cf026e06740cb8209029d06ae02f9162819f033c0c740f380122eea067c17102e902b652085a31479022607981fb011206740cb80ad065e28c40c680cf12e906560ca874482cb06740cb81991112205c0358774821304dc0b88027145d03ce04480f3015a06342c481fb065e02141e581a903560ebc0b286bb0212181483241ab833a065c1f581ab0106028c246823d1e5a3b8a0d5c21f026e25b400c8911222e00944b741a9826e065c0cd87fd01d622220b2c19d03321ed446d806910d504260fd832f021206740cb83eb02ca3d2c11183650a06101c205896d07ee25f20d0c21f20ba469a0cac19903361f0403587fc831f06343fc40ad826e007c3fc8089033a065c02f80ad02e2017c0ce8197040a19cc379816714aa05d404f809d04ba0fac526858714a103ce0448137031a24cc079817b804e253a0b3c027026d03ce0fd819d032e05c41978951019f016c041809f013a12348654089826e0b0c0b380cf0112007c4994089858600bc07981670186033c246808902f616241e5818d12da3d3c1058f12831b007c09b417b826e050600f897481130b0c017848d01e60224000832d02ce030c067816d010a09ec13c83470a12067419b819b0282252c4ba8a31043e05ec1d883b3088e0f341f583ef10b2070c1328a39145e4444028849b075105ee13e86010d61050613e817b0281060e2aa8f4282f7030c2468137043e069c33086b91dc605be00f897882db05b409b4167858600bc0448001065a140c2838137097a017c0b681370ece0b1c088c01f1309022616180f3068e065c0cc814702ce02247ee81110ece04dc1638019126104460ca81368113140c283802f032e06640a384bd227a04440b7808902eb04dc012802713fd05be0cb8137033a082400f87f882cf140c28382c3005e065c0cc80f3028e12f4001833702ce44f40b78de281130cdc0b8808882df04440cb800304f604dc2848503033a066c10481c304a6103426e836b00b2007c0ef41678586065c0cc81470ece0b0c0cb8199028e140c283802f097a04dc0b382c7003e26140b8802714a9059e09b816702e205b600f897282cf04dc0a7c027142d03ce0178503032e066428384bb05ea12da078c137032e066c07880f30fcd051633b86ef0c96080a09dc21f040104de001828482670b0c795412583a20df437a410b8a364312061c1970332030a067c1970332033a074c721043e4172067c05b028d030e2588063029103062d08a3e8153000c22b408987f6099a022c22f008900f619e819d0336234c0fb40378886108a01ac19d032e082419e833700060a9c019c2df04f5000e2818507000604a401983d3004200a401b803d05be00d40178911123e202c1fe8649097100de1e98021006600dc1be8003000201740b08910807b02241e980290c9200f4156408981521ffa03dc5030a0e0d141a384b8806b000c16f8279006e0df419e833b019e0582019c03721a206740cd802d006600d4018801d00361d0c4ff8197033603fc3248343006e0df486880030252140c19e819d0a0e07c40fb852b0a3e0ddc7b384bb005e09cc78f887b0a3200041078561217100de03d8649006e060c03d83430006017404480068103227c83c4037802e00da03dd0d1006e0fcc00d89fe806f0fcc86880030a12140c0cb819b010227fc48f810108d60d1c01b800d0c4a00844bb403787e600dc1f9818f0005) (ReplayFast.packedGroup 6 0x5ec21242f784f229c408842f580c23e8c0b883d485e30ad406042ed85b2179a132c33304c90b8e7f1839720d10b4e271840a859710fc21242b988fa030a156c3a5080229ba142c4e5031109c67cc8f9484d31344061426784ce0954714822516e1099e6d48b5b0446366a12ac221043e2e0a129cbfd1bf637520e7c1cf230e09ec17b83150181092e11283cd0af1089e29885fc839b100c88290208323004c29981cb039a3e0c11383190321091e7fa859e8483076c440902e84770ccc10b82110ac2099a119cfad034d00e601c8188841f226c70b842f18ed04c633b864502610836643870d1935082e10f8b68840f38dc1e58e1a83fb0044221800283ef1a9c32c86a31e0e07c610f88a283cf138c537415f82be138c06141e5800a3d5a0efc43b0185020e0808105090e020a0eec17f020107162958f971e0a119c08484c509c606a425080c2838713942748426837f045408041af83ce03020c7c4e7031d06a621185f3084d06761a38f6283370e7402a419986720aec7bc41978ac6257a001c0030845065625180c2832709ec13b855105ee0302001c0031d79064600188fa831f000c74b412f800604ba0c6c0031dd905ee00184be82eb000c226417180060caa05cc003017105be0018bf882db000c47e4167800621d20b2c003089d058600184c8829f000c8c9414980060c320a0c003046504fe00191268273000c890413780060c1209ac003223904b600183d88253000c8aa4125800643d2088c0031ec10426001830a81eb000c83040f180064162077c0031ffd03b60018ff081d7000c34e40c38006142a060c003067d02b66cf85a11b4102a6001850d06f6138c211854d0825024e001805f06ea3ba41e2408980060f6c2908ff506b200041ca84c90b39021600982270af603b2041c2b7023d01fe001800d072e119c1ba83790a1a01fc7bf8f0521ee10ec75c40818f5e40c203fc50d06da0d72037c521218d01b60068bba80d70fbc1d74003826e009c001813e80d314ac7b140038336000c0ce86fd026e00640fe403d8a564102017c3ed2025000e001802f0a5600d6297859c805f00bc0368197033200d40318149076a067404f803c800701b40178197033200d40318149076a030c00185090a06067404f803d08da0dea01ec137004e007c4bb403580da0d14017807f0102156401a852b101900d6036807f02e201a41be803502c201ba01ac06d00fe05c4037806906fa04dc03f819d03360164005800903a200f4888801f005e01b41da807f02e200d41e3896512da01ac33086a506a610a421282ec80d300d409b808300da00bc03f8171025a0f1c0cc819b011202140058009003e0d3c034893312ca1a8c0a986150c8201dc10f897321ae0b0c792812b091a03d407587010fa2024c3e4408980da01fc0b8806e810b04dc036802f00fe05c401a83c7033645740e88085003e0d3c01289650d4e25bc32c911700d601a2042c19b00da00bc03f817122ba074401a83c7026e009400f834f12de1a9c88b865912da06440d2408380da04dc03f817102210206017850707d101fe017850707d201fc0b3813705a600d4017812d0a1206740cd804900160e8c029407f82ce01fc4f48175026e01b404281d1011219dc4a78083142e087c4238a5505a602044024089806a00bc1e38137033a066c3528019069e1fdc48f4085806a253c09b802f078e06740cd81750106285c8d3821f0cc23f0430c801906fa01dc48f805300120ae2041c003033a065c10481928093002c024407f815204da037c0ad026d01b628383e3005d01ae867898080d304dc00f896c806b030451e402f826e00bc0a0802f021200bc03f8137033a066c0c68975006a0214041894b01d601a4036806b00de1d12036c19d0332066c03487c100da1cfa041c02f0106252a017c18d00fe00bc4338137011225a40b880a9804e271a044c08900fe00bc054800100be03c409280ef0a12141c22440ef826e000c2848503032e06640cd80e112ca054c3e7882501de11b443941258332066c21482ed01c22592078c5630006140c0ce819b095e44b41de80f1081a0dac02981de81e312bc1fd80b4815304dc03f802f04e202a44bd8171004e291a054c02f015205c443f40a9826e009c2d28a4e811300bc09b818d126605c40bd40818a5a21da017c02f011224f40548089067a0cec19b808100fe14242838453212902a603f84190151022603f819703320224078806121e206fa078c137005e01fc04480350221022609b8085010602240758068815302a403f4089811200bc03f83cb13961064054c509032e0664283819b089203840008f9c811300bc03f85090a0e02241e589cb08a6298c84a85a514b1022603f8137011200d4042806901d6020e041816480d306640cd80690f95022609b807f005e007c0cb819912d20224054806105c6051a054c137010a25cc012801912de244488b806912da03ac10f816480d306740cd87fd00d21d3a044c137032e06640cd882101d61f2a041c19d032e0664041882100d21dfa041c19d032e0664037806d0eb901ee2968f62805f01fc09b833d033a0cec19b819b004a00640418035010a03c404482c3005e250c4869117127e09e413e82950012204c028805308520492017c03504aa0b0c0cb8199079643bc090802f00f604dc00c8027043e)) (q (ReplayFast.packedGroup 6 0xaa447540bb811e02ea154c6390c820aa42f8842508ba195a33dc5a1169119be2d08b6a8caf03c4325c5a10c9117c6212846308ba030c5d7849f0c950aa62f885370a7618e419282a91696195c0128b6c8caf2d2c0cf859d10b6195a335c46308ba030a32bc01f16610aa62d086390c820c94154850f0bbe1922328cb4b00322a3a325c5a3176519262d38bb08c8302a431c463f83b6461231ec27904f6378c15983330529077e253849d03be108a146c28d0882215a31cc6390c7a2e1c2f98027169118f631c85a1171217cc0138b4a8c7318b4014808a8c670b34060402b8056242a180c065060117c629d85ed0a3617c2316cb6b09d716845b640df84f609dc161827d034a42c432e408b970e015e2d08b88809704542758057011607cc19a82bb0096037a313c5111f79185e1be82aa811b000404680508bf70b442f1407d80020b843818867096a01f40a6454f884a09ec13c814d0a9e189a0ecc06302c903960008511051e039413c81d901bd17c62d08ba48bdb07c444285ed004220c22f6c1f1110a17cc00f883c83e317b441886d1112617c440088290daa17ec1e586170d3607c435286b9069e0d9c1d741f18a1a198433b81f08c2f0f2c28686138c26180643681d10cee072c11e813a8bdb17c440086d50a1a00a434d85fb079617b4449886d0c2d17b62f888010daa006c30085fb079600a434d8025107a0c943a6805d194a201c46285ec8c2f19dc33085eb1051184e28685f9879621c48d345f18a1e14342f88831004222144af80290d3517c62fc850f0a1a007c01385f08743074411e83a08c032c3c28d8b128bdb17b43b045fb8f422e9a2fcc83d0be70a8c2ed45f1910a257c34d45ed8a1e01842f682168bd7087c81345dd8d4e421a2edc50d039d175e16091368ba703ac13b45d18c62054c41f408187a208940408904882b105413b419387e2091479740af815e064a2e4c3cd0e45170e81a82770b830a6c06045bb89360304144829d04ed16e61ee80c28b6f00740148ac289eb0b1c27a45b5872611741bc45ad8b523ab22c9cabf0b422b022c4c0191631161e2c480250b0d16262c48bc100362a422c4c021003e16222c8c2c12311162600b8aa48b0f007c00c8a948b0b31fc2d08c8089f314341bd8f7109c213e22c0c5a51cd1137e1f884de8af716942d48e80860b0c140734575899a3fcc25e43559656087c5f642ad84d20d54156415f899645b40af43b5876a09e22b6c1db034903f615080fc81270ff4049456185ae3daa05cc5250171105615d865080631054018440b8b4a102a097c51d025d04f6005813c8aa30b348c7454b80162402155c40320f509a6241826884ff14b4894426b86823faa100c2210cc219dc0d181a704060804155826b04fe0c1c34845458a5e0de227dc4fb043e088459644e789ce165229fc21f044a303229eca9b0b422a7229dcba90b422e9a29cc5a5175d0c5e2d28b9e831303c4213414389ca0c5c0a181888a2b0c54088450b899a138406143d389860f4a0cac4e30329142611190308957122c25580c28a0f1aec30286b11e3a0884813447189c211c428284bc85ef00cc0b8c17108a1085e03082dd05ee085a182c3050845140e004907c89f72c8c1118bee89ef017c0b044f590f209147a086728263211c1638130812f0af404b442181e21082278cccf0b423342277c2dd067d0e8629981ca810b07bc1d0808489d70454264431d813e0c7405044df848a412c37c858489b7136c62c8cf1085a346a26dc4db18a610d467544db885e10ac62644d9877a0f0403184ba89930004029431b86360302262c1d303aa2b6a03ec2ff1b8100c6018826d00fa02da260c2a3039d12fe3518663211911be23786c28973000427184e50149073e0e7827682f705ec0fe44b78a3a07f224dc28d206912661e882251eba0d4a24bc05f02c9124623380830845122e2138425090b118c240c43f018511e6008852508df0a3c1dac3b504ed11ae24e80c288b7169456f445988be045c0814457822a03fa227c47d08451136138901f05f63ff2225d13f0471111e089828f087209e413b8f8b064d111656485a1158d10e61478fe6883316a454744138b42169c58d440d868e075a205c5ab0b523c02203c4071d0616ac73944078b46169473b44018b4a3b2a1fcc5a11ae10fde34b8e8687eb339c00f8c1487e7463c06043ef8b4a38b2089c29b02250e960f583a487c7017c37243e1884e0f66211837b09c6132c8b680c287a717bc7d58436878b14741eb8f751fc6057423d84d109ce030a0b7c51f02de3d921ddc3431fa10ed618981bb03720ad409a43ad88d20fe41ba43a58a5a072c1a083a1001a0154003808d811a02ea1d1c3cb20a50346068848709da3e421c6cae90b422b9a1b8c33304bd0db61e882230ae50da616f833f84f20cfc13d412fa08a41341ca84e7025d0d9621e847886bb13a453e435787a244d2094c52f07f604a21a8c0bd03990d2e1f883cb075d0cfe15990d722ae0442139c2730bc109d615082d504e90cf611680c086770f6c675412f802204bc7bf433780ca0592197c3c913790cb6246906686570f441128fb0865307540d2417b896205ec213432588ce02a218fc4a120b50c3e2219094861b34442338e908617429407043058bd603820bdc50f0962018c0bd40a98152109a180c42702f7) (ReplayFast.packedGroup 6 0x11b610f8f2a88d734f42d08d3a811b06bc00680070182072415e808c889f121c2418052889311740b34393807204020d1c3cd0446068c33090bf0c321ae403b812707610dbe2ed851884a70c5413040e18022110c01b835b072e00441c9844308c6119c1ad836b06de122c06184cf01c109262bf82530492131a20fc483089d0b2e24e82ca87f7020c2728f0486e710fc2428189095606a41b9439388760e4c2a6835887330e648b543dd8b4230a2169c54505a63c121edc00d20f9010602080bc877f3df40c343ad887604fa1d4c3e30733144c16d413182a604c21c7c47b09010dc622e8485027e109219dc33b1732087c6db433b84460dec5ae433180be04fc0618137a1ee0efa09ac33f1ef60b3416a8135026d05d6006839706b643dc1af40938ac6017c1f183fd12be0cc404984e1096a14340ba904f045109a67858c8a84bf19dc30c8f0a845302f418e41f7848617da0e9c52b033906de16580c2813f3e5402d90bd013d060e8b584cd07c505d61fe83ad06ea1184061416d887e127c2124161818603c4232842682bf1aec2ee414f8a66108c0af8426825314ac1cc8378823b018c25881748103074c04040898112053c20540e181ce0474070411b8b4a3112044c3fb0a5e157c0448349025205841de8377197211f408d84d10891046e0c183fb02c21c0409484f70236302400f8cda82370d1429783fb02c2157c1de8cb9011204a41a4811b21560fa427f841e8237060c0b683fb0a5e058449c8377197211f42af83bd06fa0f1c0318701011204a41a486cf09ee0d140db83a903ee0f742dc84e706e2097c7c3833503e6457408d80e704fa09a47d8821f067507de1a486fe836f0fec0c1816d09ee05742c3418387f614bc0b0893906ee32e423e855f077a0df40318701011204a40a786cf08d21b442dc859f09aa470c2a381b7045105b61fd852f02c224e41bb8cb908fa157c1de837d00c61c040448129029e1b3c0c184690da216e42cf84d502da08a20c1c3fb0a5e058449c8377197211f42af83bd06fa0f1c031808902520d240a784f703060ea40fb813d0a46167a0fbc34f0d463c1c19d838f07b607dc69c43db803e30e41aa8846871f07dc65f433b9656007c5a0418387f614bc0b0837706fa157c1de83c7011204a436784f70d9a05b4134834f0d4a07dc36d8b9882c314bc1a28161071e05840c183fb0a5e0ddc03286cf238606dc28f859e836f112c0db42b987a20ae20b0c14f0306018c04481291972138425d84cb099e0fec297837706fa0194367816104530cec1148e4116e60dec1dc42298452188c10f83b91ada3b7c163884701d219c464d8f1d01ce09f40d3433b9b6e2d746ce83db04460cea1dcc3d1067508a65d08b9d17322d442f4837b0ade211a0b0c0890252060c0a780631972138425d84cb099e0fec297837708fa0ee403283490d9a0ea41148160846b1684723416199721b3c1fd852f0abe13dc20f8903046a15f42f98161066a0a847d4441f8a5e3dc2114c183025232e427083fb0a5e0ddc23e83b900ca157c27b82290afa16541b885f308d90f6e6db83d116b90dee112822116e5060e1fd855f07821334044834903060fa219dc637069d09a665f801f17d9091e58685a31611060e1fd855f07820d142bb818282c3097c2ca4089811204a61348129084904fe253846a8253129c24e841e81130fec2af8089077a053c65c84e109b2132c31a86cf0d8e091a044c089078e053c1fd84f702c204a438580631c2e39bc60b8e7716fa355c11182c7040619dc30c85090e2a2b92044c08907f614bc2b583dd06760dec23086d0811313dc09f86f901120f6c3864089827e1be40a783fb0abe0ef465c84e109b2132c04484068df30fec297855f06ee32e423e84630b7211ac1de441f81861174211426987f614bc2af83771972118c20f8269077904fe388870b07f614bc2af813f077a12741bb8cb908fa1be209fccb907f641ec231813f04d2109238ac15d0b3d1c4627b870b0e1b007c60b470b8d8e167a31ac6351ced0cee19d8d168db316a436c46ff8a4e146237cc0c307d213841de46e58f560d3a36cc5a5195114e62d485388cff1694573442f90a23b7a106c20d0cfe39bc2178e7a8cff10b433f44a39c2e39046ce8d4f10c231f215cd0cd0455053e1fd852f0abe053c1de84ad09460ddc15c8cb88dab168461a46d38b4a14fe2d48e50823b0af408e414f87f6157c0a785de89f713ec593853f17d11b461bd846901851b3e000816087330e6406146cd8a360d140c146cba16e19c2363c3fb20991b0618c831306663d4410841e183c2030235ec39505551abe1e4857284330d4c7d986a304fa086201dc6770ce218643528f1d00ea0d3c01d81a28d5b069c7d9866108521ae481c84248bc3143c2f046ab8a1e1a8616c85e08d3b16842d48e728d3733c42d08cf28d2b070c42146918b522e52347c2cd05fa084a345c5a717111a167bd80c085e3168c5ce41b385e206ca341cb7b0b422de233ecb630caf16845b04649844242fa320cb310b422cba31cc2212086069a18bc6390b420c5a31cc649175d0cbe59d832f167d17c62ed829b0a1a42d42f8828b031917c681b8ffb04f1111e00784468a7714ec288c2a90a22143428790ab16c6168415485110a1e14345d390ab16c10aa615485f10b522eba2f8c5a50553))))) (q (q (q (ReplayFast.packedGroup 6 0x5741be865515b1164e28d851d03f60cec2c98021186a30c460b8b2b093316cc2d884988b970bdc2be85cb1d2a11f426b821f1701172e0cb85cb00420da460445cb832e0084617835586aa135a2e3cb970b73087c2c9c6cf034d15f62578fd889ff087c26b42f785ee02240cb84ff0adf008461944ff832e02241ec8021004a2f3217bc2f708d511f61b48e2488d73a742d08e9a85ef125c15fc2bf0042309215fc5a103e7008461141738b4238b20accb370176237a068c07f209e034436f8f7b03e502ee05d86790bee02ee05d856f02b20afc0b942099ede03020b9c2f70a62082416f81730b710bde17b85350a2600cc2288f6f038e0a6c34780c085ef14cc0db42bf82b20bdc02e82be881f00845ec42bf8042103a104c5310a5e350a0acc15908d602ec289850d041213fc014857d036e3dbc00e8593001a000c21d82bf043e04cc14d80f10bca0b44060420982b211ac2b780bb08fa171c1c184ff0b9606dc298820907da0e8c15f45cb8706075415f821f07963f02273c21f079608620acc159017614cc27381b68b8f35dc2d08d7489cf02ec2b7846b0a5e171c2d084ff1afe35dc27384d68b8f02ec2b7846b0a5e13fc6ba8d7d09ae087c15f45b980462f522b7c0bb0a5614b40ac85b90a5a176c29584ed80520562207cbe50b422f8a15fcb530b422d52104c40f1afd07a62e3905f057e09da0b8d01b017a05dc10440bb966e05c405d84c103d2009c65b41e98b42184a05dc0bb02b3358c2d08d60817705c40ac84c111be07a402980bb0b42172a05dc019157d014e0e785b5068200340c78397000e13b488880bb00a5156e24280f483d307a465b44ff89fe354a25fc2ab23864052191c2251f65056659b815885e712fc806415991be05641918678854b0824128805d233a0bcc00341258ab6094402e82a522560492191c5f702b305c40ac8d3d1ab611f41918d7b0892401c6a943239ab611f41918d531b022d541e58515843e1ab42d982188a13127c82d415982b214242ee850908fa05c426086cd08d614542b786030892009c65946cd88d614542d084ff115e35e2284c1710a120c8e2ab82f705be11447b78323039603ac10945098a2a05c428484c10b423584309c027196914260b8847d068e155c28c846b0ad613fc28883cb0c25103e2d08d7c83d3168465a415982b219e42fb815991be05642e6846b02e211f40ce850913aa27646ad8d7b1b02358c2078d5303d2008c5f2450988d6145423e90070a11180e0138caa82b305c40ac88de8b970064560415982b23dbc0e7829b01e217ec0604509833a14222bbc5a516a515be6af84491a99157e6b285a31ac1135e0ea86031e4510c678486a50401103e1e482010d4a1ae4784834f22120ec42188433081e135c799417182e206de2ed8d4a82e305c40db867887f30fe42af44e986fa0ad427441b782e217da0c7c0e1031e425c2a684630a1606da274c4571f9213a4025455f8022110c79a842308e2117c23284bd21ee133c1ad8903074d0fe607084431e6a43dc2118463097901be1a0806e82e305c423e846b0aee0fe46bb86c71af607541258b5487f316a41fc418f801a425c1cb818f06ed0fe62af83f907b215ba2bbc46b02e21b342e585771ae5172e28e8341033a07f479d8dbf1af631946bf8d530486088445486711e3a172c6c046cd82e21b342af46cf9e523c8a366c3c50b42006c55f46c7868214847af435f873e0d7a324c3cb10d905c60b886490cf336142d18d808c9305c42fb46378436069a2fbc5a10b4e360a0b8c1710afb14546ad417182e215dc2d4817188fa05c469e8d4b1ae617dc6a9857d1b7d17de6a58347089235ec2ab85190afb00a40128d63064a32da273c21f16a905c62ed84e708fa15f40b8805d0bee18d60108bdc8bef139c0b8805d0bee00a42f4c02117b515f6235857d0bb616842f48d71089235422bec5db0aae15f42af456f8b4215ba311c6f7040917a66b680250bd20f6465945f785be36fc2b283d90a9a378c176c0f105d9142627f850908930f242838221089117a60148d5e8893421410c437988920de22c3cdbf05be1aac6f144e789ce161c6b185b98052352a2c3c4e70bb6157e2d080291ac104ce13b827b04fa04ca273cb3709ce352c6b983d90abd139e2738d411aae0f640128cac89cf139c23e85b908d6161c6a38d45079200cc13b8d3f04fa088435645878066161c2f48d6b1ada075433c86488bd309dc13d83d904fa0b0c7958221004a32ca2eec5271b7d16e62dc85db8b4235222dcc5570afb16842be45879a9e00941ec8caa8afb0d0c6b88519064a15be0128cb489cf139c2b785778b4a36022b7c5a909cf139c6a58d730212157e0128cb68a8b181479144e788fa139c28ac5a11ab1139e28a84e70a120f2423585a1044235c413b827d0d59145601984fe8a1316846bc44ff8b423542273c3431ec5139607f909b020511e623c86c2867b0e5c2344275851e09d419e44d985aa18ca26ac00b03de057405d819a856b0ad481f4469a07e11a415ac2b503e511a665280091f92115c234804a899b4374373907688df003c23744c783c644ec28a81c88977017417b44b5a0e60302224c44906ed121e0b3837487b3119c1ec8f04890313f4850447d9ace16846b442b784ee09e418982a7056a0adc81e447b81e2122a1cfc39f0185) (q (ReplayFast.packedGroup 6 0x6c35d82210a8a2c5a38fc5a900362ba2306c0690af315e41aac0b106aa23fc2ae86070c190d5601d8159092607ec2bd83c51f8e0f1c1d886bb0b5218141aa8ea88e2b009467483c519ed136e0ca803b02b21c2c01484db003619322c0c01b15d5136e26d8711078a1602388ce57068214747e381d716fe0f1c746821f1e16409479141958076056438581950052124c3868711085a23042d4853700d22ea2388c4930e321c3677186b10d763c7434bc6050bd50656014803b02b20654348466d80761a5a0cac70d00d219b4216886103291c36644842d0cbe0a04747470b816212ec36946ff9d0e07f464446f99d3212dc64746e79d3a12dc64946df9d3612dc64846cb8d9604ea36dcc7918fa0714625440f8786103a2e3c2f51c7e1c0c13e85c6886310ac2184675868219d2058c021007602c40ac86d1025a103a1e0c3c11c3d1b4625982e10bc51b3e74a83851dad136e64483c519090e4e1ee8c2a857f0034290816d00060a1621d8160816300a400d80b081073c1423384a908460e4c041919f066a0a12058c0210a7a02c426d802102420afc01c86ce8163401c26d80b1001a0d1c090803b21bd02c601084db02421a3c05886cf804a1b365e885a1179d1b1661f85a118791a3e611868d8b423092058cf0508ce127c25484230162114a33cce8d038a34322c3c1c50b0e2acc5548449154d195657581c515590dce295839501ea10ec1b9464f80362c52320cc79078a31da2fbc5f71c7918d622180f48a9b39f42d08e7e83cb397c2d08e5c815307942a680a903c900e67828467022a06fc25480388c27184c1c241bf88ce06fa309c54d015302a423180c28c0722c458445f78b4238ea2f4c5a51631177601d85ca8bb714847f145cb8b521694767457783aa3b5227fc55d0c0d0d66290835889f714741ac44f7870a3afa26dc12d0042103e36a8c36878716a42d28c4287831684710439b80422caa177c691171906ae17783d280d30d0c03441958b4a3b1a049c80107763b0203ec13b170100f66d185a11b4900ee2be803b007a13ec1e08d388077024c03e8093092e00ec01e809306d2353c5a88563032a087c27b84ff1ade135c6b5419580523572049c3c1012600ec01e857d004a32c2049c029078200ec01e8635095e3c142f4403d8782136c346803d00fa00a401e819509b601b404983c2832b00f40ca807d868a01f47ca419589b615dc014803d09b6103c10f81950b960e6c10f88450e66135c33086a50bb606ac27b83c7205635522edc5a91afd172e1a2805f1fba006c327439b98be318427b84d718c506562b184ff10c500f601483c1032a136c2b1886301120e6c0108b2117c2087c26b803d17bd0e6e26d839a832b0f040ca44e385ea335a0cac19509b600840128bbc881f136c2ed43c380362af21e0c063078106560ca84db081e018c1e1440f89b60f041e1c02100362a4a1e0c34500fa001a1cdc0210b95065626d81950b4a018c0108be2832b136c1a2840f000e177403e83451fba0e6c21685e9032a0f1c1a986a30d4e3c1c32c80210bd62c820cac56307860f0427180b10329177626d807d0bb716941b48d50881f0d14003807d081d172e1b48bd6873700845da40ef873603ba27fc52b12bd13ee01d84db09e713346dc44db80760a4a266c5a11b7512b65fa85a117e5118634e8e74883b0b6413d4263895e3cd2124cc1d0b42307a01dc02906d200ea058c461022e0e4a01dc2490162065c01d812d8b4a00842d48c428163092401d852b016204b404482630036106410f84d70b522c5a131c01b0b522c42096c01b08b5024e2b183e3095a060c1fe916b012604b41ba40b1849214ac044803b0ac60d14058805f22d60ff40c183e3078e123425680c307360dd422a809308c213a4369802504c633bc27f8b3a84c7105c20e8fdd09b502c6124850d011200ec2668fe301620f1c2ed81d5004213ec13184d71c95098e593826318191336124852b01121334279802118062ca427f8c1a89e7008460c44cd8492022401d84cd0b9610b42ee80210bee190410f865f09ae13ca2fbcc130b4230422eec03b049214ac274c5a50b523bca266c52b037a329400485db03aa009401085dd09d2087c5988b2f099a2c7a274c1d5001206f426b8c41179a13a436245dd8012304c5e18c11099b13a426645db8a5600842d28c3a8b97008442e45ad99221684649459380362a622bcc5a500362bca2b7c12700ed14de2d28b8688fb45cc02c4355971238bc10f8f22849300ec040c5a50b5900ee040857d049214bc295803b00be01941aa82f6807714bc2b18369007611f48b5835586aa15ba23ec1d5068a0f1c23e8b9b1c86469c10f86610c323c2c64e8fdd0947006c583447d86aa11f424c84d7043e006c544449980362b6223ec56307c612b40c183fd01860e6c1ba8461076e009426b821f16810ede0128cda86ab00841aa8c08807714ac2978345172e3b5c71f821f1e4600ec1e3916b05ef0084617403b8cee18647858c991fba09ac581803b1cd9098e1128578849315f423540818ac60d1428c857d0b960bdc0408b8105ee172c29b857d0102231c28e8e591d3611f4107c4990b7102060cb859302420da428d851d0a6e15fc0de82491c2e207c1318c091c8a2dcc11b83d106f623341db820f194a020456c420f841e128a1dbc3b706ee) (ReplayFast.packedGroup 6 0xc8c058866d007600ac424801b0d22087c26b864d072e0aac20040798af60554194835500f2061429c4079865201e401d869080fb0aa41c24079807600ac21680bf0162087c100807902b21c0c097827d1a1a185c1194079843e10b403c815310c2197c13e828104ee09e414b82c300fa07543998fbf0cb619841be83890716199c30c8645055607048d18f0b1e4a04ac52f823f079e123c0be407d900201f21aac3290cda061429b432f891a124c0ac82e1203d0ca61918e79085a02fc01580b100760f2c1a98f130d4e124c32c81590e0604bc13e832919b90c8e01d85f682ab05542bd41858796095438686a504d1055600d85dd064614e401580b107960cbc02d870302aa09f41f78ca5098a061456f432f8b4a00ec0ac84930e1a14fa191c5dd0e3202c401d832302b2016c097815518950c8e249870d1ea909c65568ca519ed080626b884880fb13dc744402b80fa0bd403e86d10055036e7ca80db04e1027e13884d3089900fe1ce803e805700ac04f807d0162016c135409f8056080404f42ef804a2aba100c0b100fa016c33a851d06821c0c0eb812f04fa006c0668025150503362dc80251569027e058807d00b600ac33a8499003600ac058807d00b619d422d402b819a00ac38f90908057033403e80b1007600ac00d805b15b22be40aa8a888057006c015406982fe027a015c2ef005201f4058832300b604842e68fa302aa01a4197852b0056243c5458a8d10fa0802197c91d15e624842188aee80d301a4543432395ae01a43818add150a09f41e4822515be10ac7d942ef80761932134c41b06a5099e161846c82ab087c17083cb04cd033601480cd00fa02c402d8155194a136c1348025167909a602d8ca505c20bbc72c8e25079609a2177c70309b6016c652827d005a15141e582ef043e1c3420d8fb285df009466b4155819a01f4058815505de02c403e812f004a2d02177c0b100fa04bc177802516750bbe058807d025e00ec177842d004a2cf40ae806907d60cbc81d42ef816201f4097802516650556097815505de009467542ef825e0b8402d83cb076e09a610f82678e1a0954246861920da05320aac155025e1c0c13e802519ce335447f85b919dd0556097870304fa0f2c0aa842d1f66009410f822519be01a42714155804a313c62588ff0b72315a066c03b016201f401480cc825f0b84381805b02fe460417f8f9c819b016c0668ca507ed0336381827d019a0bbc13e812f11fe01a40aa8e330b723ada0aac15504ce16e47334267843e10b47d985b907a23b120aace151c6e10b41e88322825f09f472b8e871c4610b410f85b91f663a341e885971d15033663d8c89166a23fc2dc8c9480fb02c425d802900fa1474134840d03fa00ec1b9812f02b203340aa83550486006c54f8a87027619c478e872115e5055600d8ad6819b0dcc28e840d02aa3dd421480cd04ce1be45c2871d1d4d099e7e383c706e6090c012826704be2e1c59e8281057e18e45c1425f843e097c09d426786e61b7c2d086e6819b3dd4214851d03fa0dcc1a48b710c8238b40a98281019a00943158cd70c2a0afc786826682ab14741a48e230dfe1c440aa4269805209a21bdc21f0ade080a134c03b02b204bc03e837b04d214741a081d70946006c5768ad9151241340348243043e0fac58283cd20a109a628e8341078a3f1c71283c71702087c5c081d71d323c8c012867719f2186426d826886f73a1c1e2815484ab19dc33085ea82132eac2d08bac80fb00a412a837b00fa00ec1d18108871b006c1c643a3803614ac0e981bd004a161a1bdc07d025e0ae600d860284ab01f412a42678b423a9212ac01b041f2bcc0f2c5a115e906ae71685a11c5d01f6084812f016201f40d588ff02ba0e741f5803f0976079201fc52b06f2127c01f85de83cb14ac1a18e171ce22df410f824320a20f347b18e6e8357079403ec0b109760424058807d11fe06ac0e9859a835705741f5852b0076056409781ab00d20cec12a86bb0e1222dc1d741ab8a5617345b9806907960e8c720886d0e120dec33086ef22a2186c0d386af0b6611d478681aa80fb00ec0ac8109025e009403e852908d60674133820f04aa057c11b8b8284ab196430289a280fb00ec0978109004a01f412a8237011509560ac820f96e2083c4568e2c80fb00ec0ac812f1c4a3a6467c824309b6322c5c0807d0796087c12f423789ce420c386420f99ae136c36d4109807604bc0848155803600940aa4195a0420c3475d41558caa2be2084c0b1097604bc01d80b10af21064084852911fe3a1c0ce8e8b046e09541f28e8f16fe0f4447085af0431042601d8159025e181c0848eb7004a19e2084c3430a563d8c2e682430212087c79180250cee19c40ca86190d4a1ba410783d105721cf42b983531e1611d40aa83d282132e340128109167d181e01d8e910b77168474745799c66388c084802519b110667318e5702121c520caceb51d160424685412f8e16065420c8029003600942bc86bf025e194a2bcc4db0d3204bc33f4545804a2b8c26d8ce6883300ec0ac854509261c34012871b09261c3426d801b0831151600d80250d26193426dc115200616ea0cac02903290d5600d8af0832b136c0ca870b06aa15142ae86070e3d1516385819509b618341aa803b02b2124c2bc871f209a0fac2d483b30c9e))) (q (q (ReplayFast.packedGroup 6 0xfda226c01915d110f62a880c0835b0b740308fe5035a15448bf443181ae10b42ae843105a2179424f8612886314cc0e7829b053e0302216c0d70a660f64200842b803e106e1e084199a6e168c699440187a60fee62385a318850fde00c853c81b70f0406d43ef80322a741e9c5a10b4e3112180c53307b21b1400f8300879f16842d38e82878316842d38d3485c7168c77c40d786a2035c1718083076f37a41d8c5a11bcd0e8e2d08de88717376c1bdc5a11bb1035e1a8834306f60b8c2338513202e45bc080809908460d241d584dd01aa035c228806687132ffc2d08c0086f70f64171c4f105c6007c2d08bfe86e7168456842ad88ce108c78290a107f201fc15643658b4e383a1aac5a30b4238421a8c1f51c22168c70641f58b4e07d219ec2e7054d0cee16e8fa70d82378a197c5a1156d020e233832500fe41fc0fe8082839b07346ee43298796241a191c3430016135400343019a56168469442ff8b423812171c01f18010b4e23382d2858b07ec19d42ad88ce0fea0ccc2c1033103f621c80fc849f093c31942a98a4617c214bc43b090902be29980ae850b3dbc2e1425989060ab20f3c4e103cd092e31382c4847f0d1c003423b8ad61442119c567060108c60cf802a842f0a5417e823a841f3e9c10b8319203908061a382dd00c20f547d2814705fe40620fac5a11c1d07362d38dda827704ec0e681f18b4e2fd20e6c01f0383169c663419597a6169c5e841699b2e169c6ca41559bd6169c6f4413b97ee007c664412f8b4e16846e64109998e0064564410788ba037e25584a10915036e55c801717a103461158cc2819b16846d140a9805613ca04fc44f011e0dd2049c3430c4a100c155805d04b242f4050407d915a34ca03cca71052900ae012802a80e3036c04f402b8052024c0548079005602c403880df020e0424066807d168e0aac810841f0ab62cea03ec0cd0162041c224807d168d03360ea80b100561b44083803b02b206f411b8733043e068c32e90bf00363c1c161813b04f208f413e812f01a20332097c55d0a5e100c2ca40d199de349c31a80d0821334841559021070a107c2ad8d2519da11242d081f0820f12ec11940ed8b42338206fc07107b214bc0588467084605f406f8109046e153206fc467084605f421483d90a5e3c1425d8e1d16ee123407b407180e20326681808b8b423402038c0c901be022c0ea86d10076056405882370e66087c0d182550cb604cc85f801b0c32191433382970586070413c823d04fa083c038850906ca0582038c21f020e054c11f865f00e205dc07d8429014e1094882809d093e03b4264410799060afc64640df80560552064c195016101e60548079016200ec06f8343019205647ca81070e060b8402d817f203e3e7425280d920a903260588093015204bc06f80790192041e68c840309f20e12064c079005605a447581d5005602c403c81bd0e66087c12a865b0cba42fc30c862f003604cc3338f0705860a5c0e08279047a09f40fa84610192238c19e8351160d03260a980710192029c08381cd0dfa2c1a0fac70d07960dea0b4ced70d9e3b6c2978b9704aa16842f6887d0f29037e03c846a815300ec05481590da200ec054815900f200ac09782430e063e8c13e82970b8e07540e086651e3a0692054c0a903aa037c0b4417d9e0a127c142416982fa02a404980b1032a08c4100816909761a0a0b4c01b016200ac11884bb03aa04840de824b02a605a466f8aa703ea3354068c52101a107d64568ce082d302c425d81d5005606f42338f050846123424f842908fe05a407b82a903ea2b8441b88330b7e20e2154c07f078108c625d8683097608c4119cce10b42338a118c4bb08ce0c94782842303fa123421480f70781080625d8584832b12ec0d5417d8152075406f812f816201e425d88ee8153024c03c802b016212ec054812f02aa090c01581bd02fa065462a801b15622d0c11b825f19da0f3406885211a3d06565a182370c6a33b20bec02b02fa3c1424f848d08ce090c10f823107d60dd420f816082fb05f45d241559d42168474f412f816200ac03c8093097602a41218e951a2a04bc64c801b16062e5c12f83c707960f3473685db1da904be74a8243037a2e5c09d86770d4a006c581833d08d239b41be9152815338fc66e8e2708ce3c14211848d0852006c5ba8adb00fe03dc70c409380f202c401d809302aa12ec10080a902b2016c00d86d11a0e3a1c57c8ca5025d02a603c80b1007602a474881951d9902a600d823300760aa405482e3172214bc1ec8b3e85c71ccc3308645047e119c138c5a11a1d02a61718d0d18a209c428480a885c70f642338f050a5e108c24f8c95087a0582154c03b0b7508fe2138423091a10a479286f70cbd08ce03c80b100763a1c75b88d5032908067198e2319b238e429783d882ab024c01d80b1097617dc0ea80df8486037c14b81c10cca19a478e8f070c460692049c079007600ac0588d091d123acc25d83d908ce38d42898ec3084610a400d8b8f15f6087c03f8e6504320f442d08092817f16a42f44079804a00a405884bb00f202fc369808102aa06162d285a91a650556058803b065e055429c821f0e66095426b865d0b52006c09986b91e0e0ecc1d8813b07d60f1c11e82e306a22c5a0bec5a11745055601584e88257143482740bf80f2) (ReplayFast.packedGroup 6 0xd0c0e9859b0556151c0eb418f8a5617040e740e781ce0334076c5a1198a006456340e7819a00e4073849701da0d42097c4810c790256299809481cf039c066812f031e19ec11b8270831f0334073812f0b42006457e8237151904be34d85a100322b9a076c03907fa45a2073c0ed019a168400c8ade819b039c09780cd031e16840f5418f82f208c40c785a7044a087c18684e7079610a4356842504fa123413c82c313a108960128b4c831f08c416d417982f200e2097c0e7031e033411282db025e087c17f83d1089208642d384290846109422e813f061b009468942ff8b4e009469642db8b4e009467242258b4208c40f5c0251989033607380cd032b169c0128cf4819b08c4066418f81ce192c118865681cf00e4073803f06a2014e1ce815d07ae14ac01c81cf03d609fc5858fed00a5039e01c80e7031e05e602f855902f1063e073815108b6039c0a8818f0762065411b81cd8b42364a0cac0e702a20dea0c7c0e70cde054601c885b0b39039e01c80e7009a116c09bc49706a1049e2d38dea809b00e4299804d0202017c1fe849d026d039e1a183ab009a039c7ee812705b60f2c0c7815f032a186c302807702a2089478580bb0da215846f182c304060732112cc690892319a093c3ab044a02ec368815481cf0eac026803900b602ec073859905560df411282db07960d3c35186a50c2a3c1c17f819500b23c2c3728127040631a217fcdd704aa3642112cdd11bca36245b38c6b0b92186412a4195844608946c3418f9bae08dc6c8404d80720d0c29981cf009a040414d829f0182123c24f85fa81cf0eac293819507620b6c17f83510072016c000850901ce0404289827304f60b0c2ef848d201e0dea073c49b0a123e1c073818f1ef10b6e5b28b6908922d5a0cac0390a6602cc02681010a1215a20c1c03900ba19d42b3916b03060fa20bcc03907fa05e40ca409d817a02720c5c0390a560e540c5904484bf00e4094852b07fa0b6c231833082570044095419587c6129c09f822908ba276a0c5c379052e13ec1ef859a820319ac1f040db8ab2257a04ac3cb0bf20e8412f405987963c5c7714053812a016201cc0530316077c01c80db08ce0c947828101084611bc24e845281b70654200801f01b6008427841958afa014a06dc053007215f409e80db07de065206dc03900a604f42be801f01b503be1ba84a701dd0b4e2c88f4880a7014c1868392838b07142d382d2838b0714769430d80420dc41868053088d0c361b88053061a37da1b8c4d300a6116c186c039041341cc0898208807300e40ef830d00a630ac186805307b90c3601c81df061a014c6d980531b620c3601c81df061a014c1b88231088d0dc6029830d04620712186c03900a6077c1868db109890c3601c81df00a60d8c2528df7061a053a0efc37103be109a252c4a500a6121426484a580a61292269c0530389129629984c1094913160298db2890b169c6fc435d858e21e201cc485007210020c5d16f1efa0d742588f05031512ae2d08dc4890b0084242803906a1121601c85330982121400f8418890b14cc2608484807315f401c44479da60b4e2d18ece838b169c26f4039895600e40298467029e36340108bea807312ac233814f00a6111c2558467029e014c01c86d109a6169c0e240398956119c0a78053007207160108df6807312ac233814f00a6135402984ab038a119c0a784c5084610a41188df3007208c40298acd0c7e37d201cc03905a5138e6da85a71b65137e2d08ed08957014c2558beb003e32f2255c0530956137c2718447888e30b42d18c2889c7007c68844df8956014c26f84470b4e30b226fc4ab00a6132426ac5a709a700846fc44c980a608c422d44c59bc208c42d38e6a8957014c1b1814f095630ac186c01f061912ae02983dd00a6129600f8270894736fc16f85e0893337dc22dc5a11be9111e0588bfa832314cc0e78191053e07820a5c14b04f508e6237845b0552111a09ec2a90279052e88f814a836741cc237828f0a461aac2288239036512061fb8313054e0ce417243f784ee45e414a833505c90f4e213848108450c3e6e385a71b91063e08c8097009f09dc02782788257142418784431e6a108c182830b08ba466419c8f488107110c095818e80a712641e9805308ce41fc041405380a60fdc36644838a4a07f2029c02500a506ce147800f036609da041d16f08ce0c940418f050202108c237849f08a7026422942d388ce108c26e848305a60dd222dc46f051e1b0c007850f064a09dc18982a706723e14173800f051e083c7bc43cf879e116a24cc3d300a608c41fb84ac8927331c2d08cc487f709f431b43d387ee0fec1fb83d2891f149c2b48518837f119c78281010846026485084dd037e079a242c01f078111fe01283c088eb04bc6e585a31b9d11a62d18e8488b73a142d18e80886310b472985a11ca910b62d385a31ca10b8e2d382e287ef008402941298a0a140422e81288603169c55d418d80322b8206bc0191629014e06b8533039e0a6c14f842d00a641cc0f0818d0395014e21680d7029e1174029855701e2177a124c2730509014e21680d70a6610c41ec90070602116c00f83f700a6092423485a1182611245fa44698a662fcc4578c1088b71b3422d85a1198e34c42278ce288b734bc6628ce1089f088426f43f7803e)) (q (ReplayFast.packedGroup 6 0x124201ac039097615f401a803f04623d4c026807900362bfa03cc57d006a00fc1188f53009a168400d8afc807f00ac233857d006a053c24c4035806a00fc02680790056119c2118429084e123407b807d0b42006c547407d80362a3203cc02b08ce108c2148427091a053c07b862c807f00d401f8079005608c423384230852109c24680f70cf901e601584670846053c2148427091a01e407b84ea80f3364c029c23716d500fe01f8231015900fe0158467029e0e2a01ac02b08ce108c0be814f006a00fc1c6804d807200ac233842302fa0c941a1800b000e11bc04f403f8056119c0a7842302fa0eda01ac3b7046200f2015c035007212ec01f802b083100fe01c803509760f04015c02b007200d402e823f0026013403c81f90976014a01ac02b009a00d42928013076a0a2c0c88079007e00ac0268035010601f41e04083805614940098003087611ea03ec02b009a00d4292801300060ed414581910876122c0788053804a0d42026c0390d7a062a01ac0790056077c01a804d0056014c083809480a700ac0298083012612a424f80c3087603d2029c02b03be02ec01a803900f2014c299814f0b6a118c24582970a161944084848d01e201f40578ce318b634dc69982c701d102be0c680d70a0e459204ac4230876037a047c6d106a1020e029812e806b020c01a808e8127109414b8426811f014c01585b50c7a037c24580f10901020e03c802b0a66053c2da84630916030c24f816280fb3fd41ac800106d608a203cc0390056077c0ba8397087e10ec0b3829706e9014e01c802b03be07f4135808301c23cd4290805b025615d201fc10103a500ae1a1802b0a5600fc08580390126166a01fc02b00a6055401c8079007e147c1dd80cd04a6074a029c07d00a608940de803f01da00e2029c03f0056097c03c804d007e01e40e98039007e01f400a802b04be41f405d807903ea19440848053012a338a029c3cb031a14542c4403f80fa00e4015852b07c219ac0948323073a014c47f803f03d204bc31e814d05ae1a142a9851b0b3501f601580390a560f843358463025201f40eb840301c6073c14f82d3051a063a03ec02b007214ac1f0866b20b6123412f823900f20d0c0ae839d00a63f7400488ff07d6023c15b819b04fa074403e80af1c7a36cc5ca85b91d9902be1d986b11e3a06940a8407d9bb62db46ca8df70bf237a2015c07900fa040403e802b02f2049c03c80cf015e074a067c039097607e41a8407d819e00e4015805d047e05e409384bb00f2002c0bb81eb06a2060c03e80251a2101f60bc803900ba08fc00580bb04020094663807d18b5033e03c8039005612ec02e83430d6a3f740fc825306a100ae03c802b019e0406012801b1571033e03c80390056033c0e9402b807200ac03c800b027a41f45dd81010472094c0ca4201804a2d2a0cacde916da38346a58df71c22065463940ed81da04ba026caff00323442015c07900560134100822504a7009420c422580f208c40a84201807236546ed8b6d1c1a08dc6fb849706a900ae03c8e811b4a01346f4802b08d1025604a8c5a83eb113467941d399a200645694183804a33ca0a8c025198d01360a8804c80f3060c03c81d300360cba0e9c025030501e60c181bd00f2040423f417189760d42057c03906863f7c29980af02e1065624a843501ed060e0ca818302c506560c18079041213c400c8372830701e409e810106a1055628f81d3070a166a080c039001608fc0d9810102aa108c04fc4dd083e027a0aac00b0a1a0ed4143851320e611740a4c2ed0181040601c800b068641cc7ef8101093e178c16c833d04ee039e14380c0819b044c838825b01820a2c77540af8a66044c0e78149053e0fca04ec495058e403a03cc0cd00f200e425d847e80f302bc0668179024e039c01c866b00f212ec231815503060274242418380a612120aac179017600e425d83430a56042c02e8155013a169c669801915a9055629583431fba014c0b485a716de31d47048f0d0c361c22057c0cd007212ec0ca80cd02f2049c33580af00f300e416e83d5063e053403c40af830603340bc81270072118c25d8155013b00e402e8251015e3edc04e4183819a05e409380e7007212ec029819502a9049e01c805d047e12ec213842307c2132c289820f035212f41ba81c32182079a073c0cd0306049c01c84bb01cd049e0668179007212ec0c181bd03d602ec09381f50b4e009466441f5807205e425d81f50b4e0c320fac5a700720d0c02e8fdd0976009462e8b4d115a34d20c1c0cd007212ec093818303f207d20c1c179007212ec02e8177067602ec0b4803902f212ec24285a7007212ec1a1805d1fba31d45b788ad1c1d05e601c805d07fa159c3808179041e129c18e8183017907ae16e8de314e23df41004127819a049c01c84bb0329049e0f58039019a12ec09381f9807214cc12881f883d700e406684bb03d6053c0aa41eb8072033425d815502ef00e41a18533015e46741528101053e06bc0a6817681cf006c07340ed802a41f2073c0250601033606680e708fe08c407641d780720c7c220905b0452133c000830481c700e418f844120b6133c182800101c609ec34a82530139038e7e5817701c60a2415383190139039e06680e703ae058e20980190781053602d84a1059e058c0a641d78072) (ReplayFast.packedGroup 6 0x235c07584cd10aa14ec01a823481d701bc0768533032e01f402680910aae02cc46b86c70ad636e472280eb1ce50246076804d0aae01bc2b5807d0a661b1c05980910af60a4c2d2853f01d700d429d40af879614ea048c0ed00de14cc0cb85ca809b01bc026859a80df01bc128805d1e7a03b2037c09101d6040c23580ed0b2e14c40379143202a0a7c12e84f303a2089c0578e751db63b9c1c180c1093640d4650827d086a1bd2057c5310249024608188ef020611ac013810311ee03b47b78103015e3ed47f382c305a209f4048846d003a2a22075c0eb020603bc29884c1004e23da075c10311de040c075846a81df040c23540eb820602bc0758ee1044204cc15180271a3903ae0138103015e04a407580ef021a345468b8d071a32045c675410d820602bc0768f6f1f6a3f9c16182d104fa02447958221003a2c12077c2c501de345c6838d19168200e61f6803904a903be1a080ed1ede3ed41518fe705860b4413e808d040619c478e810c81d7040c057812901da03ac4798f6f1f6a3f9c16880910b421a7476f8b0901de3b62075cbbb025203b403682c5002203ac7da8fe705860b4413e8295021a0aec32e8f391e0e08f40ff41298a5a0496260802711e5040e092808081230a8c0d780c103920af47c681030302024423e4125824a1b4a093cfe70b1e3ce2092c2930b5204947da8fe7058609f42d2846d175d04962d280271a65045e1e482f2821b069c10f8b970ada2a22084c53100dd041e17d8326808301045dd40af815e369a080c05d04a20404289852d1fd2085489582d501820a6c89984150391040602e8251203617f414f80c1059a09e417e821081eb087c09840ef87060902075cd171a2a336c0758aae81db102c30740418a62017c1ff825d008103ae1c382408083028402081ca81c305ac21240df8056036606c8dae80c70334015857f00c636bc01580d98b4236b206bc2dd1f69034624a8ee30c8e3c92049c063002a024c25d802317e102ae25b83f881270c3c031c01500c612ec06f801500c612ec049803280c7018c06f8063015e0054055916f01ae0a8c7c6827b22f20b5406040ab9f4e024e15180d680c7024c1d580ab015e0054068806301b202ec01786b10d3e009c65d801d15462ce41e5900d019e2d1466040d9802a038406740d1802a034408440c380ba0d1c00382dd07aa05fc80f814701b2128482a40938126030c27180af002a08cc09a833f028604ec79c8f8d049d030e00a80c309c5034602e80d081c309441078fa707aa3c44289829f01d64672055c015015612ec06b801505be12ec7da80de815702ac07080d681c7018416e83d514e2085a070c0ab015e005406f80d58be607f47f382a304f63e9c8bc8f4501c502ae00a805d0cea16dc00a805d01a202aa061c56700ca3dcc0618251203a44ac3ce80bd1f5e0302061cf7304a20a8c7cd85d31e7102be00a80c301aa00cc0578027197d02be15180ae81ab030c00a8027097603542d48d9500422fd206ac2df1f6a18ea068c0d1193e094409284d91e720aec08640d18546094480d851321fd02be0548d8e802b03bc00a80ac807b14b42604015802a008c256403b8a5a067200ac015019a03b401d80cf01aa02ac01e8027197500f60138b390796423435886bb0d3e18148068cc104fe14b40ce823d01a100ee00a83ed075603341b1803d01c200ec08486d1017600a45ab83cb211a1ac435b86110c86136c63385c91b2242b42468f2505863f8201dc2a3007609ec22c9179058602bc7b781af1e7208f48698f2f07960f2424690ad16bd02be151917904f60eac08382e51efa0c548018541055e175c2328405014500f6076803c802b3d4c057801501bd02be00a80cd092e02ae03180270381018e0138cc8802b00547a9403b8a0605fc1518f8d01563f9a00ac015019a02bc031916f0076040407a403b8076042e1518fe71f1a45e422b829481eb008c5fb406380c604740b284c101ea040601181f0815f0054066849702120d1c02f8fdd020202ba06cc27901b2051a00ac015003a2b1201dc03b00462f9a00ac0cd01da00542db84c105463f9c08e916f055e3e3407f845f2342047c87d8106815f125c15180ae802b0d1c02f8007092e040400a81070b6d04260148168820f0a8c7f3827b22f20a2407e82e482030d1c2588071084903d60148d9681e3000425c83bf014903be2558dc681db03b4014808281db038406680e9004e124a074c3411fce0a8c2f9917903fa0a5419a808c81c73e3414a40e1803a111206fc023004e2efa06bc02300522f9a06ac01d004e2a8a067c0290dc1033614984f28187030c2d385a91b79030e6e785ab1b7502be1fb827a813f10ec0c440939ea6024c04140958b423652049c03b012602542d08dce812b00ec6e640938b46169c6e54083839a365203fc2f1174101f62b2826e80f300ac584404d90b612fa01ac3cb0a6600d2023c21f079611da01fcd930a46381201cc6b90df500d630085f8805700e40158467084600d41fe839900fa09641ba40358056119c21180390686011c01f804700560f6429584670846109c01a8078808f00ac23384270846132c01a803900fe011c026407d8056119c01c83fd075203bc1cc4079855a079c85040478056119c01c83431f2a077408b8047090d01368508181037d00fe0bf805b01aa)))) (q (q (ReplayFast.packedGroup 6 0xa409e813a827f2bbc30a85c8827b00a400d802b03c9026604c813b803600ac57940998056168c04c41398052046207ec02b01f904d6014908e82630a8420e412f8b4204e2070d1ab01c104ae21284fd01bd049e2e28426823f0f4c015811f08e2109208fc4fd2142037a08cc02b021703f475785a71d5903f62d085a31d6103ce11183cd03ed03ae042800b03de112c02440e5878e3c2a04ec00102c901a61a182ab080601a2019c6c3051e09dc18980eb00663f9408c8632806703ac08f846f0a4606cc0158347005203f409d8021006603cc7ee850301ca157c08a809d004a341204ec5a31d1e027475140eb823e00ac1a3800f02161894075410b8366047c23786c3051e09dc18981bd001e147c173812705ca0d1c7ca810a824f0be437140a9805202a2092c00f051e3f94116812504ea046e08d8f78824b003c148819903710466007833902323de208fc1b301d9047601485808237328c19341178d4a1ae41e5832d1dc5036616f86c2815f0f2405740a98042308201bc037046202a40fe852500560044222801d01b1004679a84a90a12110c131801106bd04361218a78815300dc1188479052602a2055c6870a4a00440dd8f3f1e35026600d8af6806f042c07681fd0a42026428e8011015600dc1a08f948217008420040ab813203b42218423084a138400880ab09420d7a04cc0ed02f60b2c221842500220c2c04c813e806f00dc221802b0022042c22f8f350aea0e9c1ad410b80563cd4238803681fb1a2c5c540878b56021a025c04b056a115a075c02101d503d610f807e81df046c61c40eb8052164a06fc02b228d035e089843c81ab0cd407e40b5805602d200cc0270031034e18480168177363c01ac035002d012e000804a811b0d0404640b384460512043c5a51de9019603284ac810708ac383836c80cb005c0108082809b024c0264017802e12b40328023002e037a032c017019900ce61385a31845005e07580170176005c20080d3002e00cc29884c10d9900ce0758347002e034c8b7803303f6019404386cc80cb00cc06980eb01aa005c01584af21f6158c03280b5077a10a458f8131178900ce075801701a603548b780f5022e0434077801d0066035c5e1810b152d00ce07780b3006604ac151865902be2f2a06bc55701ad02ce5e1803d0165045e5e480e9180d04365e280e9180503d6257836900ca2f0a077c02b180a2f1c074c2a30065035e124803281ab005c200801701a603ac368916f01d21b32069c0eb002e009c064c02b0d1d02ee368840081170c5412782e4810f0a8c7f38f8d01fe45e414a806701a5019626085130bbd007e2ec82c8802f008c07580170a621304015801f0191011e0928276802f005c04380d500ca03ac0158ea9005638bc0238b88802f021c00b806501d600ac00f80bb01160fc475440bb8056035c681408b81d604741d5802b22de02ec80986b11e3a340c1518f8d01ea049a043c01701d6021c00f802b0279021e00b80eb0056043400f801701d600ac04380d7023d021e032801f002e0354075802b22de047c1518f8d04f6093c09386610d72169c1a58b8a802f035407580650da245bc043801f0056340c1518fe71f1a005c8bc829508ae2bd2043c02b025e007c0438e2b046e2e12043c08b09823ed428982c3022e04bc043408b8056022a06ac0eb003e03bc09c80d5028600ac68182a31fce09ec13e82671711035601580d51a0503be00f80ef01d600ac09a813d827a0a8c7f3827b04fa0b0c2d38e3108da2e2a09ec02b023d04d607780eb005604d407580ef003e00ac06a811e827300ac72f411d80563ac2086c5a71d5503be07586d122de007c077802b1cbe03a468140ef81d600ac368916f003e03bc72d80e919fd03be03280eb00560eac368916f0812007c097810d002e03bc1fa810b15c503be00b824507e20eac077827b039e0b0c2898117a15e064a077c02b05360a8c55583a519f603bc04d8d01038e0a0a086c02b19ae03a47094087805605ca032c0eb0056045c00f806502723a42032c02b010e019408e84c11a0501960438065028600ac7588d031ac63f9c1638b8904fa11b2043c02b010e0474260811e810f00ac09e810d010e0a8c13d917905860b9418a8541024e074432e81a11e0e2e2c5c2835d169d043609e810c828700ac717411781d6007c0a1857d022d050e015857d0b7504c610f83c7043104ae019845109460b7c2b281c70255019601580651a05021e0158cff1a0a45bc65782c709ea021c098413d8056019408fc5a71a0903a607482a30be60abc7c680ff03fa117c08f413b9c62168c71641398b4e3a4a09ac5a71cc104c612285f5113a22cc1328f46821b00ac086412f80661594124412b87f6084a094c5310981045e748853309823442032c56709de0a8c19f8fe7022e019415d81c880cb035c0328f73022e04e2086c5a71c6103ae075810d004630dc01186d4824b09ec13e82c30db9045e151824f057a1392086c0eb00460f0a081c5a90b562c72075c0eb081d03d6127827a81df13043638cf719fe113c67e40eb81d614cc26080ef003e23da077c01f030903ae040846a8167302c6078117181902461ab832106d901f600e8a9080df1e7c0af4019803e006454c4063892a03d2026c0631b5500d6076806f0a66065c03e804d0ad6155c04886c70166) (q (ReplayFast.packedGroup 6 0x1c03e802b0032078c077809d22ba025c87d4007800e032401386cc800f01f4074854b0a2603bc04483470016001c0f180d322ba019c83f84b301f6131c2f340e980561a3c00e853c80b745bc02d408980fa1594044802b01d2006203ec02b0d1e009c2f986cc8033006403e8bc681eb41cc23782a9013d016e7b781130be63f9c7da843905460444263805a81e70e24058c025016103be0f18c9681cb010400b407b80f6167206dc52308dd02fe0b0845f00fd016e07f810521120af402d40a1892e05bc00b409f8226003c147811a811302247ea900a8113034c125408780461b5c5fd8b25176e22b45ff407f813e108a03cc101002d01b610f81a70cbe1984214861901ca0d82004c023003a2ffc56880090c4901a62d2802080c714c4034802500c501a603480af019901a62988063806e14c42d2805f8b4237fa022cdf10b4237ba021c5a118e500de70685a91bf900862d48e0c803703bc0548021015203bc00d80bf006e08c42d585a9008602241fe815d008a087c77f84d71ded010e2d485ab0462011412a86a50d723b4c1e582691dc500de05480ef003602fc05480ef005600dc1fe815d00d2087c03180db06ee0df402f8bbb04aa010c35280a1069e08f41e885770d9501a6118802b00fd00de05480ef006e087c03182310056095432488ca80c708c4015852b0a5e188426b861e806f02a401580ef04620c5a00dc0a901de006c05f8037046203e201bc037004101161188044806f0e5c1558231008a087c1e285a50b5608c404384d71df9006e05480ef003608c4015840700d200ac1e2803705ee04340ea86cb073500de0158037001a0f141188343004a01b47ca815901ea01e40798edd1932018c75940f5805603d203cc1d50462135c85f82c71dc9006e05480ef003608c40158b0d0b4601e207cc02b080d01a6034802081e700ac5be83c5172d0086118802b004102fe00d8231005602fa034c02b04620aac0348397080d01a6015823100d200dc20340698056022400d8af900560224118802515122a84586806302b201a407c40ef8152009401580cc817f040c1234021817e008407740bf8042168c2d58c34815f08c407640a98152009411880af0b4200a46d640af804a08c40148dae815300a408540739e1618a4790405b858206d202cc557219100b62918059026212d2012c073005a016c01240818a460164060814105a20a2c181405b8a4601642ab90730d420302019c28705ce09da012c073004a0c8c02d8598804b02040128033015201ce05f813c80b702bc005805b00e600ca057c0bf00b700cc044802500b602a600580a880b70094019808900b501ce01083451fa60f0a019c02d200e01cc01980af06460202057c0bf00e700cc09e8323025d00ce012813b004a04e4079803300e602bc09385a90b4a1b646c085ff1df1049e05f800b21c204b2057c0f300e614942bd407381e614942868025006604f4057846111c604fc10684351ae2049c47580730e1104fe46f842f1e121a8c30a85c911d502be0058033004a14941c8802d0e0643840d8846107ca02bc09f8021062104fe46e88eb04460084618413d804a0ae209dc6d311dd04e62e588d6817f006c05f411d85b23e7a079c1390b9604ec09c80f30b5200cc040811d0db216946c08ef90bfe3a0209dc13901e6002c04083431f2a04b2040c029010104e62cc802d070a04be0128127805211aa079c01b017e049c0168385004a006c56c8b0515f22a240798b06824f009402d41238a4608bc0058059009206ec14580c10b3a0b5412b82b0823b3f8c82784d107cd03f60d6855105ba3e9c538831a81f3006c17740a9868a3f4c05440998baa1eb202dc0292125016614381ec808b1694727402d81da00960198025005a04e41709095096641fc2a7914b00b6052a016c28b235100960229007005a004c29280450afa00a41da827d000610a4015803300b235847168c91170e3a3c790801b004a18ac5798d010c2a0afc2e48ea280b300a401580590b42358a02cc02d008a039c2cf802d00261494022857d00520ed413e8003085200ac01980590b5a0264790801b023a18ac09f8ad68133006c5434045805200b40098525076a09f40018429005600cc0918099008a03f46b08eaf19222e1c7478ea31e4212541e680f8824700a401680130a4a0ed413e8003085200ac019813d1ac238b47578c91170e0b1c7938021092a308c5dd8e8e8133026400140eb8b42354a073c557002614941da82870516000c068c43b029102661d68232808b004c29283b5050e0a2c1a390c3008a150c2ce858d01820b5415840598a4a03aa016c02d200e00ac014802d068e0164005862503e60d1c0058625005600842d18c2680b300a404c4057892a0162016c02d005600a40d5402d805613b409d800b005600cc014802d1cba32445c380571d5e0344747849703e50346015800b006632445c380571d5e41cc0128d010262032c0738ea28197057c039c61b0b91015e16380d11d1e2eec0f9402d806600ac014813b027a41cc07085ad005a00ac0108057092e1a3202bc02b0b423a42016c12f086a00cc016805702a60f2c3dc80f700420d4c81d802504fa123435186a704ee109c09386150c62048c87b8f0b00e6032c437821d082211ca02bc02b00ad04f601480fc81cf148c07383b48277) (ReplayFast.packedGroup 6 0x148402e80570afa05b42ab80490142025c02a80bf00fe013c25485de809700ac01c8001009a01b4118805d00ae0acc7bd80a100f60724025407b80da018c016852103fa00e4000804300ba015c15980a1012e02342d0801d15c101b6031802d0a4207f4015803900020134118804300ba015c159827d14e20b0c7bd857d014200240e4808d047a01b400e8ade80db081433986f308da2eac7878b9280c700ac01c8001009a034c022c231014d0006024802d0a4207f401c804302da02fc05586c70b161634298802b000202a40224001805a05b405f86c70a6214842be8049007205640fe8055000201b4031823100e9018e0318c6680db033c032c23100c9000600080a480cb002405080270c5a01b4665405d8aae462a02bc02d0a4207f401c80430181013e015838f01be1014078800280870ccc19a8f6f02620a54027403981ce00b61a38039005a0a6403d402d8072036c02b802d004a01240328009008601741e58499095e42b202ec009086a0d4c2d081b70d4e01745694065807200940048039004a13aa016c039009241cc06d80e101023dbc015802500ae0024016812b091a12bc24c84eb01ee10d403a8c6c80af019402b80d280cb00e4012802b1bbe009c666802d003a2b2a02bc039004a155c1a390ab0a620eda01cc0a101a200e405d803900ae0284015801b0052366a02bc0d700720194068802b1b16030c08b80568073034406b80d90462002405085a10072376a06cc0d104620eda06bc0d901ae028400d8b5881b308c406bc62d01a3034429880d380761672068c3470aae09241b740c99dde0d5c58840c3826e126205dcd890036366205ac02b08e202d2055c1c3030d029e0158044814301e40148079010e08c408c408780f2009403284bb08e901e603c808701ae0a7c16a827a80f301e4043c06911f200ac022802302e20e22042c841075d01d60138c4880c70d8c054403786c600da030c5630141017630d85d080b302ec0158d8a80af00242d08057003a009c569802d19a1015e2d08b6d1b2a008c12a83890976376a02ac0b101f1014e2d08df080a31684569404b8b42376a024c7031f46155c139403f804a01a2002cc730b42001201bc135004e4122010c5a1001300dc002c03f0012382c00280511c0100160158def004200ac6f7804b1bce0e0c01f80051bb2014c6a480491b26008c00e838915a2002c5b58bbb0932015c8a98e0f0d461854237802d18e21724702403f805637bc0258de70092364c0028dd9007e147c700838316d6088c1dc4053805637bc0248d9301fe2b44005907d01f1012e01b804b01fe2b42028c40d06a1012e01b802b1bde012c6a483db01f1012e0258499019200da025c0370092364c2418c710a4a012c7028013000a37641da800304fa10a402c404b8092364c00985250682002470580050aaa42ac03183510066000c83980d0809301240028dd900d20d446fe802b1bde007456880270046333c1c482bf092e379c0298498809338140698def00d237f41a886d11a9201240648498809300146ec80091c160d442ae82210892379c27f8027199e0074568800d0096119402485e5084a0b0c21f90bf073e04cc0e890568093123424f80488097002470580051bb211246f384ff0846109c21f848d095201260cf8675073e012c638884f16d500be10f8132801300dc0158def003a2dac5688351005e379c0028dd90012364c01cc2370afa1262017c02b1bde00246c980050192012424c8dd9004e333c5b5821f005e383c15f80391c0900be0178f15108d01261a88d490da200da010c027199d00261a88009093200842be8dfc801302ac0048de700920f2c5b5404981a637bc1f6800b0012379c1a883af0d661ac435486110d3e403470081ef0092086c5b58075014e014402a848906fa411c1a6802708aa10a46678421022a31ba004c0fb003a2b441b180130a4a0d442bf80051bb211e463880211bfa15f41da86d10006126413e8d4908520024702805996d6088c1e68072801301640428534800b00246a482f51c1e03cc0048d4905ea383c0778005001235240308347003a2b440138ccf01863f74071400981a637bc0048dfd00460e242d584bb1c1d002602e80e901a637bc0028d93068e00240b8808680bb0174055cad101fe00da02ec037001a0d040158def0c4a03e2002c0051fca0a3c06c8e0f00ba02ac077405d800a2dac06c8e0f1fca352407484991bce0ca41e586b10d3e017456881252292147c700405d800a3f946a48b6b01b2383c07484991bce0ca4358869f11ca048c7008e050e0a03ca002c05d16d603f40028ad081fb03a424c80fd1a920bd470780ff01dd03f66f383cb01fa03fe015801d1bdd03f66f38dfd18de230a002cb6b00ba31c407e8d4902a603fc28b8005068e1c5c63783910e6103fe07e8d490016017407f81231c0903fe6f380e9093218941c480231bde00ac6fe8c6f1181017602e80fb9bde034e015803680bb004c0698023047e01741c440f980460e22069cdfd200e034a074ce0d06ca03a419b8dfc81e737bc01580ef8b5637f2074c36901a716ac70740c98afa0d4204ec6ed0442082a036c28100d9025e19a826081130aa4077407d82260a8c7f384c704f5019e02d83c31869016e003840080330b6416881e0800f001c00b80f2800f03cc00381d900b6))) (q (q (ReplayFast.packedGroup 5 0x12c47718e3a803f005400380a1085a028472990951aa100561e880070446005400f80770c321bbc1b684c30cee08ac3d6830705d602cc06e85ee803f0f4400380210122020c1b686eb0dde1bc437986190d4a1814835834f0f5a09b41bf82e9060e008c01480b706ce18743408689049a007c2c14021844600841dc80c70e2618241e88223004e41ac30c86ef0ae1009e11185cf006208aa010c22307a215c437886050131005611183d110bd001e01c801504460f4442f8039000e005411184170772168400e83d104460e041bf80210de215c2010c2230c3618148358f0b00ee08ac1368157086e008c06286c8802b00e4003801b0042005400385a10002009c6944015800e00e401b81210002028401e82a322f209ec00a8ef100860b940458383013603548018541117e329c087815310a616f44344015854613042988055005e024a003c04b0cee005402380010046001c08b84971d91012e00a80470096013401c8001009e087c02a8dc2809f3fe410140158096013401c8015007200741e8804700960134000804f0cee1a9408b900d0192018457f404f9ff21eb2023c037008e007458e4047807200dc000804b009a3bec00ac0a109820a8c03e8531008e0052026c037009a009c69b404d809600e40908001004e34ac011805b092e344411b80cb198e03d462d404b8072000400d804b093208dc7038d950446032c0af8c730c0a40cc361404b8072006c0268350807300a4050838b005a0d2400080a1009600e4724804d1c6e081c027808507da04a47264039805a00e4026c4970046001a01cc0a1007201342d080488073012c016802901423f9c13e805500720cac03787ba80ab3ed4168813102260302025c03d0095013e00080a1004e337a025c04d0b42012a026c0a1004e338a025c0a10093009c6704039812604a46c34037806e02842164037806e00041714037858e088c1e885cf0f590036013841a800300e40068001006e006c1a88027083600f42ce4039800200dc00d8351068e155408480390a620a6428c83cf008208ec0e2823708e9011605a81a880870cd419c82e514e100ee2d08d4a80730a6400b4037800200b60508430801b0464000c03900ba015c000828504ee0a7401d802d0a4200dc00681fd0072017402b800104ee0a74142857d00920564118804500ca01d201bc05d00ae000413b829d050a010c01b8044808700e402e8057000209dc14e82850077033c015841701520162000c02d0a4207f401c804300ba015c159827d14e20b0c7bd802b00020134036804b009e00ec0e4808d047a081423686710b423c74547856d1749013e0318001005a) (ReplayFast.packedGroup 4 0x380c0ed81a28003001c0068009000616841d5800b02b20284000809d16da00441e6800518e616bc2d880728017003404740058e1e1bc432c869680070084001800b0142005c019811d0969000e00780130a4a0ed40508001001e004c292800d001200ac13e801703fa030c001862d08520014368805100763c84315801d0c2a374c2e48dec802f00341a8400f801a000401580071bda00745674007801a00241d1800d001200340158053001a001c275400d801e008429884c10da2003400786d10231003e013829f004214c426080010156003c072801704ba0064022802304fe167a00cc021068e14c479d8001003214742cf401980420d1c2988f3b001e005c00085490a4d003e013829b053e008429884c1005209e405c800f005e016c02090150032047a017c029004214c426082850855003e044809f001e041a014c027053e0a6c14580c0804f008429881ce804702f405140218002166a00fc0010b42381a00ac0250011001e00383d1002a007c11185a310be088c1e885af086610d4041836d0dde1bc430c860500ee1eb417483070c16056a00fc015000e028407580a10da210c200ac007014200546a8801f1c76076472985a71ca1007e00a83d1003e10a41a986a30cc602840038d5100420d1c035806700e20122010c0a1091a)) (q (ReplayFast.packedGroup 2 0x16369800111dd000e03488f9000300140008003016200b2002c01b00070034000802b0012168407c8df08003000c0008025014202b40008231005a000e00d8001801a000400f800880030284006838b001a00240018095001a030c006835100060eac0058159001a001c00480210b4213fc0008b6d15a6) (ReplayFast.packedGroup 1 0xa000c00380010069001e0cf80070012000410480ec8013001c01f8001004a017c00a400780020332002c01b000a000403c80af010d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25455 : (runProg 6 (evenMask 217) (s25455,get4 s25455 0) p25455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h70 h73 h88 h89 h104 h120 h122 h123 h126 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u56 := (R u120 Z2840 120)
  have u121 := (R u57 Z2893 57)
  have u128 := (R u120 (R u112 (R u96 Z3310 96) 112) 120)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25455 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4992,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6418,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2021,(R Z7105 u123 123),Z2021,Z2021⟩,⟨Z3318,(R Z7620 u122 122),Z3318,Z3318⟩⟩,⟨⟨Z309,Z5203,Z309,Z309⟩,⟨Z1327,(R Z6710 u123 123),Z1327,Z1327⟩,⟨(R u112 Z2275 112),(R Z7236 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3536,(R (R Z7766 u122 122) u123 123),Z3536,Z3536⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z5745 u126 126),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1559 96),Z6862,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2473 112),(R Z7367 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3860,(R (R Z7852 u122 122) u123 123),Z3860,Z3860⟩⟩,⟨⟨Z768,(R Z6158 u122 122),Z768,Z768⟩,⟨Z1820,(R Z7002 u70 70),Z1820,Z1820⟩,⟨Z2807,(R (R Z7486 u122 122) u123 123),Z2807,Z2807⟩,Z4776⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5064,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1102,Z6473,Z1102,Z1102⟩,⟨(R Z2130 u121 121),Z7138,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3395,(R Z7650 u123 123),Z3395,Z3395⟩⟩,⟨⟨(R Z349 u67 67),Z5249,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1398 89),Z6757,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2328,(R Z7276 u123 123),Z2328,Z2328⟩,⟨Z3633,(R Z7785 u123 123),Z3633,Z3633⟩⟩,⟨⟨Z618,Z5995,Z618,Z618⟩,⟨(R u32 Z1628 32),(R Z6886 u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2554 113),Z7384,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3885⟩,⟨⟨Z894,Z6237,Z894,Z894⟩,⟨Z1860,(R Z7021 u70 70),Z1860,Z1860⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7510 u123 123),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,(R Z4812 u127 127)⟩⟩,⟨⟨⟨Z179,Z5093,Z179,Z179⟩,⟨Z1160,Z6566,Z1160,Z1160⟩,⟨Z2169,(R Z7167 u122 122),Z2169,Z2169⟩,⟨Z3445,Z7668,Z3445,Z3445⟩⟩,⟨⟨Z471,Z5304,Z471,Z471⟩,⟨(R u96 Z1456 96),(R Z6791 u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2352 48),Z7314,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3683,(R Z7805 u122 122),Z3683,Z3683⟩⟩,⟨⟨Z659,(R Z6049 u70 70),Z659,Z659⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6925 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2660 120),Z7413,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4734⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6301,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1920,Z7055,Z1920,Z1920⟩,⟨Z3054,(R Z7558 u122 122),Z3054,Z3054⟩,Z4906⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5146 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1196 u88 88),(R Z6617 u122 122),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2224,Z7196,Z2224,Z2224⟩,⟨Z3495,Z7740,Z3495,Z3495⟩⟩,⟨⟨(R Z507 u73 73),(R Z5479 u126 126),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1511 89),(R Z6827 u123 123),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2428 112),(R Z7340 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3764,(R Z7825 u123 123),Z3764,Z3764⟩⟩,⟨⟨Z704,(R Z6097 u70 70),Z704,Z704⟩,⟨Z1763,(R (R Z6956 u70 70) u122 122),Z1763,Z1763⟩,⟨(R u113 Z2720 113),(R Z7458 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4753⟩,⟨⟨Z1017,Z6354,Z1017,Z1017⟩,⟨(R Z1971 u104 104),Z7078,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z3153 u121 121) u126 126) u127 127),Z7589,(R (R (R Z3153 u121 121) u126 126) u127 127),(R (R (R Z3153 u121 121) u126 126) u127 127)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5014,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1071,Z6434,Z1071,Z1071⟩,⟨(R Z2026 u104 104),Z7111,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z3335,Z7626,Z3335,Z3335⟩⟩,⟨⟨Z320,Z5213,Z320,Z320⟩,⟨(R u89 Z1336 89),(R Z6724 u70 70),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2286 112),Z7257,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3589,Z7770,Z3589,Z3589⟩⟩,⟨⟨Z567,Z5907,Z567,Z567⟩,⟨(R u32 Z1575 32),(R Z6866 u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2483 112),Z7371,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3868⟩,⟨⟨Z774,Z6182,Z774,Z774⟩,⟨Z1830,(R (R Z7007 u70 70) u123 123),Z1830,Z1830⟩,⟨(R u120 Z2817 120),Z7491,(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4782 u126 126)⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5068,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1119,(R Z6486 u123 123),Z1119,Z1119⟩,⟨Z2136,(R Z7149 u122 122),Z2136,Z2136⟩,⟨Z3413,Z7655,Z3413,Z3413⟩⟩,⟨⟨Z354,Z5260,Z354,Z354⟩,⟨(R u32 Z1419 32),Z6769,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2333,(R (R Z7290 u122 122) u123 123),Z2333,Z2333⟩,⟨Z3644,(R Z7792 u123 123),Z3644,Z3644⟩⟩,⟨⟨Z634,Z6010,Z634,Z634⟩,⟨(R u32 Z1634 32),(R Z6891 u70 70),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2602 113),(R Z7389 u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3984⟩,⟨⟨Z920,Z6246,Z920,Z920⟩,⟨(R Z1870 u104 104),(R (R Z7029 u70 70) u123 123),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7534,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z4821⟩⟩,⟨⟨⟨Z184,Z5104,Z184,Z184⟩,⟨Z1167,Z6578,Z1167,Z1167⟩,⟨(R Z2183 u122 122),Z7175,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3451,Z7673,Z3451,Z3451⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5318,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1489 u25 25),(R Z6804 u123 123),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2364 48),Z7319,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3715,(R Z7810 u123 123),Z3715,Z3715⟩⟩,⟨⟨(R Z666 u73 73),(R Z6061 u70 70),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1712,(R (R Z6929 u70 70) u122 122),Z1712,Z1712⟩,⟨(R u120 Z2667 120),(R Z7420 u122 122),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4738⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6317,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1930,Z7060,Z1930,Z1930⟩,⟨(R (R Z3103 u123 123) u128 128),Z7563,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩,Z4911⟩⟩,⟨⟨⟨Z261,Z5154,Z261,Z261⟩,⟨(R u32 Z1203 32),Z6626,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2233,Z7215,Z2233,Z2233⟩,⟨Z3501,(R Z7745 u122 122),Z3501,Z3501⟩⟩,⟨⟨Z512,Z5560,Z512,Z512⟩,⟨(R u32 Z1522 32),(R Z6846 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2434 112),Z7354,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3810,(R Z7831 u122 122),Z3810,Z3810⟩⟩,⟨⟨(R Z719 u70 70),Z6110,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6966 u70 70),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2731,(R Z7466 u123 123),Z2731,Z2731⟩,Z4760⟩,⟨⟨Z1024,Z6366,Z1024,Z1024⟩,⟨(R (R Z1976 u70 70) u104 104),Z7083,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z3163,(R Z7595 u123 123),Z3163,Z3163⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5024,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1089 u81 81),Z6446,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u48 Z2039 48),(R Z7115 u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3372,(R Z7632 u123 123),Z3372,Z3372⟩⟩,⟨⟨Z334,Z5217,Z334,Z334⟩,⟨Z1347,Z6732,Z1347,Z1347⟩,⟨Z2312,(R Z7262 u122 122),Z2312,Z2312⟩,⟨Z3614,(R Z7774 u123 123),Z3614,Z3614⟩⟩,⟨⟨Z590,Z5958,Z590,Z590⟩,⟨(R u32 Z1582 32),(R Z6872 u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2509 113),(R Z7375 u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3876⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6197,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1844,(R Z7012 u70 70),Z1844,Z1844⟩,⟨Z2829,Z7496,Z2829,Z2829⟩,Z4794⟩⟩,⟨⟨⟨(R u3 Z148 3),Z5077,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1130,Z6538,Z1130,Z1130⟩,⟨Z2150,Z7153,Z2150,Z2150⟩,⟨Z3420,Z7659,Z3420,Z3420⟩⟩,⟨⟨Z365,(R Z5266 u126 126),Z365,Z365⟩,⟨(R u32 Z1432 32),Z6773,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2339,Z7300,Z2339,Z2339⟩,⟨Z3661,(R Z7796 u123 123),Z3661,Z3661⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6026,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),(R (R Z6899 u70 70) u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2614 113),(R Z7393 u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4164⟩,⟨⟨Z927,Z6262,Z927,Z927⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7035 u70 70) u122 122),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u57 Z2953 57),(R Z7543 u122 122),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4859⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5116,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1186,(R Z6594 u123 123),Z1186,Z1186⟩,⟨(R Z2187 u122 122),Z7180,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3456,(R (R Z7685 u122 122) u123 123),Z3456,Z3456⟩⟩,⟨⟨Z498,(R Z5429 u126 126),Z498,Z498⟩,⟨(R u89 Z1499 89),(R Z6815 u122 122),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2385 112),(R Z7330 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3741,(R Z7816 u122 122),Z3741,Z3741⟩⟩,⟨⟨Z671,(R Z6070 u70 70),Z671,Z671⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6939 u70 70),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u120 Z2673 120),(R Z7431 u122 122),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z4743⟩,⟨⟨Z989,Z6330,Z989,Z989⟩,⟨Z1943,(R Z7066 u123 123),Z1943,Z1943⟩,⟨Z3108,Z7568,Z3108,Z3108⟩,Z4915⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5167,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z6650,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2240 u123 123),(R Z7224 u122 122),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3517,Z7750,Z3517,Z3517⟩⟩,⟨⟨(R u3 Z520 3),Z5610,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1533 32),Z6852,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2460 48),(R Z7359 u122 122),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3817,Z7836,Z3817,Z3817⟩⟩,⟨⟨Z735,Z6121,Z735,Z735⟩,⟨Z1808,(R Z6973 u70 70),Z1808,Z1808⟩,⟨(R (R (R Z2757 u50 50) u53 53) u56 56),(R Z7471 u122 122),(R (R (R Z2757 u50 50) u53 53) u56 56),(R (R (R Z2757 u50 50) u53 53) u56 56)⟩,(R Z4767 u127 127)⟩,⟨⟨(R Z1036 u88 88),Z6378,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1993,Z7091,Z1993,Z1993⟩,⟨Z3182,(R Z7603 u123 123),Z3182,Z3182⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5059,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R Z1094 u81 81),Z6461,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2084,Z7131,Z2084,Z2084⟩,⟨Z3378,Z7646,Z3378,Z3378⟩⟩,⟨⟨Z341,Z5228,Z341,Z341⟩,⟨Z1380,Z6739,Z1380,Z1380⟩,⟨Z2318,Z7272,Z2318,Z2318⟩,⟨Z3618,Z7778,Z3618,Z3618⟩⟩,⟨⟨Z605,Z5982,Z605,Z605⟩,⟨(R u96 Z1603 96),(R (R Z6881 u122 122) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7379,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3880⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6205,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1852,(R Z7017 u70 70),Z1852,Z1852⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z7502,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,Z4804⟩⟩,⟨⟨⟨Z159,(R Z5087 u127 127),Z159,Z159⟩,⟨(R (R Z1145 u70 70) u88 88),Z6550,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2162,Z7157,Z2162,Z2162⟩,⟨Z3437,Z7663,Z3437,Z3437⟩⟩,⟨⟨Z379,Z5277,Z379,Z379⟩,⟨(R u96 Z1446 96),(R Z6777 u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2343,Z7307,Z2343,Z2343⟩,⟨Z3668,(R Z7800 u122 122),Z3668,Z3668⟩⟩,⟨⟨Z652,(R Z6038 u70 70),Z652,Z652⟩,⟨(R u96 Z1648 96),(R Z6918 u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2648,Z7404,Z2648,Z2648⟩,Z4220⟩,⟨⟨(R Z933 u81 81),(R Z6282 u122 122),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1906,Z7046,Z1906,Z1906⟩,⟨Z2962,(R Z7549 u122 122),Z2962,Z2962⟩,Z4878⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5139,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1190,Z6602,Z1190,Z1190⟩,⟨Z2205,(R Z7185 u122 122),Z2205,Z2205⟩,⟨Z3488,Z7734,Z3488,Z3488⟩⟩,⟨⟨Z502,Z5464,Z502,Z502⟩,⟨(R u89 Z1505 89),Z6822,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2404 48),Z7335,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3760,(R Z7820 u122 122),Z3760,Z3760⟩⟩,⟨⟨Z692,(R Z6086 u70 70),Z692,Z692⟩,⟨Z1759,(R Z6947 u70 70),Z1759,Z1759⟩,⟨(R u113 Z2713 113),(R Z7450 u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4748⟩,⟨⟨Z1003,(R Z6343 u123 123),Z1003,Z1003⟩,⟨Z1955,Z7072,Z1955,Z1955⟩,⟨(R u57 Z3118 57),(R Z7575 u122 122),(R u57 Z3118 57),(R u57 Z3118 57)⟩,(R Z4920 u127 127)⟩⟩,⟨⟨⟨Z300,(R Z5185 u126 126),Z300,Z300⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6686,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2261 48),Z7229,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3525,(R Z7756 u122 122),Z3525,Z3525⟩⟩,⟨⟨Z544,Z5720,Z544,Z544⟩,⟨(R u96 Z1547 96),Z6856,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2468 48),Z7363,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3825,(R (R Z7846 u122 122) u123 123),Z3825,Z3825⟩⟩,⟨⟨Z740,Z6138,Z740,Z740⟩,⟨(R Z1815 u67 67),(R (R Z6979 u70 70) u122 122),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u120 Z2773 120),(R Z7480 u122 122),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4771⟩,⟨⟨(R Z1041 u88 88),(R Z6394 u123 123),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2014,Z7097,Z2014,Z2014⟩,⟨Z3236,Z7611,Z3236,Z3236⟩,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4993,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6422,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2022,Z7108,Z2022,Z2022⟩,⟨Z3322,(R Z7621 u123 123),Z3322,Z3322⟩⟩,⟨⟨Z310,Z5208,Z310,Z310⟩,⟨(R Z1330 u25 25),(R Z6715 u70 70),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2279 112),Z7248,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3540,(R Z7767 u122 122),Z3540,Z3540⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z5746 u127 127),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1570 u126 126),Z6863,(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨(R u112 Z2476 112),(R Z7368 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3861⟩,⟨⟨Z771,(R Z6162 u123 123),Z771,Z771⟩,⟨Z1821,(R Z7004 u70 70),Z1821,Z1821⟩,⟨(R (R (R Z2808 u51 51) u53 53) u56 56),(R Z7487 u122 122),(R (R (R Z2808 u51 51) u53 53) u56 56),(R (R (R Z2808 u51 51) u53 53) u56 56)⟩,Z4777⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5065,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1105,Z6478,Z1105,Z1105⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7142 u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3397,Z7652,Z3397,Z3397⟩⟩,⟨⟨(R Z351 u67 67),Z5253,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1400 89),Z6765,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2329,(R Z7280 u122 122),Z2329,Z2329⟩,⟨Z3635,(R Z7788 u122 122),Z3635,Z3635⟩⟩,⟨⟨Z621,Z5998,Z621,Z621⟩,⟨(R u32 Z1629 32),(R Z6887 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2555 113),(R Z7385 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3886⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6238,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1865 u104 104),(R (R Z7024 u70 70) u122 122),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7528 u122 122),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,Z4816⟩⟩,⟨⟨⟨Z180,Z5097,Z180,Z180⟩,⟨Z1161,Z6569,Z1161,Z1161⟩,⟨Z2171,(R (R Z7170 u122 122) u123 123),Z2171,Z2171⟩,⟨Z3446,Z7669,Z3446,Z3446⟩⟩,⟨⟨Z472,(R Z5305 u126 126),Z472,Z472⟩,⟨Z1466,Z6793,Z1466,Z1466⟩,⟨(R u48 Z2360 48),Z7315,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3686,(R Z7806 u123 123),Z3686,Z3686⟩⟩,⟨⟨Z660,(R Z6050 u70 70),Z660,Z660⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6926 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2661 120),Z7414,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z4735⟩,⟨⟨Z967,Z6302,Z967,Z967⟩,⟨Z1922,Z7056,Z1922,Z1922⟩,⟨Z3078,(R Z7559 u123 123),Z3078,Z3078⟩,Z4907⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5147 u127 127),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1197 u88 88),(R Z6618 u122 122),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2226,Z7198,Z2226,Z2226⟩,⟨Z3496,Z7741,Z3496,Z3496⟩⟩,⟨⟨(R Z508 u73 73),Z5537,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1512,Z6839,Z1512,Z1512⟩,⟨(R u112 Z2429 112),(R Z7341 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3794,(R Z7827 u122 122),Z3794,Z3794⟩⟩,⟨⟨Z707,(R Z6098 u70 70),Z707,Z707⟩,⟨Z1765,(R (R Z6957 u70 70) u123 123),Z1765,Z1765⟩,⟨(R u113 Z2724 113),(R Z7459 u123 123),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4754⟩,⟨⟨Z1018,Z6361,Z1018,Z1018⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z7079 u122 122),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R (R (R Z3154 u121 121) u126 126) u127 127),Z7590,(R (R (R Z3154 u121 121) u126 126) u127 127),(R (R (R Z3154 u121 121) u126 126) u127 127)⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5015,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z6437 u122 122),Z1076,Z1076⟩,⟨(R Z2027 u104 104),Z7112,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3337,(R Z7627 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z328,Z5214,Z328,Z328⟩,⟨(R u89 Z1338 89),(R Z6726 u70 70),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2287 112),Z7258,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3595,Z7771,Z3595,Z3595⟩⟩,⟨⟨Z579,(R Z5953 u70 70),Z579,Z579⟩,⟨(R u32 Z1576 32),(R Z6867 u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R u112 (R Z2487 u104 104) 112) u128 128),Z7372,(R (R u112 (R Z2487 u104 104) 112) u128 128),(R (R u112 (R Z2487 u104 104) 112) u128 128)⟩,Z3873⟩,⟨⟨Z775,Z6185,Z775,Z775⟩,⟨Z1832,(R Z7008 u70 70),Z1832,Z1832⟩,⟨(R u120 Z2819 120),Z7492,(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z4784⟩⟩,⟨⟨⟨(R u3 Z113 3),Z5070,(R u3 Z113 3),(R u3 Z113 3)⟩,⟨Z1121,Z6489,Z1121,Z1121⟩,⟨Z2144,(R Z7150 u123 123),Z2144,Z2144⟩,⟨Z3415,Z7656,Z3415,Z3415⟩⟩,⟨⟨Z356,Z5261,Z356,Z356⟩,⟨(R u32 Z1424 32),Z6770,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2334,Z7295,Z2334,Z2334⟩,⟨Z3654,Z7793,Z3654,Z3654⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6014,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),(R Z6894 u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2604 113),(R Z7390 u123 123),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4052⟩,⟨⟨Z921,Z6253,Z921,Z921⟩,⟨Z1871,(R (R Z7031 u70 70) u122 122),Z1871,Z1871⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7535,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4854⟩⟩,⟨⟨⟨Z185,Z5106,Z185,Z185⟩,⟨Z1172,Z6581,Z1172,Z1172⟩,⟨Z2184,Z7176,Z2184,Z2184⟩,⟨Z3452,(R Z7675 u122 122),Z3452,Z3452⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5368,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1490,Z6808,Z1490,Z1490⟩,⟨(R u112 Z2375 112),Z7320,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3733,(R Z7812 u122 122),Z3733,Z3733⟩⟩,⟨⟨(R Z667 u73 73),(R Z6062 u70 70),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1723,(R (R Z6930 u70 70) u123 123),Z1723,Z1723⟩,⟨Z2670,(R Z7421 u123 123),Z2670,Z2670⟩,Z4740⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6318,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1931,Z7063,Z1931,Z1931⟩,⟨(R (R Z3104 u122 122) u128 128),(R (R Z7564 u122 122) u123 123),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩,Z4912⟩⟩,⟨⟨⟨Z262,Z5157,Z262,Z262⟩,⟨(R u32 Z1206 32),Z6634,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2236 u123 123),Z7217,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3505,Z7747,Z3505,Z3505⟩⟩,⟨⟨(R u3 Z517 3),Z5561,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1523 32),Z6848,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2436 112),Z7355,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3811,(R Z7832 u123 123),Z3811,Z3811⟩⟩,⟨⟨Z720,Z6113,Z720,Z720⟩,⟨Z1796,(R (R Z6968 u70 70) u122 122),Z1796,Z1796⟩,⟨Z2734,Z7468,Z2734,Z2734⟩,Z4761⟩,⟨⟨Z1025,Z6370,Z1025,Z1025⟩,⟨Z1977,Z7087,Z1977,Z1977⟩,⟨Z3175,Z7596,Z3175,Z3175⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5030,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1090 u81 81),Z6453,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u48 Z2045 48),(R Z7116 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3373,Z7643,Z3373,Z3373⟩⟩,⟨⟨Z335,Z5224,Z335,Z335⟩,⟨Z1350,Z6733,Z1350,Z1350⟩,⟨Z2313,(R Z7263 u123 123),Z2313,Z2313⟩,⟨Z3615,Z7775,Z3615,Z3615⟩⟩,⟨⟨Z591,Z5966,Z591,Z591⟩,⟨(R u96 Z1599 96),(R Z6875 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2511 113),Z7376,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3877⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6198,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1846,(R (R Z7013 u70 70) u122 122),Z1846,Z1846⟩,⟨Z2832,(R Z7498 u122 122),Z2832,Z2832⟩,Z4799⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5082,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1139,Z6541,Z1139,Z1139⟩,⟨Z2153,Z7154,Z2153,Z2153⟩,⟨Z3424,Z7660,Z3424,Z3424⟩⟩,⟨⟨Z374,(R Z5267 u127 127),Z374,Z374⟩,⟨(R u96 Z1440 96),Z6774,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2340,Z7302,Z2340,Z2340⟩,⟨Z3663,Z7797,Z3663,Z3663⟩⟩,⟨⟨Z646,(R Z6030 u70 70),Z646,Z646⟩,⟨(R u96 Z1643 96),(R Z6901 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2617 113),(R (R Z7395 u122 122) u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4172⟩,⟨⟨(R Z930 u81 81),Z6265,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7036 u70 70) u123 123),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u57 Z2956 57),(R Z7544 u123 123),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4860⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5128,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1187,Z6597,Z1187,Z1187⟩,⟨(R Z2188 u122 122),Z7181,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3458,(R Z7686 u122 122),Z3458,Z3458⟩⟩,⟨⟨Z499,Z5433,Z499,Z499⟩,⟨Z1500,(R Z6816 u123 123),Z1500,Z1500⟩,⟨(R u112 Z2387 112),Z7331,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3756,(R Z7817 u123 123),Z3756,Z3756⟩⟩,⟨⟨Z676,(R Z6073 u70 70),Z676,Z676⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6943 u70 70) u122 122),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2678,(R Z7432 u123 123),Z2678,Z2678⟩,Z4744⟩,⟨⟨Z992,(R Z6338 u122 122),Z992,Z992⟩,⟨Z1945,Z7067,Z1945,Z1945⟩,⟨Z3109,Z7569,Z3109,Z3109⟩,Z4916⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5172,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 Z1281 89),Z6658,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2241 u123 123),(R Z7225 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3519,(R Z7751 u122 122),Z3519,Z3519⟩⟩,⟨⟨(R u3 Z529 3),Z5658,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1534 32),(R Z6853 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2462 48),(R Z7360 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3820,(R (R Z7840 u122 122) u123 123),Z3820,Z3820⟩⟩,⟨⟨Z736,Z6122,Z736,Z736⟩,⟨Z1812,(R Z6975 u70 70),Z1812,Z1812⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7472 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4768⟩,⟨⟨(R Z1037 u88 88),Z6381,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1996,(R Z7092 u122 122),Z1996,Z1996⟩,⟨Z3184,Z7606,Z3184,Z3184⟩,(R Z4935 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5060,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1095,Z6462,Z1095,Z1095⟩,⟨(R u57 Z2089 57),Z7133,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3380,Z7647,Z3380,Z3380⟩⟩,⟨⟨Z346,Z5230,Z346,Z346⟩,⟨(R u89 Z1388 89),(R Z6745 u122 122),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2319,Z7273,Z2319,Z2319⟩,⟨Z3619,(R Z7779 u122 122),Z3619,Z3619⟩⟩,⟨⟨Z614,Z5990,Z614,Z614⟩,⟨(R u96 Z1604 96),(R Z6882 u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2549 113),(R Z7380 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3881⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6206,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1853,(R Z7018 u70 70),Z1853,Z1853⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z7503,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩,Z4805⟩⟩,⟨⟨⟨Z160,Z5088,Z160,Z160⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z6557 u122 122),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2164,(R Z7160 u122 122),Z2164,Z2164⟩,⟨Z3439,(R Z7664 u122 122),Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z5280,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u96 Z1450 96),Z6778,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2344,Z7310,Z2344,Z2344⟩,⟨Z3670,(R Z7801 u123 123),Z3670,Z3670⟩⟩,⟨⟨Z653,(R Z6041 u70 70),Z653,Z653⟩,⟨(R u96 Z1650 96),(R Z6922 u70 70),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u56 56),(R Z7408 u122 122),(R (R (R Z2649 u50 50) u51 51) u56 56),(R (R (R Z2649 u50 50) u51 51) u56 56)⟩,Z4228⟩,⟨⟨(R Z934 u81 81),(R Z6286 u123 123),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1912,(R Z7050 u122 122),Z1912,Z1912⟩,⟨Z2965,(R Z7550 u123 123),Z2965,Z2965⟩,(R (R Z4903 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5140,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1191,Z6610,Z1191,Z1191⟩,⟨Z2209,(R Z7186 u123 123),Z2209,Z2209⟩,⟨Z3489,Z7737,Z3489,Z3489⟩⟩,⟨⟨Z503,Z5473,Z503,Z503⟩,⟨Z1507,Z6823,Z1507,Z1507⟩,⟨(R u48 Z2405 48),Z7336,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3761,(R Z7821 u123 123),Z3761,Z3761⟩⟩,⟨⟨Z694,(R (R Z6089 u70 70) u122 122),Z694,Z694⟩,⟨Z1760,(R Z6950 u70 70),Z1760,Z1760⟩,⟨(R u113 Z2714 113),(R Z7451 u123 123),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4749 u126 126)⟩,⟨⟨Z1005,Z6346,Z1005,Z1005⟩,⟨Z1956,Z7073,Z1956,Z1956⟩,⟨Z3121,(R Z7576 u123 123),Z3121,Z3121⟩,Z4921⟩⟩,⟨⟨⟨(R u3 Z305 3),(R Z5186 u127 127),(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6694 u123 123),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2269 112),Z7230,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3528,(R Z7760 u122 122),Z3528,Z3528⟩⟩,⟨⟨Z548,Z5727,Z548,Z548⟩,⟨(R u96 Z1548 96),Z6857,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2469 48),Z7364,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3830,(R Z7848 u123 123),Z3830,Z3830⟩⟩,⟨⟨Z747,Z6142,Z747,Z747⟩,⟨(R Z1817 u67 67),(R (R Z6980 u70 70) u123 123),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u120 Z2776 120),(R Z7481 u123 123),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4773⟩,⟨⟨Z1042,Z6402,Z1042,Z1042⟩,⟨Z2015,Z7099,Z2015,Z2015⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7614,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5002,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6426,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z2024 u104 104),Z7109,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3328,(R Z7624 u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u3 Z317 3),Z5211,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1333,(R Z6719 u70 70),Z1333,Z1333⟩,⟨(R u112 Z2280 112),Z7249,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3542,(R Z7768 u123 123),Z3542,Z3542⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z5879 u70 70),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),Z6864,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2477 112),Z7369,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3863⟩,⟨⟨Z772,Z6166,Z772,Z772⟩,⟨Z1822,(R Z7005 u70 70),Z1822,Z1822⟩,⟨(R (R (R Z2810 u51 51) u53 53) u56 56),(R Z7488 u123 123),(R (R (R Z2810 u51 51) u53 53) u56 56),(R (R (R Z2810 u51 51) u53 53) u56 56)⟩,Z4778⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5066,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1114,(R Z6481 u122 122),Z1114,Z1114⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7143 u123 123),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3399,Z7653,Z3399,Z3399⟩⟩,⟨⟨(R Z352 u67 67),Z5258,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1403,Z6766,Z1403,Z1403⟩,⟨Z2331,(R Z7284 u122 122),Z2331,Z2331⟩,⟨Z3639,(R Z7789 u123 123),Z3639,Z3639⟩⟩,⟨⟨Z622,Z6002,Z622,Z622⟩,⟨(R u32 Z1630 32),(R Z6888 u70 70),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2558 113),(R Z7386 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3976⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6242,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1866 u104 104),(R (R Z7025 u70 70) u123 123),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7529 u123 123),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,Z4817⟩⟩,⟨⟨⟨Z181,(R Z5100 u126 126),Z181,Z181⟩,⟨Z1164,Z6570,Z1164,Z1164⟩,⟨Z2177,(R Z7171 u122 122),Z2177,Z2177⟩,⟨Z3447,(R Z7670 u122 122),Z3447,Z3447⟩⟩,⟨⟨Z475,(R Z5306 u127 127),Z475,Z475⟩,⟨Z1482,Z6798,Z1482,Z1482⟩,⟨(R u48 Z2362 48),(R Z7317 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3697,Z7808,Z3697,Z3697⟩⟩,⟨⟨Z664,(R Z6053 u70 70),Z664,Z664⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6927 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,Z7416,Z2664,Z2664⟩,Z4736⟩,⟨⟨Z971,Z6309,Z971,Z971⟩,⟨Z1923,Z7058,Z1923,Z1923⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7561 u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,Z4908⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5148,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1198 u88 88),(R Z6622 u123 123),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2228,(R Z7200 u123 123),Z2228,Z2228⟩,⟨Z3498,Z7742,Z3498,Z3498⟩⟩,⟨⟨(R Z509 u73 73),Z5543,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1516,Z6841,Z1516,Z1516⟩,⟨(R u112 Z2431 112),Z7342,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3795,Z7829,Z3795,Z3795⟩⟩,⟨⟨Z716,Z6102,Z716,Z716⟩,⟨Z1770,(R Z6959 u70 70),Z1770,Z1770⟩,⟨(R u113 Z2725 113),Z7460,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4757⟩,⟨⟨Z1019,Z6362,Z1019,Z1019⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z7080 u123 123),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R (R Z3156 u121 121) u126 126),Z7592,(R (R Z3156 u121 121) u126 126),(R (R Z3156 u121 121) u126 126)⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5016,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z6438 u122 122),Z1082,Z1082⟩,⟨(R Z2028 u104 104),Z7113,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3339,(R (R Z7630 u122 122) u123 123),Z3339,Z3339⟩⟩,⟨⟨Z329,Z5215,Z329,Z329⟩,⟨(R u89 Z1339 89),(R (R Z6728 u70 70) u122 122),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2295,Z7260,Z2295,Z2295⟩,⟨Z3596,Z7772,Z3596,Z3596⟩⟩,⟨⟨Z581,(R Z5954 u70 70),Z581,Z581⟩,⟨(R u32 Z1578 32),Z6868,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2506 113),Z7373,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3874⟩,⟨⟨Z777,Z6186,Z777,Z777⟩,⟨Z1834,(R Z7009 u70 70),Z1834,Z1834⟩,⟨(R u120 Z2820 120),Z7493,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4785⟩⟩,⟨⟨⟨Z141,(R Z5071 u126 126),Z141,Z141⟩,⟨Z1126,Z6490,Z1126,Z1126⟩,⟨Z2145,Z7151,Z2145,Z2145⟩,⟨Z3417,(R Z7657 u122 122),Z3417,Z3417⟩⟩,⟨⟨Z357,Z5263,Z357,Z357⟩,⟨(R u32 Z1430 32),Z6771,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2335,Z7297,Z2335,Z2335⟩,⟨Z3658,(R (R Z7794 u122 122) u123 123),Z3658,Z3658⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6018 u122 122),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1637 32),(R Z6896 u70 70),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u113 Z2605 113),Z7391,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4056⟩,⟨⟨Z923,Z6258,Z923,Z923⟩,⟨Z1873,(R (R Z7032 u70 70) u123 123),Z1873,Z1873⟩,⟨(R u57 Z2949 57),(R Z7536 u122 122),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4857 u126 126)⟩⟩,⟨⟨⟨Z186,Z5107,Z186,Z186⟩,⟨Z1173,Z6586,Z1173,Z1173⟩,⟨(R Z2185 u122 122),Z7178,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3454,Z7678,Z3454,Z3454⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5422,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1497 89),Z6810,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2376 112),Z7322,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3735,(R Z7813 u123 123),Z3735,Z3735⟩⟩,⟨⟨(R Z669 u73 73),(R Z6065 u70 70),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6931 u70 70),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u120 Z2671 120),Z7425,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z4741⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6322,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1934,Z7064,Z1934,Z1934⟩,⟨Z3105,(R Z7565 u122 122),Z3105,Z3105⟩,Z4913⟩⟩,⟨⟨⟨Z263,Z5160,Z263,Z263⟩,⟨(R u32 Z1209 32),(R Z6641 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2238 u123 123),Z7218,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3514,Z7748,Z3514,Z3514⟩⟩,⟨⟨Z518,Z5563,Z518,Z518⟩,⟨(R u32 Z1531 32),Z6849,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2456 48),Z7356,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3813,(R Z7834 u122 122),Z3813,Z3813⟩⟩,⟨⟨(R Z721 u70 70),Z6114,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1797,(R (R Z6969 u70 70) u123 123),Z1797,Z1797⟩,⟨Z2754,Z7469,Z2754,Z2754⟩,Z4762⟩,⟨⟨Z1029,Z6373,Z1029,Z1029⟩,⟨Z1989,Z7088,Z1989,Z1989⟩,⟨Z3176,Z7600,Z3176,Z3176⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z5057,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1091 u81 81),Z6454,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u48 Z2048 48),Z7128,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3375,Z7644,Z3375,Z3375⟩⟩,⟨⟨Z336,Z5225,Z336,Z336⟩,⟨(R Z1359 u122 122),Z6735,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2315,Z7268,Z2315,Z2315⟩,⟨Z3616,Z7776,Z3616,Z3616⟩⟩,⟨⟨Z593,Z5974,Z593,Z593⟩,⟨(R u96 Z1600 96),(R Z6876 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2513 113),Z7377,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3878⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6201,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1847,(R (R Z7014 u70 70) u123 123),Z1847,Z1847⟩,⟨(R Z2839 u127 127),(R Z7499 u123 123),(R Z2839 u127 127),(R Z2839 u127 127)⟩,Z4802⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5083,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R (R Z1142 u70 70) u88 88),Z6542,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2156,(R Z7155 u122 122),Z2156,Z2156⟩,⟨Z3433,Z7661,Z3433,Z3433⟩⟩,⟨⟨Z377,Z5269,Z377,Z377⟩,⟨(R u96 Z1444 96),Z6775,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2341,(R Z7304 u122 122),Z2341,Z2341⟩,⟨Z3665,Z7798,Z3665,Z3665⟩⟩,⟨⟨Z647,(R Z6034 u70 70),Z647,Z647⟩,⟨(R u96 Z1644 96),(R Z6909 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2626 u123 123),(R Z7396 u122 122),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z4196⟩,⟨⟨(R Z931 u81 81),Z6273,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1899,Z7038,Z1899,Z1899⟩,⟨Z2958,Z7545,Z2958,Z2958⟩,Z4868⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5133,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1188,Z6598,Z1188,Z1188⟩,⟨Z2189,Z7182,Z2189,Z2189⟩,⟨Z3460,(R Z7687 u123 123),Z3460,Z3460⟩⟩,⟨⟨Z500,Z5455,Z500,Z500⟩,⟨(R u89 Z1503 89),Z6817,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2389 112),Z7333,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3758,Z7818,Z3758,Z3758⟩⟩,⟨⟨Z679,(R Z6074 u70 70),Z679,Z679⟩,⟨Z1749,(R (R Z6944 u70 70) u123 123),Z1749,Z1749⟩,⟨(R u113 Z2708 113),Z7444,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4745⟩,⟨⟨Z993,(R Z6341 u123 123),Z993,Z993⟩,⟨Z1948,Z7069,Z1948,Z1948⟩,⟨(R u57 Z3112 57),Z7571,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4918⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5173,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6677 u122 122),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2253 48),Z7226,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3521,(R Z7752 u123 123),Z3521,Z3521⟩⟩,⟨⟨(R u3 Z530 3),Z5675,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1535 32),(R Z6854 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2464 48),Z7361,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3821,(R Z7841 u122 122),Z3821,Z3821⟩⟩,⟨⟨Z737,Z6130,Z737,Z737⟩,⟨(R Z1813 u67 67),(R Z6976 u70 70),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u120 Z2764 120),(R Z7476 u122 122),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4769⟩,⟨⟨(R Z1038 u88 88),(R Z6389 u122 122),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2001,(R Z7093 u123 123),Z2001,Z2001⟩,⟨Z3222,(R Z7609 u122 122),Z3222,Z3222⟩,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5062,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1098,Z6465,Z1098,Z1098⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7134 u122 122),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3392,Z7648,Z3392,Z3392⟩⟩,⟨⟨(R Z347 u67 67),(R Z5234 u127 127),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1389 89),(R Z6746 u123 123),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2326,Z7274,Z2326,Z2326⟩,⟨Z3620,(R Z7780 u123 123),Z3620,Z3620⟩⟩,⟨⟨Z616,Z5993,Z616,Z616⟩,⟨(R u96 Z1606 96),(R Z6883 u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2551 113),(R Z7381 u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3883⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6218,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1854,(R (R Z7019 u70 70) u122 122),Z1854,Z1854⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),Z7505,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩,Z4808⟩⟩,⟨⟨⟨Z161,Z5091,Z161,Z161⟩,⟨Z1148,(R Z6558 u122 122),Z1148,Z1148⟩,⟨Z2166,(R Z7164 u122 122),Z2166,Z2166⟩,⟨Z3441,(R Z7665 u123 123),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z5286,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u96 Z1451 96),Z6784,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2345,Z7312,Z2345,Z2345⟩,⟨Z3675,Z7802,Z3675,Z3675⟩⟩,⟨⟨Z654,(R Z6042 u70 70),Z654,Z654⟩,⟨(R u96 Z1653 96),(R Z6923 u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u56 56),(R Z7409 u123 123),(R (R (R Z2651 u50 50) u51 51) u56 56),(R (R (R Z2651 u50 50) u51 51) u56 56)⟩,Z4536⟩,⟨⟨Z936,Z6290,Z936,Z936⟩,⟨Z1918,Z7053,Z1918,Z1918⟩,⟨(R u57 Z3003 57),Z7551,(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4904⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5143,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z6614,Z1193,Z1193⟩,⟨Z2217,Z7187,Z2217,Z2217⟩,⟨Z3491,(R Z7738 u122 122),Z3491,Z3491⟩⟩,⟨⟨Z504,Z5474,Z504,Z504⟩,⟨(R u89 Z1509 89),Z6824,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2409 48),Z7337,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3762,Z7822,Z3762,Z3762⟩⟩,⟨⟨Z695,(R (R Z6090 u70 70) u122 122),Z695,Z695⟩,⟨Z1761,(R Z6952 u70 70),Z1761,Z1761⟩,⟨(R u113 Z2718 113),Z7454,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4751⟩,⟨⟨Z1014,Z6349,Z1014,Z1014⟩,⟨Z1958,Z7075,Z1958,Z1958⟩,⟨Z3151,Z7577,Z3151,Z3151⟩,Z4922⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5197,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1307,(R (R Z6702 u122 122) u123 123),Z1307,Z1307⟩,⟨(R u112 Z2273 112),Z7231,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3531,(R Z7763 u122 122),Z3531,Z3531⟩⟩,⟨⟨Z557,Z5733,Z557,Z557⟩,⟨(R u96 Z1556 96),(R Z6860 u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2471 48),Z7365,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3854,(R Z7850 u122 122),Z3854,Z3854⟩⟩,⟨⟨Z749,Z6150,Z749,Z749⟩,⟨Z1818,(R Z6994 u70 70),Z1818,Z1818⟩,⟨(R Z2785 u126 126),(R Z7483 u122 122),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4774⟩,⟨⟨Z1044,Z6410,Z1044,Z1044⟩,⟨Z2016,Z7100,Z2016,Z2016⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7615 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z5007,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1070,Z6430,Z1070,Z1070⟩,⟨(R Z2025 u104 104),Z7110,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3333,(R Z7625 u123 123),Z3333,Z3333⟩⟩,⟨⟨(R u3 Z318 3),Z5212,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u89 Z1335 89),(R Z6722 u70 70),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2281 112),Z7252,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3566,Z7769,Z3566,Z3566⟩⟩,⟨⟨Z565,Z5895,Z565,Z565⟩,⟨(R u32 Z1574 32),Z6865,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2480 112),Z7370,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3866⟩,⟨⟨Z773,Z6177,Z773,Z773⟩,⟨Z1828,(R (R Z7006 u70 70) u122 122),Z1828,Z1828⟩,⟨(R (R Z2813 u51 51) u53 53),Z7489,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4779⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5067,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1117,(R Z6482 u122 122),Z1117,Z1117⟩,⟨(R (R Z2135 u73 73) u121 121),Z7144,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3412,Z7654,Z3412,Z3412⟩⟩,⟨⟨Z353,Z5259,Z353,Z353⟩,⟨(R Z1411 u123 123),Z6767,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2332,Z7286,Z2332,Z2332⟩,⟨Z3641,(R Z7791 u122 122),Z3641,Z3641⟩⟩,⟨⟨Z628,Z6006,Z628,Z628⟩,⟨(R u32 Z1633 32),(R Z6889 u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2574 u122 122),Z7388,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3980⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6245,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1869 u104 104),(R (R Z7028 u70 70) u122 122),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7532,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z4818⟩⟩,⟨⟨⟨Z182,(R Z5101 u127 127),Z182,Z182⟩,⟨Z1165,Z6574,Z1165,Z1165⟩,⟨Z2180,(R Z7172 u123 123),Z2180,Z2180⟩,⟨Z3449,(R Z7671 u123 123),Z3449,Z3449⟩⟩,⟨⟨Z478,(R (R Z5312 u126 126) u127 127),Z478,Z478⟩,⟨Z1486,(R Z6803 u122 122),Z1486,Z1486⟩,⟨(R u48 Z2363 48),(R Z7318 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3710,(R Z7809 u122 122),Z3710,Z3710⟩⟩,⟨⟨(R Z665 u73 73),(R Z6054 u70 70),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6928 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2666 120),Z7418,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z4737⟩,⟨⟨Z980,Z6314,Z980,Z980⟩,⟨Z1924,Z7059,Z1924,Z1924⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z7562 u123 123),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,Z4910⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5152,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1199 u88 88),Z6625,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2230,Z7202,Z2230,Z2230⟩,⟨Z3500,Z7744,Z3500,Z3500⟩⟩,⟨⟨(R Z510 u73 73),Z5552,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1521 32),(R Z6845 u122 122),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2432 112),Z7353,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3799,(R (R Z7830 u122 122) u123 123),Z3799,Z3799⟩⟩,⟨⟨(R Z718 u70 70),Z6106,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u3 Z1772 3),(R Z6961 u70 70),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u113 Z2726 113),(R Z7465 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4758⟩,⟨⟨Z1023,Z6365,Z1023,Z1023⟩,⟨(R (R Z1974 u70 70) u104 104),Z7082,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z7594 u122 122),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z5020 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,(R Z6442 u123 123),Z1083,Z1083⟩,⟨(R u48 Z2035 48),Z7114,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3340,(R Z7631 u122 122),Z3340,Z3340⟩⟩,⟨⟨Z330,Z5216,Z330,Z330⟩,⟨(R u89 Z1341 89),(R (R Z6729 u70 70) u123 123),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2308,Z7261,Z2308,Z2308⟩,⟨Z3613,(R Z7773 u122 122),Z3613,Z3613⟩⟩,⟨⟨Z588,(R Z5955 u70 70),Z588,Z588⟩,⟨(R u32 Z1581 32),(R Z6871 u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2507 113),(R Z7374 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3875⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6193,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1843,(R Z7010 u70 70),Z1843,Z1843⟩,⟨(R u120 Z2823 120),Z7494,(R u120 Z2823 120),(R u120 Z2823 120)⟩,Z4790⟩⟩,⟨⟨⟨(R u3 Z146 3),(R Z5072 u127 127),(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1128,Z6534,Z1128,Z1128⟩,⟨Z2146,Z7152,Z2146,Z2146⟩,⟨Z3418,(R Z7658 u123 123),Z3418,Z3418⟩⟩,⟨⟨Z359,Z5265,Z359,Z359⟩,⟨(R u32 Z1431 32),Z6772,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2338,Z7298,Z2338,Z2338⟩,⟨Z3660,(R Z7795 u122 122),Z3660,Z3660⟩⟩,⟨⟨(R Z642 u5 5),(R Z6022 u123 123),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u32 Z1639 32),(R (R Z6898 u70 70) u122 122),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2613 113),(R Z7392 u122 122),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4124⟩,⟨⟨Z926,Z6261,Z926,Z926⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7034 u70 70) u122 122) u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u57 Z2952 57),(R Z7537 u123 123),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4858 u127 127)⟩⟩,⟨⟨⟨Z187,Z5110,Z187,Z187⟩,⟨Z1185,(R Z6590 u122 122),Z1185,Z1185⟩,⟨(R Z2186 u122 122),Z7179,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3455,(R Z7679 u122 122),Z3455,Z3455⟩⟩,⟨⟨Z497,Z5424,Z497,Z497⟩,⟨(R u89 Z1498 89),Z6813,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2378 112),(R Z7329 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3739,(R (R Z7815 u122 122) u123 123),Z3739,Z3739⟩⟩,⟨⟨(R Z670 u73 73),(R Z6066 u70 70),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6937 u70 70),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u120 Z2672 120),Z7427,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z4742⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6329,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1942,(R Z7065 u122 122),Z1942,Z1942⟩,⟨(R u57 Z3106 57),(R Z7566 u123 123),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4914⟩⟩,⟨⟨⟨Z267,Z5162,Z267,Z267⟩,⟨(R u32 Z1215 32),(R Z6646 u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2239 u123 123),Z7220,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3515,Z7749,Z3515,Z3515⟩⟩,⟨⟨Z519,Z5603,Z519,Z519⟩,⟨(R u32 Z1532 32),Z6851,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2458 48),Z7358,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3816,(R Z7835 u123 123),Z3816,Z3816⟩⟩,⟨⟨(R Z723 u70 70),Z6118,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1799,(R Z6970 u70 70),Z1799,Z1799⟩,⟨(R (R (R Z2756 u50 50) u53 53) u56 56),Z7470,(R (R (R Z2756 u50 50) u53 53) u56 56),(R (R (R Z2756 u50 50) u53 53) u56 56)⟩,Z4763⟩,⟨⟨Z1031,Z6374,Z1031,Z1031⟩,⟨Z1990,Z7090,Z1990,Z1990⟩,⟨Z3181,(R Z7602 u122 122),Z3181,Z3181⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5058,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1093 u81 81),Z6458,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2083,Z7130,Z2083,Z2083⟩,⟨Z3376,Z7645,Z3376,Z3376⟩⟩,⟨⟨Z340,Z5226,Z340,Z340⟩,⟨Z1360,Z6736,Z1360,Z1360⟩,⟨Z2316,(R Z7269 u122 122),Z2316,Z2316⟩,⟨Z3617,Z7777,Z3617,Z3617⟩⟩,⟨⟨Z600,Z5978,Z600,Z600⟩,⟨(R u96 Z1601 96),(R Z6879 u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2516 113),Z7378,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3879⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6202,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1848,(R Z7016 u70 70),Z1848,Z1848⟩,⟨(R u120 Z2867 120),Z7500,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4803⟩⟩,⟨⟨⟨Z158,Z5085,Z158,Z158⟩,⟨(R (R Z1144 u70 70) u88 88),Z6546,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2159,(R Z7156 u123 123),Z2159,Z2159⟩,⟨Z3434,Z7662,Z3434,Z3434⟩⟩,⟨⟨Z378,Z5272,Z378,Z378⟩,⟨(R u96 Z1445 96),(R Z6776 u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2342,(R Z7305 u123 123),Z2342,Z2342⟩,⟨Z3666,Z7799,Z3666,Z3666⟩⟩,⟨⟨Z648,(R Z6037 u70 70),Z648,Z648⟩,⟨(R u96 Z1646 96),(R (R Z6914 u70 70) u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2628,(R Z7397 u123 123),Z2628,Z2628⟩,Z4216⟩,⟨⟨(R Z932 u81 81),Z6278,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1901,Z7040,Z1901,Z1901⟩,⟨Z2959,Z7547,Z2959,Z2959⟩,Z4877⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5138,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1189,Z6601,Z1189,Z1189⟩,⟨Z2203,Z7184,Z2203,Z2203⟩,⟨Z3465,Z7733,Z3465,Z3465⟩⟩,⟨⟨Z501,Z5459,Z501,Z501⟩,⟨(R u89 Z1504 89),Z6820,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2403 48),Z7334,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3759,Z7819,Z3759,Z3759⟩⟩,⟨⟨Z680,(R Z6078 u70 70),Z680,Z680⟩,⟨Z1757,(R Z6946 u70 70),Z1757,Z1757⟩,⟨(R u113 Z2712 113),Z7446,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4746⟩,⟨⟨Z999,(R Z6342 u123 123),Z999,Z999⟩,⟨Z1950,Z7070,Z1950,Z1950⟩,⟨Z3115,Z7573,Z3115,Z3115⟩,(R Z4919 u126 126)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5184,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6685,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2260 48),Z7228,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3524,Z7753,Z3524,Z3524⟩⟩,⟨⟨(R Z535 u9 9),Z5712,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1546 96),Z6855,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2467 48),Z7362,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3823,(R Z7842 u123 123),Z3823,Z3823⟩⟩,⟨⟨Z739,Z6134,Z739,Z739⟩,⟨(R Z1814 u67 67),(R Z6978 u70 70),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u120 Z2772 120),(R Z7477 u123 123),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z4770⟩,⟨⟨(R Z1040 u88 88),(R Z6390 u122 122),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2002,Z7094,Z2002,Z2002⟩,⟨Z3235,(R Z7610 u123 123),Z3235,Z3235⟩,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5063,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1101,Z6466,Z1101,Z1101⟩,⟨Z2110,(R Z7135 u123 123),Z2110,Z2110⟩,⟨Z3394,(R Z7649 u122 122),Z3394,Z3394⟩⟩,⟨⟨(R Z348 u67 67),Z5248,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1397 89),Z6755,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2327,(R Z7275 u122 122),Z2327,Z2327⟩,⟨Z3632,(R Z7784 u122 122),Z3632,Z3632⟩⟩,⟨⟨Z617,Z5994,Z617,Z617⟩,⟨(R u32 Z1627 32),(R Z6885 u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2552 113),Z7383,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3884⟩,⟨⟨Z883,(R Z6221 u122 122),Z883,Z883⟩,⟨Z1859,(R (R Z7020 u70 70) u123 123),Z1859,Z1859⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z7509 u122 122),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩,(R Z4811 u126 126)⟩⟩,⟨⟨⟨Z178,Z5092,Z178,Z178⟩,⟨Z1159,(R Z6562 u123 123),Z1159,Z1159⟩,⟨Z2167,(R Z7165 u123 123),Z2167,Z2167⟩,⟨Z3443,Z7667,Z3443,Z3443⟩⟩,⟨⟨Z459,Z5287,Z459,Z459⟩,⟨(R u96 Z1452 96),(R Z6790 u122 122),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2351 48),Z7313,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3677,Z7804,Z3677,Z3677⟩⟩,⟨⟨Z658,(R Z6046 u70 70),Z658,Z658⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z6924 u70 70),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7411,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4733⟩,⟨⟨(R u3 Z942 3),Z6298,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1919,Z7054,Z1919,Z1919⟩,⟨Z3005,(R Z7554 u122 122),Z3005,Z3005⟩,Z4905⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5145,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),Z6615,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2219,Z7193,Z2219,Z2219⟩,⟨Z3493,(R Z7739 u123 123),Z3493,Z3493⟩⟩,⟨⟨(R Z506 u73 73),Z5476,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1510 89),(R Z6826 u122 122),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2411 48),Z7338,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3763,(R Z7824 u122 122),Z3763,Z3763⟩⟩,⟨⟨Z697,(R (R Z6094 u70 70) u123 123),Z697,Z697⟩,⟨Z1762,(R Z6954 u70 70),Z1762,Z1762⟩,⟨(R u113 Z2719 113),Z7456,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4752⟩,⟨⟨Z1015,Z6350,Z1015,Z1015⟩,⟨Z1967,Z7076,Z1967,Z1967⟩,⟨(R (R (R Z3152 u121 121) u126 126) u127 127),Z7588,(R (R (R Z3152 u121 121) u126 126) u127 127),(R (R (R Z3152 u121 121) u126 126) u127 127)⟩,Z4923⟩⟩,⟨⟨⟨Z308,Z5198,Z308,Z308⟩,⟨Z1325,(R Z6705 u122 122),Z1325,Z1325⟩,⟨(R u112 Z2274 112),(R Z7235 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3533,(R Z7764 u123 123),Z3533,Z3533⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5744,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1557 96),(R Z6861 u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2472 112),Z7366,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3859,(R Z7851 u123 123),Z3859,Z3859⟩⟩,⟨⟨Z761,Z6154,Z761,Z761⟩,⟨Z1819,(R Z7001 u70 70),Z1819,Z1819⟩,⟨Z2787,(R Z7484 u123 123),Z2787,Z2787⟩,Z4775⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6414,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2019,(R Z7104 u122 122),Z2019,Z2019⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7616 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25455 ok25455)
