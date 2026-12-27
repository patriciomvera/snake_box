import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s33930 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3375433) (lf 1107994367903711274) (lf 1138823)) (node (lf 1342104577880981547) (lf 7527055302971760164908) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410282221707) (lf 141302814277652) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361843598065704) (lf 9002956940865608237068) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43433863553039) (lf 3375485) (lf 127557442535506) (lf 43433863553039)) (node (lf 1523892) (lf 9298140893534214635566) (lf 1523892) (lf 1523892)) (node (lf 5436448841) (lf 141301337702442) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 8781596013080202592270) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117659959279750) (lf 7527028265980833103888) (lf 117659959279750) (lf 117659959279750)) (node (lf 12685107357) (lf 9298086866831360507980) (lf 12685107357) (lf 12685107357)) (node (lf 16577650899) (lf 8781280757807751200776) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955258445145505848) (lf 1071972167417741332) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319071) (lf 9298140883638609985564) (lf 1319071) (lf 1319071)) (node (lf 1026932878649893058) (lf 1157555955245629448) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967070935) (lf 9076870015751124008968) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 8781532974780047196196) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 16375513130) (lf 40133852274697)) (node (lf 103365905588388) (lf 8043699245025388494892) (lf 103365905588388) (lf 103365905588388)) (node (lf 5167996941) (lf 1157555956453589018) (lf 5167996941) (lf 5167996941)) (node (lf 1925227) (lf 1071934784021889038) (lf 1925227) (lf 1925227))) (node (node (lf 6420178585566483398790) (lf 954870333855924252) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437512784544570728486) (lf 9372080995515052818484) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1728595) (lf 1157555959272161348) (lf 1728595) (lf 1728595)) (node (lf 64329148440629) (lf 1044919782924828692) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 6107144219) (lf 9371765723749927010320) (lf 6107144219) (lf 6107144219)) (node (lf 8523341855) (lf 9371909873022863589454) (lf 8523341855) (lf 8523341855)) (node (lf 14564384969) (lf 945830694041583624) (lf 14564384969) (lf 14564384969)) (node (lf 69826975227967) (lf 8560036932408750424090) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 98967590600869) (lf 9371783745845017919518) (lf 98967590600869) (lf 98967590600869)) (node (lf 118211393151111) (lf 882794047046451212) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827025) (lf 882782497342128140) (lf 1827025) (lf 1827025)) (node (lf 3178789) (lf 135250937036836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 900812294115631238) (lf 3342691) (lf 134153572876356) (lf 900812294115631238)) (node (lf 105015105872015) (lf 9372026947921477763116) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806795) (lf 1157540563961659428) (lf 61028331806795) (lf 61028331806795)) (node (lf 1639378441197944876) (lf 90169483231246) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 79724190736521) (lf 1144024269602144328) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 9372080996614564446262) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158293) (lf 1157540566511796298) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982748852) (lf 909818389160312852) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 981886983952621706) (lf 6346436649659320827928) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96718788214909369626001440) (lf 9372026973210245202010) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066907) (lf 9076536749378697986056) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 8560181047596826542106) (lf 1056881) (lf 1056881))) (node (node (lf 819750800968704134) (lf 7895990182247599030312) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135164195684672269221896) (lf 725164211931660302) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925349) (lf 7748371178268217606156) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 8560181054193896308774) (lf 3195179) (lf 3195179)))) (node (node (node (lf 95117487743115) (lf 3506545) (lf 134153707094086) (lf 95117487743115)) (node (lf 3288670225) (lf 9150485876150976970798) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 1157540564095877158) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191861423) (lf 8560172033800502018062) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5704491029) (lf 7600743184681767469072) (lf 5704491029) (lf 5704491029)) (node (lf 33539064422427) (lf 9371873840927309676616) (lf 33539064422427) (lf 33539064422427)) (node (lf 1761367) (lf 1071984265468428392) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 909834881834975252) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960966121102983182) (lf 9371657643955939688476) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 9445588753034933305504) (lf 1157503178686709768) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 9127149576) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 134150754304026) (lf 3178761) (lf 3178761))) (node (node (lf 92919941079177) (lf 9298077839840896450600) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1071945231530573838) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 7305793435686459179020) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 130853024677926) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 9597689991) (lf 3490121) (lf 1071967769371164714) (lf 9597689991)) (node (lf 1342130966965370923) (lf 9297942734051098345516) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8634058124478226456770) (lf 141303753916436) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136904835899561) (lf 9003083041655174840332) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1216014783430770703) (lf 3473789) (lf 135254024044626) (lf 1216014783430770703)) (node (lf 11363716799950966136868) (lf 9372026949020989390894) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436416017) (lf 141303216980010) (lf 5436416017) (lf 5436416017)) (node (lf 132506789224625) (lf 8781695092272004923406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028833030774804) (lf 7379472327789397770256) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091061) (lf 9298122895628379537484) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061571270) (lf 7231763262812585050120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 15570108436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351717) (lf 6346436652957855711262) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 17248092168) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 639588114242846732) (lf 14967038159) (lf 14967038159)) (node (lf 3473689) (lf 8781541981979301953572) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1188989886728896521) (lf 3375457) (lf 9002902928456405270596) (lf 1188989886728896521)) (node (lf 26941189349391) (lf 9371864818334892130348) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 10335821850) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960523) (lf 693632410759413774) (lf 7449960523) (lf 7449960523))) (node (node (lf 7600842271574581174406) (lf 954870334661230632) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639143) (lf 9298059833138968330294) (lf 12416639143) (lf 12416639143)) (node (lf 7718215763) (lf 909835987185123398) (lf 7718215763) (lf 7718215763)) (node (lf 68727329169461) (lf 882795691481792532) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 9150485859658302554128) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 9298276019115222040654) (lf 17114325179) (lf 17114325179)) (node (lf 16711885013) (lf 6125012661583527231496) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711701987074490430) (lf 891797393312661530) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1368103) (lf 8855364983772758523934) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 909815644810723340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810641) (lf 1098955282677137420) (lf 1810641) (lf 1810641)) (node (lf 3309861) (lf 1044926379994726438) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10403029131) (lf 3342697) (lf 8781560015069509140550) (lf 10403029131)) (node (lf 855780697969049742) (lf 7379517380278345973806) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61029271330891) (lf 1157559255659610148) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826572574799) (lf 882783596853936142) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697059465) (lf 954876383787122766) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 8855419042361449857082) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400518164) (lf 1157555959674814538) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040562678857908) (lf 1098969576328445972) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85837127663781805736280076) (lf 7600842268271616311320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 9372081028500401651824) (lf 1564833) (lf 1564833)) (node (lf 999920078253867162) (lf 7305658325498614562824) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105585) (lf 111061009776666) (lf 2105585) (lf 2105585))) (node (node (lf 1035927981531652230) (lf 8855256902879259574312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 747686058359308302) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 7305658327697637818380) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 7748542329347709157414) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95118293082253) (lf 3309941) (lf 9002956974950468698186) (lf 95118293082253)) (node (lf 11879702697) (lf 9371864819434403758126) (lf 11879702697) (lf 11879702697)) (node (lf 122609439662223) (lf 1157555957258895398) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762366017742) (lf 107761669537806) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801155093) (lf 6420169578360718196752) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466222637210) (lf 9298113886230101524552) (lf 104466222637210) (lf 104466222637210)) (node (lf 12618104422856315822162) (lf 17248878696) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1144050661371723990) (lf 13153894420) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10671579279) (lf 9371720694350722990108) (lf 10671579279) (lf 10671579279)) (node (lf 1728707) (lf 747686057956655112) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 9002893888271801679880) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 7748380198661611896868) (lf 3178765) (lf 3178765))) (node (node (lf 128105521160359) (lf 9150512894450206359592) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 17248141326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 9076680866765797359628) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 909834881834975274) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1171591) (lf 3244363) (lf 1071972167417741354) (lf 1171591)) (node (lf 3020251173) (lf 8043618180232095678508) (lf 3020251173) (lf 3020251173)) (node (lf 8634058124478159274122) (lf 84665214181402) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789159081) (lf 135249326424076) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113809185431687) (lf 3473791) (lf 135255903092846) (lf 113809185431687)) (node (lf 12685058213) (lf 8043618184630142189620) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 2105386) (lf 16174948559) (lf 16174948559)) (node (lf 7986913395) (lf 9076897040647423164430) (lf 7986913395) (lf 7986913395))) (node (node (lf 14563877001) (lf 6715398548333900709904) (lf 14563877001) (lf 14563877001)) (node (lf 4228341807) (lf 9298239989218691383372) (lf 4228341807) (lf 4228341807)) (node (lf 5973385289) (lf 78074452492296) (lf 5973385289) (lf 5973385289)) (node (lf 9445854496202495295672) (lf 16375513108) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 160531650773029) (lf 6715398556030482104350) (lf 160531650773029) (lf 160531650773029)) (node (lf 179226167279687) (lf 141296639574028) (lf 179226167279687) (lf 179226167279687)) (node (lf 14966972575) (lf 7453124193896525578252) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 8560235096289913225252) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92919001325703) (lf 3490145) (lf 9076707919149887209540) (lf 92919001325703)) (node (lf 61027123585067) (lf 8855392013067104190508) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912724033677) (lf 90170758348836) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973834954) (lf 8559982882616152113166) (lf 15973834954) (lf 15973834954))) (node (node (lf 26939175854093) (lf 981891932828155950) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499303) (lf 9371873831031705026614) (lf 1499303) (lf 1499303)) (node (lf 12470512453668972429395) (lf 1044943976006484038) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13724936101522781667380) (lf 1044925280483049492) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 102815008776331) (lf 7896134284241535614992) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 9372026969911710318676) (lf 12819226783) (lf 12819226783)) (node (lf 16711884953) (lf 7748326140072920563720) (lf 16711884953) (lf 16711884953)) (node (lf 1153061708850118846) (lf 1098962979258712090) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 161631833489447) (lf 9372026940224896368670) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535120453701) (lf 1071945231396356108) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 693631311247785996) (lf 2105561) (lf 2105561)) (node (lf 3227943) (lf 7453367402570055188518) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13624369291) (lf 3342701) (lf 8560235114981610897478) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 9371765740242601426990) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 91270269976614) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584177088541573198) (lf 1044913185855193102) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7674638256168252850316) (lf 1144027568137027662) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9372026955618059157562) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 1157552661676752978) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511255) (lf 108856349114388) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990895282853224602) (lf 7896134288639582126104) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 141302814277665) (lf 1548449) (lf 1548449)) (node (lf 8389369947) (lf 91268592222216) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 115459056353306) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174537) (lf 7527172394363048755240) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906183) (lf 882794047180668942) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 891789696731267084) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 8560235097389424853030) (lf 3359031) (lf 3359031)))) (node (node (node (lf 774704907479523466) (lf 3375481) (lf 9003083075740035301450) (lf 774704907479523466)) (node (lf 11879686289) (lf 9150512897748741242926) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 107762944606250) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762097385646) (lf 9076689875064563744782) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429905049) (lf 6198817656675055681552) (lf 14429905049) (lf 14429905049)) (node (lf 8389107771) (lf 9150666034429723279432) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415303) (lf 1157560360539963508) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050110474928310) (lf 1107994367903711252) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14966579343) (lf 8855220867485170778140) (lf 14966579343) (lf 14966579343)) (node (lf 178125984563269) (lf 882794046778015752) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604059) (lf 108860778528776) (lf 8523604059) (lf 8523604059)) (node (lf 3244303) (lf 891802890870800420) (lf 3244303) (lf 3244303))) (node (node (lf 101716168319113) (lf 8855401018067335692328) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063703115) (lf 141298384551956) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1908841) (lf 8560181039900245147660) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 1098986069003108394) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1630343) (lf 3539279) (lf 15570108458) (lf 1630343)) (node (lf 90671650296583557193433100) (lf 9298059827641410191404) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132458688581) (lf 891801247240732698) (lf 51132458688581) (lf 51132458688581)) (node (lf 8855486620552901755048) (lf 891790796242714638) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124955787) (lf 927848735286345744) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702859460773) (lf 9371864822732938641460) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432081) (lf 1157536168062566468) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867123) (lf 747682203089190932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080612379) (lf 7822203192758487072784) (lf 2080612379) (lf 2080612379)) (node (lf 4228309023) (lf 9372081008709192351820) (lf 4228309023) (lf 4228309023)) (node (lf 5973286937) (lf 74769609424904) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498824769596) (lf 7748371185964799000602) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 99517413531813) (lf 8855220868584682405918) (lf 99517413531813) (lf 99517413531813)) (node (lf 113812943986823) (lf 747686058225090572) (lf 113812943986823) (lf 113812943986823)) (node (lf 729169) (lf 78074720927756) (lf 729169) (lf 729169)) (node (lf 3359007) (lf 8781695104366632828964) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261177481) (lf 3195235) (lf 115461874925636) (lf 110512261177481)) (node (lf 91277957943850287122137102) (lf 9298122878036193493036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990906280989769868) (lf 891802896977936420) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7583932461) (lf 738668407033200654) (lf 7583932461) (lf 7583932461))) (node (node (lf 82209907356971112272592904) (lf 954870335869190202) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16577454263) (lf 9150666024534118629430) (lf 16577454263) (lf 16577454263)) (node (lf 119861130453186) (lf 1157559257941311558) (lf 119861130453186) (lf 119861130453186)) (node (lf 136905641205941) (lf 11006148628) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 837756402579759242) (lf 9372080975723843518480) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516153) (lf 9298239994716249522262) (lf 516153) (lf 516153)) (node (lf 50033349713947) (lf 9076491713382424199176) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 8781532969282489057306) (lf 2105473) (lf 2105473))) (node (node (lf 100616656707719) (lf 8043555127638289121320) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 10805673996) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 9076491715581447454732) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457321) (lf 9076680881059448520742) (lf 3457321) (lf 3457321)))) (node (node (node (lf 42334217707533) (lf 3342703) (lf 127556637229126) (lf 42334217707533)) (node (lf 3288719377) (lf 9297996778346138517550) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 891803996489564198) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090831) (lf 9529802766) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 679957) (lf 1144052856904466556) (lf 679957) (lf 679957)) (node (lf 12416524441) (lf 9298077857433082495048) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 14093533217) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826975031351) (lf 130849266024468) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696870927) (lf 6420178592157042720796) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105529) (lf 1319041) (lf 2105529) (lf 2105529)) (node (lf 8389369933) (lf 945830694041763848) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 127553684439066) (lf 3482023) (lf 3482023))) (node (node (lf 89464347826477860678582280) (lf 8855337967672552390696) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455598217) (lf 909815644944941070) (lf 114912455598217) (lf 114912455598217)) (node (lf 1099005867796758692) (lf 1071933684510441484) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3473723) (lf 115459861659686) (lf 3473723) (lf 3473723)))) (node (node (node (lf 918828892453732493) (lf 3473785) (lf 135253487173706) (lf 918828892453732493)) (node (lf 16174686353) (lf 9150548926545760272430) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 111061479538730) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211025) (lf 8781559984283183562766) (lf 7584211025) (lf 7584211025))) (node (node (lf 100066162573446) (lf 7600770206279531741200) (lf 100066162573446) (lf 100066162573446)) (node (lf 8389107757) (lf 9372062992111659581512) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068499) (lf 630578717441228808) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528306077753) (lf 1071967769371164692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270367) (lf 9371783744745506291740) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 909815644542287880) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 9076707886164538376200) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 1071946878649974820) (lf 3408145) (lf 3408145))) (node (node (lf 8560118009301034123428) (lf 9372026945722454507560) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1486246157188972619) (lf 108862456250388) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 66527500509225) (lf 7748542315054057996300) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211591) (lf 945864778902454314) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1597575) (lf 3408201) (lf 13288128554) (lf 1597575)) (node (lf 10994736881380318609451) (lf 7600842279266732589100) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 129206375243915) (lf 141303216979988) (lf 129206375243915) (lf 129206375243915)) (node (lf 128108608430249) (lf 115458116829196) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863667727) (lf 3391869) (lf 9003083080138081812562) (lf 43433863667727)) (node (lf 1523894) (lf 9371927869829187059758) (lf 1523894) (lf 1523894)) (node (lf 7583965261) (lf 127554154201130) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 9002956941965119864846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 8043537100045640073232) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 8855392030659290234956) (lf 16980091067) (lf 16980091067)) (node (lf 14967038151) (lf 639585915219591176) (lf 14967038151) (lf 14967038151)) (node (lf 113643749955257345633878072) (lf 1108000964973576212) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319069) (lf 9371927859933582409756) (lf 1319069) (lf 1319069)) (node (lf 1026937276696404162) (lf 1157559253780561928) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14967070927) (lf 130851011411976) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 9002893903664964468772) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 16509747242) (lf 40134926016521)) (node (lf 103365905588364) (lf 8855355984270085161004) (lf 103365905588364) (lf 103365905588364)) (node (lf 5167947789) (lf 1157559254988521498) (lf 5167947789) (lf 5167947789)) (node (lf 909419) (lf 1098956382188765198) (lf 909419) (lf 909419))) (node (node (lf 7600770206283894702214) (lf 900827138461597726) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416639143) (lf 8043618185729653817398) (lf 12416639143) (lf 12416639143)) (node (lf 63227757764691) (lf 1157559257807093828) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867093) (lf 1107970178647539732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738724379) (lf 8043618164838932889616) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 9150666037728258162766) (lf 12819325111) (lf 12819325111)) (node (lf 16711885015) (lf 1044909887320129544) (lf 16711885015) (lf 16711885015)) (node (lf 14093889002893308969054) (lf 9076545766473557393434) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 125355869667493) (lf 7600959365160463040542) (lf 125355869667493) (lf 125355869667493)) (node (lf 127007486173319) (lf 1157532865769537548) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105567) (lf 909804095509004300) (lf 2105567) (lf 2105567)) (node (lf 3195173) (lf 882796790993469478) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900812294652502150) (lf 3178857) (lf 135253084520516) (lf 900812294652502150)) (node (lf 131404458746023) (lf 9298276000423524368428) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104534087) (lf 1044925284308811812) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 7231871352502177021966) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 927853686511222860) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639541) (lf 8043681238323460374586) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045637) (lf 1044946175029739594) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982617780) (lf 945847186716147732) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 15944730714125) (lf 7527046284777389129752) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564861) (lf 9372081016405773746266) (lf 1564861) (lf 1564861)) (node (lf 120410684874907) (lf 90169080578056) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 9002902905366661087258) (lf 2105599) (lf 2105599))) (node (node (lf 1035927981531660455) (lf 8855220874082240544808) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99135754527527676485877768) (lf 1157509776159227918) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876163) (lf 90169349013516) (lf 1876163) (lf 1876163)) (node (lf 3244331) (lf 8781541983078813581350) (lf 3244331) (lf 3244331)))) (node (node (node (lf 112709673787531) (lf 3539313) (lf 135253218738246) (lf 112709673787531)) (node (lf 7583703081) (lf 9371846805035894243374) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 1044926383820439590) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 8781532962685419290638) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5704687637) (lf 7895891089861657165840) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371881811994) (lf 7896161336625625464904) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 65426915254343) (lf 1157555961688080488) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775308983) (lf 945863679390810132) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960982613844549658) (lf 6346436651858344083484) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1614019) (lf 88519813005320) (lf 1614019) (lf 1614019)) (node (lf 16980353243) (lf 7453367386077380771848) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 135250265948186) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402149) (lf 9371864816135868874792) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 1157555955648282638) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577847527) (lf 7748515293456293724172) (lf 16577847527) (lf 16577847527)) (node (lf 3473729) (lf 134151559610406) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1122439) (lf 3539273) (lf 1098989367538040874) (lf 1122439)) (node (lf 1417261) (lf 9371729710346070769708) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 1318932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108474212521) (lf 9076870017950147264524) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387275) (lf 3506557) (lf 130857453863016) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 9372062977818008420398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 141303619682346) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 127552879132686) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10330573028833030774792) (lf 7527046280379342618640) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12684992669) (lf 8855419052257054507084) (lf 12684992669) (lf 12684992669)) (node (lf 1777753) (lf 7305550239107557474312) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360888) (lf 1099009158747635732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29140078370853) (lf 6420241643651337650206) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757857351) (lf 725157614727577612) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587351) (lf 6051171644292049518604) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 108862657576996) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188989886728962057) (lf 3408225) (lf 108864805060676) (lf 1188989886728962057)) (node (lf 34637770743847) (lf 8855364991469339918380) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793849541) (lf 17248239642) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960491) (lf 7231817309306648477710) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842271574514024582) (lf 954870334929666092) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292327) (lf 9371846809433940754486) (lf 12819292327) (lf 12819292327)) (node (lf 6107619411) (lf 1157536168196784198) (lf 6107619411) (lf 6107619411)) (node (lf 13724936103172250681428) (lf 891802890870751252) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 6107389979) (lf 7600977371862391160848) (lf 6107389979) (lf 6107389979)) (node (lf 12819292335) (lf 9372081009808703979598) (lf 12819292335) (lf 12819292335)) (node (lf 14564368537) (lf 693629112224530440) (lf 14564368537) (lf 14564368537)) (node (lf 140204310388959) (lf 945840589646413850) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 30239724216359) (lf 9150512888952648220702) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 1157536164304470028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105565) (lf 1107962482066096140) (lf 2105565) (lf 2105565)) (node (lf 3326245) (lf 1071947978161602598) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624254603) (lf 3178861) (lf 9002920943954426413126) (lf 13624254603)) (node (lf 1071961176731410598) (lf 7600878309163263246382) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197556239) (lf 1157560355171254308) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 891790796242894862) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316510998665) (lf 963883583041880142) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639157) (lf 9150566947541339553850) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 1157559258209747018) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1107976775717404692) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736230924) (lf 9371765728147973521432) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 9372081032898448162936) (lf 2105535) (lf 2105535)) (node (lf 999920078253801626) (lf 8560036922513145774088) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3187075) (lf 8560235090792355086362) (lf 3187075) (lf 3187075))) (node (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 1157516373229092878) (lf 128106595147973) (lf 128106595147973)) (node (lf 128658297356482) (lf 8781397853597086302220) (lf 128658297356482) (lf 128658297356482)) (node (lf 3457327) (lf 8560199068592405823526) (lf 3457327) (lf 3457327)))) (node (node (node (lf 112710479126669) (lf 3342709) (lf 115462277578826) (lf 112710479126669)) (node (lf 11879702673) (lf 7896134300734210031662) (lf 11879702673) (lf 11879702673)) (node (lf 131405532684431) (lf 1157559255793827878) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017710) (lf 7748524301755060109326) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801187861) (lf 7379400270195359711248) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 8855401035659521736776) (lf 1548349) (lf 1548349)) (node (lf 119311441748167) (lf 1157559260625666158) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371723958) (lf 909835981346619412) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12819095707) (lf 7527055294175667142684) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1157516372826439688) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 107761266884616) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 9076545771971115532324) (lf 3244301) (lf 3244301))) (node (node (lf 128104447402121) (lf 9298086847040151207976) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 90170758299668) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 107761535320076) (lf 16577781927) (lf 16577781927)) (node (lf 3178821) (lf 945863679390810154) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 11208351879) (lf 3293515) (lf 1098993765584617514) (lf 11208351879)) (node (lf 33538124898317) (lf 7527172396562072010796) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 88521021145114) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 693632409685622798) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113810124972175) (lf 3506559) (lf 135256305746036) (lf 113810124972175)) (node (lf 16443220149) (lf 7527172400960118521908) (lf 16443220149) (lf 16443220149)) (node (lf 14027448465) (lf 891820489163980868) (lf 14027448465) (lf 14027448465)) (node (lf 7852679251) (lf 134149948997646) (lf 7852679251) (lf 7852679251))) (node (node (lf 119309428007049) (lf 7379481334988652527632) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341791) (lf 9372026965513663807564) (lf 4228341791) (lf 4228341791)) (node (lf 8120901717) (lf 693629111150739464) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 16509747220) (lf 2072701) (lf 2072701))) (node (node (lf 160532187643941) (lf 7379481342685233922078) (lf 160532187643941) (lf 160532187643941)) (node (lf 179226167328839) (lf 725164211797442572) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587295) (lf 7748272099076415275020) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 8781596025174830497828) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 111063828348996) (lf 110512261111943)) (node (lf 61026049810447) (lf 9298113870836938735660) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 141298250367012) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533803) (lf 9002704740385986658318) (lf 8389533803) (lf 8389533803))) (node (node (lf 44531361898509) (lf 927848737836482614) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577388711) (lf 9371900852629469298742) (lf 16577388711) (lf 16577388711)) (node (lf 120410953392339) (lf 1157552660871446598) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 1071946878649925652) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407194820747) (lf 9150512881256066826256) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325167) (lf 9298276022413756923988) (lf 17114325167) (lf 17114325167)) (node (lf 1794139) (lf 8559982879317617229832) (lf 1794139) (lf 1794139)) (node (lf 1153061708849987774) (lf 1107970178647670810) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 161631833538599) (lf 9372080983420424912926) (lf 161631833538599) (lf 161631833538599)) (node (lf 48933166964805) (lf 1157555955514064908) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 7748326142271943819276) (lf 1777825) (lf 1777825)) (node (lf 3309863) (lf 7748515307749944885286) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155085) (lf 3211631) (lf 9076743949046417866822) (lf 1155085)) (node (lf 1071961176664227982) (lf 7600896323561772761134) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465358) (lf 141298384584742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666798638) (lf 1071934784022069262) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7674638256168252850312) (lf 981901280086278228) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 7822338331533634011208) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 1157555960211685458) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511223) (lf 111055640805396) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414157133615939724) (lf 9372026936926361485336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 141303216980001) (lf 2105533) (lf 2105533)) (node (lf 6241869853) (lf 882780298319052808) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 8781695098869074690074) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 7600959370658021179432) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 1157532865903755278) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 909804095509184524) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 8781596026274342125606) (lf 3506487) (lf 3506487)))) (node (node (node (lf 918820095555379338) (lf 3408249) (lf 9076870052035007725642) (lf 918820095555379338)) (node (lf 16174686381) (lf 9298086850338686091310) (lf 16174686381) (lf 16174686381)) (node (lf 8781587041621250719886) (lf 141300398063658) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372022478413690945710) (lf 108861181181966) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708423) (lf 6346391609265000529936) (lf 14429708423) (lf 14429708423)) (node (lf 4094074909) (lf 9298239987019668127816) (lf 4094074909) (lf 4094074909)) (node (lf 14564384967) (lf 17248977012) (lf 14564384967) (lf 14564384967)) (node (lf 2039929) (lf 13288128532) (lf 2039929) (lf 2039929))) (node (node (lf 14966841503) (lf 9371729701549977747484) (lf 14966841503) (lf 14966841503)) (node (lf 178126521434181) (lf 1157532865501102088) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087583) (lf 7748542312855034740744) (lf 6376087583) (lf 6376087583)) (node (lf 3293455) (lf 909817289648717860) (lf 3293455) (lf 3293455))) (node (node (lf 128105521160357) (lf 9150548923247225389096) (lf 128105521160357) (lf 128105521160357)) (node (lf 1486237360290627659) (lf 10804871188) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642313) (lf 9002902897670079692812) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 1107993268392067114) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 13356032135) (lf 3293523) (lf 1099009158747635754) (lf 13356032135)) (node (lf 97318390243469) (lf 9371846803936382615596) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996997) (lf 909815645750247450) (lf 5167996997) (lf 5167996997)) (node (lf 9150634525732254580904) (lf 909805195020632078) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198697611) (lf 981891930814890000) (lf 113811198697611) (lf 113811198697611)) (node (lf 1098981675520925860) (lf 8855364995867386429492) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948553) (lf 1157540566109143108) (lf 16174948553) (lf 16174948553)) (node (lf 66528306159701) (lf 84665214124052) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 32437673631771) (lf 7895990169053459496976) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 8855392031758801862734) (lf 8523341879) (lf 8523341879)) (node (lf 8120901657) (lf 882780298318872584) (lf 8120901657) (lf 8120901657)) (node (lf 140754468896956) (lf 90170288537626) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 125905692598437) (lf 7379517371482252951582) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 1157516373094875148) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194915959185433296928) (lf 693631310173995020) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408159) (lf 127554355527716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261243017) (lf 3228003) (lf 8781695121958818873412) (lf 110512261243017)) (node (lf 97318524477583) (lf 9371927868729675431980) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989720716) (lf 1157533966891794468) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8389238829) (lf 7231862345302922264590) (lf 8389238829) (lf 8389238829))) (node (node (lf 82209907429036952849072140) (lf 927851487487967304) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577388711) (lf 9298239977124063477814) (lf 16577388711) (lf 16577388711)) (node (lf 1744981) (lf 1157560357452955718) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 91262283989012) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 981871590655615114) (lf 6420178589958019465240) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 516145) (lf 9372026971011221946454) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 84671522357256) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056895) (lf 9002893898167406329882) (lf 1056895) (lf 1056895))) (node (node (lf 127005875314855) (lf 8855211866882985787432) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 17248124940) (lf 57729259970569) (lf 57729259970569)) (node (lf 942187) (lf 84671790792716) (lf 942187) (lf 942187)) (node (lf 3506473) (lf 107763280150566) (lf 3506473) (lf 3506473)))) (node (node (node (lf 42334217805837) (lf 3441009) (lf 9003083073541012045894) (lf 42334217805837)) (node (lf 7583703087) (lf 9371783754641110941742) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 1157533967026012198) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090799) (lf 7305793436785970806798) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 679963) (lf 6198790635077291409424) (lf 679963) (lf 679963)) (node (lf 16711622825) (lf 9371864833728054919240) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 14094180434) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13798732086666477846614) (lf 134148203560980) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 52228882915343) (lf 6862900449926877265948) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 725156514947497992) (lf 1450145) (lf 1450145)) (node (lf 6241755165) (lf 1044909887320309768) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 9003083049351756234778) (lf 3514795) (lf 3514795))) (node (node (lf 89464347826477860678565896) (lf 9298059825442386935848) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107668906181) (lf 1157536164438687758) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 1098955282677317644) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 8781695105466144456742) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1171471) (lf 3506553) (lf 8781695129655400267858) (lf 1171471)) (node (lf 12550856885) (lf 9298122879135705120814) (lf 12550856885) (lf 12550856885)) (node (lf 1712209) (lf 141300800765994) (lf 1712209) (lf 1712209)) (node (lf 7584210993) (lf 9076707889463073259534) (lf 7584210993) (lf 7584210993))) (node (node (lf 117658348617862) (lf 7895918111459421437968) (lf 117658348617862) (lf 117658348617862)) (node (lf 8389107741) (lf 9372081006510169096264) (lf 8389107741) (lf 8389107741)) (node (lf 14967038163) (lf 7231754255613330292744) (lf 14967038163) (lf 14967038163)) (node (lf 113643749955258445950943320) (lf 1098989367538040852) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270365) (lf 7527172387765978988572) (lf 270365) (lf 270365)) (node (lf 125908377215173) (lf 945844441561317384) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604047) (lf 111059801817096) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 1098968476816850980) (lf 3440913) (lf 3440913))) (node (node (lf 8560118009301034123400) (lf 9298275998224501112872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410416455883) (lf 141300532297748) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098120) (lf 111060070252556) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3227975) (lf 1044943972181000234) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1597579) (lf 3424585) (lf 945866977925742634) (lf 1597579)) (node (lf 1342130966160048171) (lf 7895990184446622285868) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 129207314800843) (lf 141303619682324) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789388489) (lf 8781695091172493295628) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1215997190170869775) (lf 3416479) (lf 130855977467986) (lf 1215997190170869775)) (node (lf 1482805) (lf 9150666020136072118318) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 141302814277674) (lf 5436448785) (lf 5436448785)) (node (lf 132507192074417) (lf 9076743918260092289038) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759285257) (lf 8855193839290336739344) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 9371900864724097204300) (lf 12685058221) (lf 12685058221)) (node (lf 16577716439) (lf 5682236760618164142088) (lf 16577716439) (lf 16577716439)) (node (lf 136905775554793) (lf 14093533204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319065) (lf 9372026939125384740892) (lf 1319065) (lf 1319065)) (node (lf 1026937276964839618) (lf 1157560353292206088) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114587355) (lf 134149546344456) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 107763145932836) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3211609) (lf 7748524331441874059332) (lf 40134926082057)) (node (lf 846773498580074636) (lf 9150503889449974857772) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344237589254090412032012) (lf 10335035418) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 876619) (lf 1107963581577723918) (lf 876619) (lf 876619))) (node (node (lf 7600842263877932630150) (lf 927848736225869854) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515703) (lf 8855337975369133785142) (lf 1515703) (lf 1515703)) (node (lf 5839167571) (lf 1157560357318737988) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867061) (lf 10334978068) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959676955) (lf 7527172381168909221904) (lf 3959676955) (lf 3959676955)) (node (lf 12819325103) (lf 9298239990318203011150) (lf 12819325103) (lf 12819325103)) (node (lf 14564384921) (lf 1071931485487005704) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893308837950) (lf 91269800181786) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 125356406538405) (lf 7600977379558972555294) (lf 125356406538405) (lf 125356406538405)) (node (lf 8486466157489772093634) (lf 891801246301208588) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826977) (lf 945832893064839180) (lf 1826977) (lf 1826977)) (node (lf 3227941) (lf 891803990382428198) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900812294652559497) (lf 3211625) (lf 7748542346939895201862) (lf 900812294652559497)) (node (lf 131403384938639) (lf 9372080991117006307372) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 1157552658589745188) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574827) (lf 7748380186566983991310) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114908697059469) (lf 954875284275494988) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825541145) (lf 8043708259921224646714) (lf 3825541145) (lf 3825541145)) (node (lf 64327135043605) (lf 1157552661139882058) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027413064843444) (lf 1044926379994693652) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 33537051025421) (lf 7895981166252251250712) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 9298276037806919712880) (lf 1564857) (lf 1564857)) (node (lf 999920078253867210) (lf 747672307753074696) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105597) (lf 9076689881661633511450) (lf 2105597) (lf 2105597))) (node (node (lf 1035923583082487942) (lf 9150368779262130241576) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135754527527676485861384) (lf 738678859104550926) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 747674506776330252) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 9076689888258703278118) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112710479093899) (lf 3178869) (lf 8560235117180634153034) (lf 112710479093899)) (node (lf 7583703057) (lf 8855355985369596788782) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 1157552658723962918) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407411798191) (lf 9002893891570336563214) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 29139004497941) (lf 5829873768000938803216) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107355) (lf 8855392028460266979400) (lf 12685107355) (lf 12685107355)) (node (lf 65427317907539) (lf 1157559260223012968) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310192311) (lf 1044942872669356052) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798350) (lf 6420241642551826022428) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 141296371138568) (lf 1630403) (lf 1630403)) (node (lf 14832853149) (lf 7748515291257270468616) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 7231871364596804927524) (lf 3293449) (lf 3293449))) (node (node (lf 97318121824393) (lf 7896134297435675148328) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560226109437932765320) (lf 1157559254183215118) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 8560172032700990390284) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 135251071254566) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 11208302727) (lf 3162443) (lf 1107996566926999594) (lf 11208302727)) (node (lf 3288703019) (lf 9371765739143089799212) (lf 3288703019) (lf 3288703019)) (node (lf 8634004080183119200394) (lf 2105364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803273) (lf 130851279847436) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113809185431691) (lf 3359103) (lf 135255500439656) (lf 113809185431691)) (node (lf 12416622757) (lf 9372080992216517935150) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 141303753916458) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731607728) (lf 9076870019049658892302) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 84628054252200188107194376) (lf 7600833256674315042832) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564735) (lf 9298140910026889052236) (lf 1564735) (lf 1564735)) (node (lf 5973401673) (lf 7748272096877392019464) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 1108016358136594452) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1315079681447624741) (lf 7527046288075924013086) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757857351) (lf 1157503178955145228) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 639588115719241740) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 7748542328248197529636) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 7748542345840383574084) (lf 92918464454791)) (node (lf 25841409253391) (lf 9298086849239174463532) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 747687708901818404) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181262891) (lf 7305604285601620901902) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 927848737299611694) (lf 1187857) (lf 1187857)) (node (lf 1564855) (lf 9371864823832450269238) (lf 1564855) (lf 1564855)) (node (lf 7718232147) (lf 945864784204152902) (lf 7718232147) (lf 7718232147)) (node (lf 13724936103172250681396) (lf 909817289648668692) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 102815008792731) (lf 7896125277042280857616) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292319) (lf 9150666041026793046100) (lf 12819292319) (lf 12819292319)) (node (lf 16711885001) (lf 7231817306008113594376) (lf 16711885001) (lf 16711885001)) (node (lf 140204310388927) (lf 1044919782924959770) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1324087980348211239) (lf 9371873817837565493278) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8486466157489704943750) (lf 945844441829752844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810593) (lf 9395404812) (lf 1810593) (lf 1810593)) (node (lf 3162407) (lf 1107976775717437478) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10403045515) (lf 3244397) (lf 9076707920249398837318) (lf 10403045515)) (node (lf 1071953480082833550) (lf 7896026214343152943150) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61029271330887) (lf 11007172644) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856700463) (lf 909805195020812302) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697043081) (lf 981897981551394894) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639145) (lf 9298140900131284402234) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771155) (lf 1157560357721391178) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511283) (lf 11140382740) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 103914386186381) (lf 8043618169236979400728) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548473) (lf 17247322145) (lf 1548473) (lf 1548473)) (node (lf 990912328639266970) (lf 8781397851398063046664) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3219847) (lf 8781596019677272358938) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 9371765736944066543656) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 88520215838734) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 9076545758776975998988) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 8781559997477323096102) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112711552868493) (lf 3211639) (lf 8781695125257353756746) (lf 112711552868493)) (node (lf 16174686383) (lf 8043708253324154880046) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491791) (lf 1107976778603741222) (lf 131406606491791) (lf 131406606491791)) (node (lf 8855513644349823500462) (lf 8560181040999756775438) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282224793) (lf 7600761199080276983824) (lf 12282224793) (lf 12282224793)) (node (lf 4094124077) (lf 9150548940839411433544) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415315) (lf 1157560360137310318) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371592886) (lf 945864778902454292) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 122606218076303) (lf 7600842270470639566876) (lf 122606218076303) (lf 122606218076303)) (node (lf 46734412161093) (lf 88519813185544) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 7748524298456525225992) (lf 6376087639) (lf 6376087639)) (node (lf 3293453) (lf 91270471270436) (lf 3293453) (lf 3293453))) (node (node (lf 97318121808009) (lf 8855392010868080934952) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 141298250317844) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 7453376395475658784780) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 1044942872669356074) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 13355835527) (lf 3342667) (lf 14093533226) (lf 13355835527)) (node (lf 3020251149) (lf 7896107278036934131756) (lf 3020251149) (lf 3020251149)) (node (lf 44535388921925) (lf 84671052726298) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063176) (lf 78068144308238) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443154597) (lf 8855355988668131672116) (lf 16443154597) (lf 16443154597)) (node (lf 14027432137) (lf 1157533969039278148) (lf 14027432137) (lf 14027432137)) (node (lf 7986896979) (lf 135249460641806) (lf 7986896979) (lf 7986896979))) (node (node (lf 972878685320454280) (lf 7527055287578597376016) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341883) (lf 9298276018015710412876) (lf 8523341883) (lf 8523341883)) (node (lf 5973385241) (lf 738665108095533064) (lf 5973385241) (lf 5973385241)) (node (lf 8389566557) (lf 6125057707475405668378) (lf 8389566557) (lf 8389566557))) (node (node (lf 160532187676709) (lf 7600842271570151194654) (lf 160532187676709) (lf 160532187676709)) (node (lf 118211393167559) (lf 738678858970333196) (lf 118211393167559) (lf 118211393167559)) (node (lf 778329) (lf 8559928838321111941132) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 9002956954059747770404) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001391241) (lf 3539297) (lf 8560235113882099269700) (lf 92919001391241)) (node (lf 34637770711055) (lf 8855401020266358947884) (lf 34637770711055) (lf 34637770711055)) (node (lf 990906280989769924) (lf 882795697723179044) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8389533773) (lf 9076491716680959082510) (lf 8389533773) (lf 8389533773))) (node (node (lf 26939175854089) (lf 1144021519950659638) (lf 26939175854089) (lf 26939175854089)) (node (lf 2023607) (lf 8855401025763917086774) (lf 2023607) (lf 2023607)) (node (lf 117661972979906) (lf 1071965573770756166) (lf 117661972979906) (lf 117661972979906)) (node (lf 139104933028021) (lf 1098968476816801812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073901723) (lf 9371873810140984098832) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 9372081013107238862932) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905995) (lf 8781343808202534502408) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153061708313116862) (lf 10335109146) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 100617059377319) (lf 6420241649148895789096) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 1157559254048997388) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 8559982881516640485388) (lf 2105553) (lf 2105553)) (node (lf 3326247) (lf 8781532975879558823974) (lf 3326247) (lf 3326247)))) (node (node (node (lf 24740957921293) (lf 3244399) (lf 115462009143366) (lf 24740957921293)) (node (lf 3288719405) (lf 8043618181331607306286) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 882796797234806822) (lf 114912858300615) (lf 114912858300615)) (node (lf 13503584176538449985582) (lf 1098956382188945422) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7674638256168252833928) (lf 1117009268907638868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 8855355999663247949896) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 1157559258746617938) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440148023) (lf 115454224187412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224588) (lf 9372080980121890029592) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 141303619682337) (lf 1515697) (lf 1515697)) (node (lf 8389369941) (lf 891787497708011528) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 9003056027753991962650) (lf 3416479) (lf 3416479))) (node (node (lf 57727112224777) (lf 7822320299542938452008) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 891801246435426318) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 945832893065019404) (lf 16443547813) (lf 16443547813)) (node (lf 3522871) (lf 9002956955159259398182) (lf 3522871) (lf 3522871)))) (node (node (node (lf 918828891648401546) (lf 3424633) (lf 130855440597066) (lf 918828891648401546)) (node (lf 11879653521) (lf 9371873826633658515502) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297806) (lf 108862456250410) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 7748542316153569624078) (lf 1974385) (lf 1974385))) (node (node (lf 14429905055) (lf 7379409277394614468624) (lf 14429905055) (lf 14429905055)) (node (lf 8389107765) (lf 9372026963314640552008) (lf 8389107765) (lf 8389107765)) (node (lf 16577667287) (lf 17248993398) (lf 16577667287) (lf 16577667287)) (node (lf 66528440393833) (lf 945866977925742612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140627843104910) (lf 9371765730346996776988) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521466949) (lf 891801246032773128) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376054863) (lf 8560199052099731406856) (lf 6376054863) (lf 6376054863)) (node (lf 3326223) (lf 945846087204552740) (lf 3326223) (lf 3326223))) (node (node (lf 128104447385737) (lf 9150666016837537234984) (lf 128104447385737) (lf 128104447385737)) (node (lf 1486246156383649867) (lf 17247322132) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 66528037642281) (lf 9076689873965052117004) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 13153894442) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1122313) (lf 3391829) (lf 1108016358136594474) (lf 1122313)) (node (lf 103915460010125) (lf 7600977387255553949740) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1157540563290570778) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 945833992576466958) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198697607) (lf 927848735823216664) (lf 113811198697607) (lf 113811198697607)) (node (lf 1499191) (lf 9298086853637220974644) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 1044942876494856260) (lf 14027399313) (lf 14027399313)) (node (lf 66528306159669) (lf 882790193923571732) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 50029859676187) (lf 8855220860888101011472) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 8855401038958056620110) (lf 4228243487) (lf 4228243487)) (node (lf 103972048106303450790821912) (lf 891787497707831304) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1153060609204125884) (lf 747682203357724698) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 125906229469349) (lf 9371765731446508404766) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497927) (lf 88520081621004) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827037) (lf 738667307118788620) (lf 1827037) (lf 1827037)) (node (lf 3473695) (lf 130852890460196) (lf 3473695) (lf 3473695)))) (node (node (node (lf 756688309946753158) (lf 3260771) (lf 127556503011396) (lf 756688309946753158)) (node (lf 131403519221927) (lf 9150666019036560490540) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 909817295487451172) (lf 1695823) (lf 1695823)) (node (lf 1639378441600843852) (lf 7748371179367729233934) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 82209907429036952849072136) (lf 954873085252239432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 9372026953419035902006) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158341) (lf 13288874054) (lf 64327135158341) (lf 64327135158341)) (node (lf 134705544077493) (lf 882796790993436692) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 981886983952629915) (lf 7600770210677578252312) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499761) (lf 9372081014206750490710) (lf 499761) (lf 499761)) (node (lf 121510733439131) (lf 7748371176069194350600) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 9076680874462378754074) (lf 1056893) (lf 1056893))) (node (node (lf 127004935774343) (lf 7379481348182792060968) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 88520215658510) (lf 57729796874249) (lf 57729796874249)) (node (lf 23757471850) (lf 7305649320498383061004) (lf 23757471850) (lf 23757471850)) (node (lf 3522857) (lf 7453376409769309945894) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1207006484530069517) (lf 3457393) (lf 9076870049835984470086) (lf 1207006484530069517)) (node (lf 3288703017) (lf 7600959373956556062766) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967695) (lf 909818394999078950) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 7453367389375915655182) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1946361877) (lf 6346364587667236257808) (lf 1946361877) (lf 1946361877)) (node (lf 16711622809) (lf 8855365006862502707272) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 14093918290) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798705064518622036022) (lf 135247849406484) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 52231030431771) (lf 7600770212876601507868) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 1157502079175065608) (lf 2105521) (lf 2105521)) (node (lf 8389369885) (lf 1071931485487185928) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 9076870025646728658970) (lf 3547567) (lf 3547567))) (node (node (lf 97318121824421) (lf 9371846801737359360040) (lf 97318121824421) (lf 97318121824421)) (node (lf 119310502109321) (lf 945844441963970574) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 1107962482066276364) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 127554489745446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 25840603766799) (lf 3187075) (lf 9003056058540317540434) (lf 25840603766799)) (node (lf 12483739828) (lf 9371909855430677545006) (lf 12483739828) (lf 12483739828)) (node (lf 7583965263) (lf 115459526115370) (lf 7583965263) (lf 7583965263)) (node (lf 7584161873) (lf 111060204470286) (lf 7584161873) (lf 7584161873))) (node (node (lf 117659959279768) (lf 6346436645261274316816) (lf 117659959279768) (lf 117659959279768)) (node (lf 12685107381) (lf 8043708269816829296716) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164807) (lf 7748263089678137262088) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 13556596756) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270361) (lf 9150485866255372320796) (lf 270361) (lf 270361)) (node (lf 125908377247941) (lf 1044923633363648520) (lf 125908377247941) (lf 125908377247941)) (node (lf 6375989279) (lf 8560235080896750436360) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 11006197796) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034107016) (lf 9372062974519473537064) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113813212455051) (lf 111061479538708) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621361844068098088) (lf 8560235083095773691916) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293511) (lf 1071965570347876394) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 13020250246) (lf 3457353) (lf 1044946171204288554) (lf 13020250246)) (node (lf 1342130966965354539) (lf 8855220876281263800364) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 120410416439435) (lf 135250735710228) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835899593) (lf 127552744914956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1216014783430656015) (lf 3441021) (lf 134154512400466) (lf 1216014783430656015)) (node (lf 64324987297813) (lf 9298239972726016966702) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 130852689133610) (lf 7583965257) (lf 7583965257)) (node (lf 132507191877809) (lf 115458251046926) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945329673) (lf 6420241635954756255760) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058205) (lf 8855401037858544992332) (lf 12685058205) (lf 12685058205)) (node (lf 16577650887) (lf 639585916695986184) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456473) (lf 1071984262045827092) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319057) (lf 9372080982320913285148) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 10805641224) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 135249057988616) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 7748524313849688014884) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1188989885655154697) (lf 3318163) (lf 8781541999571487998020) (lf 1188989885655154697)) (node (lf 1433647) (lf 9298077842039919706156) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 10805788698) (lf 114912724082885) (lf 114912724082885)) (node (lf 876587) (lf 9529622542) (lf 876587) (lf 876587))) (node (node (lf 7600842271574581174410) (lf 981891931754414110) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16577405111) (lf 9150485880549023481910) (lf 16577405111) (lf 16577405111)) (node (lf 6107603027) (lf 17248583748) (lf 6107603027) (lf 6107603027)) (node (lf 66528305913909) (lf 747687700647411732) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107160603) (lf 7600959357463881646096) (lf 6107160603) (lf 6107160603)) (node (lf 12819325087) (lf 9372026966613175435342) (lf 12819325087) (lf 12819325087)) (node (lf 14564368585) (lf 9126969352) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002892771967038) (lf 882790193923702810) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 125356406571173) (lf 9298077834343338311710) (lf 125356406571173) (lf 125356406571173)) (node (lf 7896134315035445444742) (lf 1157533965281181708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810649) (lf 1071933684510261260) (lf 1810649) (lf 1810649)) (node (lf 3260709) (lf 945847186716180518) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597722763) (lf 3309929) (lf 8560199086184591867974) (lf 9597722763)) (node (lf 131404458745999) (lf 7600869301964008489006) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 1157555957124677668) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856929871) (lf 91268994875406) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 97316511015049) (lf 1144026468625399884) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639529) (lf 8043735281518988918842) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726248130400632852) (lf 1071967772794011722) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041811574325428) (lf 1071947978161569812) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 85837127663781805736280084) (lf 8855211858086892765208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 9372063014101892137072) (lf 1564849) (lf 1564849)) (node (lf 8191345281055680184474) (lf 7231871349203642138632) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105593) (lf 108861986488346) (lf 2105593) (lf 2105593))) (node (node (lf 1035927981128999046) (lf 7379517376979811090472) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912455614661) (lf 1157515273717448718) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 7231871351402665394188) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 108862791794726) (lf 3326251) (lf 3326251)))) (node (node (node (lf 112711552835723) (lf 3277173) (lf 8781596046065551425610) (lf 112711552835723)) (node (lf 11879702701) (lf 9298077843139431333934) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717199) (lf 1071947981584711718) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407143362735) (lf 9076680867865308987406) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46731190542357) (lf 6198808649475800924176) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325083) (lf 9150539933640156676168) (lf 12819325083) (lf 12819325083)) (node (lf 65426781003847) (lf 1157560359734657128) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805189939383) (lf 1071964470836232212) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960982613844549646) (lf 7379472334386467536924) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1663171) (lf 738678858701897736) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 8781532959386884407304) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 7305658340891777351716) (lf 3326217) (lf 3326217))) (node (node (lf 101716168335497) (lf 8855364989270316662824) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 10805690382) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 9002893890470824935436) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 891820483057057834) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13355786375) (lf 3195211) (lf 13556596778) (lf 13355786375)) (node (lf 24741897609229) (lf 7527109346167288709164) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058123378647646346) (lf 747686059164614682) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803241) (lf 134149814779916) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96216999387271) (lf 3383707) (lf 134156391448686) (lf 96216999387271)) (node (lf 16443187381) (lf 9371765743541136310324) (lf 16443187381) (lf 16443187381)) (node (lf 14027448521) (lf 344097) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011328954544) (lf 130851414065166) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 12416393353) (lf 7895981161854204739600) (lf 12416393353) (lf 12416393353)) (node (lf 4228341815) (lf 9150666036628746534988) (lf 4228341815) (lf 4228341815)) (node (lf 8120901719) (lf 8559928836122088685576) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 15972810772) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1315079681447624741) (lf 9371720695450234617886) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179225630408775) (lf 88520081440780) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587343) (lf 7305550241306580729868) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 111061680865316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110510650499207) (lf 3473761) (lf 9002920942854914785348) (lf 110510650499207)) (node (lf 61026049810471) (lf 9371873825534146887724) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793849485) (lf 1157516374705487908) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943819) (lf 7748326143371455447054) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 954870335063883822) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 7896134305132256542774) (lf 16577454263) (lf 16577454263)) (node (lf 7718264915) (lf 1157540566243360838) (lf 7718264915) (lf 7718264915)) (node (lf 13724918087124272185396) (lf 945846087204503572) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 120409073885339) (lf 9371864802941729341456) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 9298239993616737894484) (lf 17114325175) (lf 17114325175)) (node (lf 14564270233) (lf 7305604282303086018568) (lf 14564270233) (lf 14564270233)) (node (lf 140203773386943) (lf 1071941381091835930) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 161631296618535) (lf 9371927861033094037534) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646665) (lf 1157552656979132428) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 6051225687487578062860) (lf 1777873) (lf 1777873)) (node (lf 3211559) (lf 11140415526) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624270987) (lf 3309933) (lf 111063962566726) (lf 13624270987)) (node (lf 1071961176731410574) (lf 9150404811357684154414) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232104501263) (lf 17248321572) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438094895) (lf 945833992576647182) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114910844559501) (lf 1117005970372755534) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416639129) (lf 9371927876426256826426) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 17248632906) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440377431) (lf 107756703268884) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 121506572230797) (lf 9371864807339775852568) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548465) (lf 10805583914) (lf 1548465) (lf 1548465)) (node (lf 999919527894007962) (lf 9076545756577952743432) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3252619) (lf 9002956948562189631514) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241189) (lf 8043618178033072422952) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 141296773971982) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 91268860657676) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 111061815083046) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112711552966797) (lf 3252619) (lf 127556905664586) (lf 112711552966797)) (node (lf 11879686313) (lf 8855364992568851546158) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297862) (lf 17248337958) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762365821102) (lf 9002902898769591320590) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429708441) (lf 7895909104260166680592) (lf 14429708441) (lf 14429708441)) (node (lf 4094124061) (lf 9298140907827865796680) (lf 4094124061) (lf 4094124061)) (node (lf 14564384979) (lf 17248927854) (lf 14564384979) (lf 14564384979)) (node (lf 1117028512710705334) (lf 1044943972181000212) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12819095695) (lf 7895990175650529263644) (lf 12819095695) (lf 12819095695)) (node (lf 1459212463857270853) (lf 141296371318792) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 8781541966586139164680) (lf 6376087631) (lf 6376087631)) (node (lf 3326221) (lf 882795691481841700) (lf 3326221) (lf 3326221))) (node (node (lf 128104984289445) (lf 9298113868637915480104) (lf 128104984289445) (lf 128104984289445)) (node (lf 50033081294923) (lf 91270269943828) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266164902) (lf 7748524300655548481548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 1071964470836232234) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1368199) (lf 3391821) (lf 1099005860212703274) (lf 1368199)) (node (lf 3020201997) (lf 9150485875051465343020) (lf 3020201997) (lf 3020201997)) (node (lf 5436448843) (lf 141297579278362) (lf 5436448843) (lf 5436448843)) (node (lf 9150666052579048063144) (lf 882783596853755918) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96217938911371) (lf 900827137522073616) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 9150503893848021368884) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 909834887673495620) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 738675003700232212) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 7600842263873569800208) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 9372062994310682837068) (lf 4228309039) (lf 4228309039)) (node (lf 8120901705) (lf 747672307484491784) (lf 8120901705) (lf 8120901705)) (node (lf 8389566525) (lf 738675004102967322) (lf 8389566525) (lf 8389566525))) (node (node (lf 1315079681447624741) (lf 7895990176750040891422) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486189767) (lf 1157515273583230988) (lf 127007486189767) (lf 127007486189767)) (node (lf 761937) (lf 8781289767206029213708) (lf 761937) (lf 761937)) (node (lf 3522845) (lf 115459727441956) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110511187435657) (lf 3162467) (lf 8781596042767016542276) (lf 110511187435657)) (node (lf 61026049777679) (lf 9150548925446248644652) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 1157532867380150308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533741) (lf 84671925010446) (lf 8389533741) (lf 8389533741))) (node (node (lf 82208726765350394861289480) (lf 900827140340645946) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819292327) (lf 9371909859828724056118) (lf 12819292327) (lf 12819292327)) (node (lf 119860996235458) (lf 1157555959406379078) (lf 119860996235458) (lf 119860996235458)) (node (lf 136905641205973) (lf 1107975676205760532) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120409073868939) (lf 9372026932528314974224) (lf 120409073868939) (lf 120409073868939)) (node (lf 9371806279240076607646) (lf 9150666042126304673878) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 52232909840411) (lf 9002704737087451774984) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881518900173848766) (lf 7748515301152875118618) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 96218610196615) (lf 7527046293573482151976) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 1157560353560641548) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 9002704739286475030540) (lf 1712289) (lf 1712289)) (node (lf 3424553) (lf 9002893904764476096550) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42333143965709) (lf 3285391) (lf 8781695123058330501190) (lf 42333143965709)) (node (lf 3288719401) (lf 8855274920576303972398) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967755) (lf 1157532867514368038) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735787) (lf 1107963581577904142) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 221205) (lf 1144046259834699888) (lf 221205) (lf 221205)) (node (lf 16711622837) (lf 9150503904843137646664) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 1157560358258262098) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69826975260759) (lf 127550328487956) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302559) (lf 6346391615862070296604) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 2105377) (lf 1515681) (lf 1515681)) (node (lf 6241820701) (lf 909801896485928968) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 9076843004048964386842) (lf 3449251) (lf 3449251))) (node (node (lf 89462576903014139050622984) (lf 7896107275837910876200) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107132035269) (lf 1157533965415399438) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1044912086343565324) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 9076743931454231822374) (lf 3359035) (lf 3359035)))) (node (node (node (lf 918828892453707914) (lf 3449251) (lf 134153975529546) (lf 918828892453707914)) (node (lf 16174686377) (lf 8855401021365870575662) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 141300532297770) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211049) (lf 8560199055398266290190) (lf 7584211049) (lf 7584211049))) (node (node (lf 14429905031) (lf 7526983229984559317008) (lf 14429905031) (lf 14429905031)) (node (lf 4094009373) (lf 9298276015816687157320) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631495) (lf 630578715964833800) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528306077785) (lf 1044946171204288532) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1318945) (lf 8043618171436002656284) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1157533965012746248) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604055) (lf 8781559980984648679432) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 1044925280483098660) (lf 3375377) (lf 3375377))) (node (node (lf 6789194545579406164104) (lf 9298239969427482083368) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246157188956235) (lf 141300398063636) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129453998121) (lf 108861046964236) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162439) (lf 909835981346619434) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 22541666230281) (lf 3424597) (lf 15972810794) (lf 22541666230281)) (node (lf 846773498580074636) (lf 7896125292435443646508) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6241755211) (lf 1157552657918656538) (lf 6241755211) (lf 6241755211)) (node (lf 9150666052578913616040) (lf 1044913185855012878) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198828687) (lf 954870333587488792) (lf 113811198828687) (lf 113811198828687)) (node (lf 1396180759832100919) (lf 9372026952319524274228) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 16174948497) (lf 1157552660737228868) (lf 16174948497) (lf 16174948497)) (node (lf 68727329415253) (lf 891797393312530452) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3959660571) (lf 7379517363785671557136) (lf 3959660571) (lf 3959660571)) (node (lf 8523341871) (lf 9150548944137946316878) (lf 8523341871) (lf 8523341871)) (node (lf 14564384981) (lf 909801896485748744) (lf 14564384981) (lf 14564384981)) (node (lf 140754468700348) (lf 7748380193164053757978) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 125906229502117) (lf 8043618172535514284062) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 141296639754252) (lf 127007083520135) (lf 127007083520135)) (node (lf 1827033) (lf 76968632680460) (lf 1827033) (lf 1827033)) (node (lf 3490079) (lf 134151425392676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900803498022609030) (lf 3309923) (lf 130855037943876) (lf 900803498022609030)) (node (lf 131403519221903) (lf 9298239971626505338924) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139655) (lf 1157536165915082788) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639371844128178220) (lf 8560027918612425900046) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 82209907429036952849055752) (lf 1080973874818842696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9372062982216054931510) (lf 8120639543) (lf 8120639543)) (node (lf 46734814781461) (lf 17248600134) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748884) (lf 891803990382395412) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 981886983818403978) (lf 7895918115857467949080) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 466993) (lf 9298239996915272777818) (lf 466993) (lf 466993)) (node (lf 122610245066955) (lf 9002749773083725561864) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 107762474844186) (lf 1056889) (lf 1056889))) (node (node (lf 100617059360903) (lf 7600842277067709333544) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877828) (lf 141296773791758) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892581) (lf 7453223273088327909388) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 7748524314949199642662) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1207006484530167821) (lf 3482023) (lf 130855172161606) (lf 1207006484530167821)) (node (lf 3288702993) (lf 8855337970971087274030) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 945847192018108454) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735727) (lf 7748515294555805351950) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5704458261) (lf 6420151563962208682000) (lf 5704458261) (lf 5704458261)) (node (lf 1531963) (lf 9150512912042392404040) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 17248698450) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672215) (lf 344084) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551816850933027127310) (lf 8043492070646436053020) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 2105505) (lf 725157614459142152) (lf 2105505) (lf 2105505)) (node (lf 14832853205) (lf 1098953083654062088) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 130852219371546) (lf 3383707) (lf 3383707))) (node (node (lf 101716168335525) (lf 8855355982071061905448) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595131529) (lf 1157552657113350158) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 9395585036) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 9076870032243798425638) (lf 3408193) (lf 3408193)))) (node (node (node (lf 43432789811215) (lf 3219847) (lf 9076843034835289964626) (lf 43432789811215)) (node (lf 1491124) (lf 8855419035764380090414) (lf 1491124) (lf 1491124)) (node (lf 5436465169) (lf 115457378631722) (lf 5436465169) (lf 5436465169)) (node (lf 7584161841) (lf 8560235084195285319694) (lf 7584161841) (lf 7584161841))) (node (node (lf 117659959230598) (lf 6420223621556246741008) (lf 117659959230598) (lf 117659959230598)) (node (lf 12685107373) (lf 8855365009061525962828) (lf 12685107373) (lf 12685107373)) (node (lf 14430134471) (lf 8559919828922833928200) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955258445950812216) (lf 1044950569250865172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270353) (lf 9371864809538799108124) (lf 270353) (lf 270353)) (node (lf 954875284611965122) (lf 1157552656710696968) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523603999) (lf 115457848393736) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 7748515306650433257508) (lf 3490065) (lf 3490065))) (node (node (lf 58827026571307) (lf 9372080988917983051816) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314784459) (lf 141301337702420) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621357445551554600) (lf 8781596011980690964492) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342663) (lf 1098987168514752554) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p33930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c3a38abf15661d1456086a323da2dfc5c185cd0d7d47b63a18747157e2acc289874515821a8c39c870310f21d643dc88750eae1dec3a48abd0c6a2ab431b8a0d0b6a16ac1ae835323c6476421d822506f20f7c0c48ce503b61b240cc89cca3b3014c036892102fe47628f5c39123d30dcc8f3d0db0fed479616382c9139a00ec4a551e384c609944e68039124147862d8835f06b204528efc7430e922af43a28ac106ee477631a8aaca3b7045c3a18747157e1d2455e874515821ce42da85b10b560d7c1a984df02a21a5c4ba8703028621d431b86350eae2834556877b087601b4490826523b3122c05f51d78f0a04228eac97500de05528e9c8731107221444151d1a39a248400f91cf822a252a8e6c5b506be0d7403680d4a397472c1ba474b8e961e840ca51cb8fea47263d58194a38f44fc0d851c58f521fce41387f2910f21dc44351c38e8a1d0c5608747157e2acc3518a50a38312fc60251bf86ee1afa8dec033000d46ee02690cc9813302437a8c009847048c6154ab186e21fae2de87eb0ce321f441b466f8ce217143374a518e860d4c2d5835f02aa25d445a85b50b462ed46028143184646ec5288007197201340288be508e2332c2238ab0a37730143a183530b560d7c0aa8975237203744a551b98b620d7c1ac800b022929463a188b50b560d7c1a9815512ea001c5da87430b6a0d7c1ae835314a201342f680d12372071c49081e100aa087c5064a5198d61d0c1ae834b009a322c5f28249045a29428dccbe50e8616d41af835d1706034c0578920a36f32fc2228ceea36b175487b51b3809a05028d8c5e30cd146be2f283aca35b05a409d51ab8e8e1d0c2f186e8a3530124003476190fa1d82898c7b522620e428d3c35d0696006c00a8248a34b0d741a58017002209228d1c4ff0759468600c83aca33f0134003519d850e06528cdcc0301b2334a098c327026205d28ccc26f033207da8cbc73f0a1e15b42cd43ad86ca0eb28c5c495231545e62d1874322f14656247800722f60d8c1f151938696168c0ba5191809201d2414c59b0e4a22344145189830615948c4518f83060c0419183609277020403f893aa31b099c111518b86ee0f8a8c4c5830b71461e29384d8a30b0d8c247858317da0f242dc83fb0a4e0e12347c74909361a3a5d1c1b703ed2e865d08ba306c1460e3a4868e97db157c2b0838497d72fb45f58360927b24f403e8948a3031f7c1a050af8b7a42bc10249a38cee194a1e4c48f079216e24c9c9a3010201fc4c949a3934601f452e517f86c60e0a8bec19903f91d6e3ca82e30eb61f6a1e4c3c908e145ee1b28399000d45e6238847722ef18bc33551758c62172a8b9c04900e145c63ae8834a2df1d5c43a48318eb620c42cd516d8b3e11c2446c88f111945ae0fd801b07d145a661b8c3506c1459e2e78382a2cb0aac14146138c261c428b1c26f060a06645cacb97172a0d828b0c26f060a31360cc821e8f9f313462783608f27052c145879310ee1f3a8afc5e10b9545762eb8434a2b72fbc5f8836098a331446298360a2b3006c003515797e62fd41b0515587ea43be8778206a2a70c9417451118b7a44440d75151a14e203a8a7c5e30b951dc643787708faf223c3eb43a586ca0e92394c73b0e51453644287908fc71d04340834110ba217c3f1514b8f7e212e43e884aa2931d145048a66a28f08bc11b8bcea2571d243a28743151a2a2431a8a688ffb44ac1c747c3904e1ff23a7c74f0f8545161138208a28708b41045141835e064c89fd1050f59449e31283f88f8f1d243a391268ea71d4c3e3513d8f8e0dc43a987f4a27718b41fc90ef041144e6872838ea26f06cc89ac7530f6944ce3da839322631d4c3ff512f89fe0064080512d8e921d1c30a8617075e072c1c781af22571ff441387b2a253176c30a4ab98e921d1c2fb85f91571449e2fb85f9166d43d687a85bc902321bc40847ab8ea61eaa892c367085a0e12891c35d06a6012c216822100ed4486108911f832a447688287bea14718ac851511b897a0dd288cc00b000d445e413881aa22b08bc10251138b7a44463d7887f1071443e0e78192a21b08dc0d9510b99e212f46525109876a0e3a883c4d30d7d441643e87a08ed321f43b451038ea20fda880d0ad102143fe01780d2a1fb03040048047014943ee36c8a8aa1f30ad437650f78e8e1d1414a86c0a1eb20fc869c81307f128263a4874521a62822879c41b07ee43c686e8370a1df1f14409c82710251d4640985bd0ea220fa86ad0d5050543b60238015000d43ae22290e987f2439e1c990e5a172203a871c41b21c30fdc86fc37521bb203486dc87d0fd543663a3874309fa1ba286bc1cb035d435614e81b2a1a71d243a286390c762a1a504ca090c6a281a868c7c10e9a1ebc0d750cf808e43360088006a197050c02f50c98b92431e02390c58012001a861c047000d430620d8374a17f42a410450bd8b7a0e4c85dc839217321fc3fc47c38f86081a85bc5bd215e082285ac86f0f8520ee41d85bc948f1d1c3a28a4714e21a9453950b3842a108451050b189fe12e2851d0a30b7a42be3e190ad90de20ea855c1b321531f04853c87f0f5d4296117862b0411428e1178208a14308bc0d9509f990a073c619509d990a08bc671509b8bd61baa84cc48704c617dc34050978b6a16c484ac39507c1) (ReplayFast.packedGroup 6 0x278c2fa8ce523b6185c2ed91c2925f1d1c3a18b170e922c4c3c989e30bea1d1458c8a99034a1a942ea85d119c91e4e0c487430e8e2c5c3a28b190e922c4c39c879315b6145c2f986371452066454c86a505ea0b0c38191fb10e5231e3a387450d811e4e3a1874516321d2458991e30e861e4c01d894f007224bc3a38b170e8a2c6435291d68f2747d43a188c70e8e2c5c3a28b190b6a16ac1af835d06a61e4c3528a99033225fc0a8804900ea001c547c01101a525fe2da835f06ba01e403b804701a51e4e8fa805303121d1c3a18b170e8a2c642da85b106be0d741ac91f9125e034c02391ff12fe01dc2ae82fb03322a64161879301ca2a3a3c9c17b0f2547fe8fa87430e8a2c643a48b1300d247728fcd1f50b560d7c1a980ad23f2066403c807523fb01240a851f98e8616c41af835915322a3c8ebc7470e862c5c161874516320bd48fa81890b560d7c1a9851b23ae03944bf8151009247e48fdc7550f9a0a228fcc7470e862c5c16188c70e7221cc38185f122d6001a8ebc7470e862c5c28d82c30e8a2c6417a817f03120a2c3e6875523ad47d61ae8353044647b28b5c5b50b620d741ac803322d547ce00d81faa3db1d0c3a48b130e8a477458c51e3a3c62a628f2c8790e05478e0cc91dd8c6e28a28edc5d10e921d1c2f081e30c2d47662878702a20316f488083f4a3ab46d410f51d1809a47360098006a38733ac645874306ba0d2c1258c6b045e29a255fc371157b47140c84aad8f2222143c24aab8eb22172547c115129d294600980d2939b0d741a9800712ea06640208061044525d61ae83530441252e3a487470c2e00ec30a461f8e921d1c6728c4903ea187630f85bf0c3924865bb8b73076a2dfa45ac703078a21e4403c85f100d1b261ae8359218a07ea018c7490e8a1d0c5608abd23861d0c3a48abd0e8a2b048ee87430e8e2afc018894b059205f43648aab0a2e1d2455e88b512ea01b4490826523da47624bac8b50e861d1c55f8745158225d43528a8f0062252c1648749157a1b2455585f30a2e121c2da85ab06ba0d4c21d822506d606240cc83c5139a202c13181db141b1d743de49758e861d1c55f803112960b243a48abd0d922aac2f98517090e1d1456087390b6a16ac381863510f22ab43ac8807116a0f144ba836b087522d63a1803112961b24555801d0042473449040318e861d2455e8745158228340188635155a474445a91b9000e019c5284031a3a2283401886c90e861d1c55f8745158222d42d885ab06ba0d641a986a5151e137c14d85d723c20e040338222a3a31d0c3a48abd0e8a470c56051cf83ea068a559c35d06a626760cc822092eb014c3a18749157a1d1c55f86c9155617cc28b84870e720b2438188750eae26740be877b12ea01a44908265017d267602987430e922af43a38abf0d922aac2f985170e8a2b044ce8635124201b45564a0d8e861d2455e874515821d1c55f86c9155617cc31a8aad0c6e283434b8517116a16c41af8359239e014c036806f00ce24844ba899d05922aca8e7c7430e922af43a28ac10c6e28348acc35d06a6088a559c94b22320452018c7430e922af43a38abf0d922aac2f98745158222d455986a322b200c28e1c637141945661c191670ba63392018c7450e862b043a38abf15661d2455e86c9155617cc45a85b50b560d6431a8aad086a10ec02580530c6e2834036806f124225d48ea82c705920b0c4e6894b151e001c018801723311b263a18749157a1d1456086c923b92ade86180d28d931d0c3a48abd156e2734364801d0e8a2b042d8835f06b218dc8e88a0c956f1b2400e87430e8e2afc3a48abd0e8a2b0445a85b50b6216ac1ac8637239e28348e68921238610d421d83eb07c6012c029806f0be225d455b899d0d4a2a3c8ac9198956f1d0c3a38abf116a143c55b839d000d26763a2874315820bec2ae8749157a122c132817f0e8e2afc39c835f133947563a2874315820bec2ae8749157a122c132817f0e8e2afc39c835f0d46144c4cec70310e621d43aa87570f221dec41681490176166c08b815b00f6464c4ce51c38e861d2455e8745158218dc50691cf0d9200743a38abf0e7216c42d5835f06b20d4c1b5837715661a8c2898555238617c438188730eaa207426481151296039c8ea51c38e8a1d0c5608749157a1b2400e8637141a22d42da85b106ba0d641a983e903f6006c8f782228d931d0c3a38abf0e922af43a28ac10b6a16c41ae835923b617c42fa89cd23860fac0fe86370c6a175c5068aad03320ddc54786c90d4a2e0a8e1c74323862ab43a18749157a1d1431a8ac0a3871d0c3a48abd0e8e2afc8ed85f5139a00e4490803b129600cc8f291e3116a16d42d5835f06a647cc21d843906ee0de48fa91c3141a01544ba815323ef014400351c38e861d2455e8747157e17d44e6874506ba0d4c11291c303321b228fac7450e862b043a38abf15661a8c3a48abd06ba0d4c5da86370d92313450651f38e861d2455e848b0e8e2afc28d817d00a647c605f91ed8ef61d5c8efc7870215476e3a18747157e1d2455e8745158222d42da85ab0c6e18d45068aad239e47b48ef84350876012c029806d00de24844ba817f04ca157417d91d90ef21d543c881490296476c28d894b23c344648f051cf8e861d1c55f85b106be0d6416491e5239d47be0338006a3db)) (q (ReplayFast.packedGroup 6 0x34449b80b50e921d0c19d80b102ce03bc4d840b58e861d243a38b470172145c57a850f167616543c28ba312a60b0c3ef879b0e8a2d2417d817b016e1ce407780f1136200c418c834102ce098405a89f900762d7205cc7430e921d1c5a387851746254c161874516921a9414288730ef205ec05b88d70e7216c41af83590e060f04075811523722cc400e800702c2200c49b88c7176a02e405f48c7816e1d243a18485091247d457a8377178502e600e80b70e921d0c1ae83530696098412f825913f22904544803b15ea087c2449215017201ec1244803806a00dc902416186be1d0c3a48747168e1e145d1895307820b0c3a28b490d4a1ce443986ff0fbe1e6c17d817b016e16d41ae814301662cec07780f1136200c418c815f068201ec0588802816720ac3cd87450e861d245a4855d02f602dc3a38b470e7216d41af835d0daa00c407689b10af2166c0b0807b0166200e068893687831d0c3a38749168e0b0c3a28b490d4a1ce443986ff0e061e145d18953050a489460287450e8e1b0c1af83590b62045400e91b90d9620ac40187430e922d242ae817b11ae2d1c39c85a3000e231c1b585d309a62ffc914837715ea481401a89370912166c1e084e5070e142459d52298e861d2446b874d0702015c01b8936918f02dc4638bc30baa1d344ba91dca44b02dc5c84ba3858605ec28d80e5021102de3a1874906a616ac1af80b711ae2e8c003804902a2261402592291362014c91282b1006130266048c04a4171d1c3a185eb2415075e0eb878910be1ee2556c17d1559441e3a387430dd51f863a38745220d1e1e1a0810b0fc221dc3c3522b8b6a0d7c1ae809501a548a65ed80b70e861d2446b8006a4271f841a04bdb86be011c9094ba3816e1d243a188d7000e1d243a1835f06ba0d2c02380490eb209248c98a89136201f449b806300c21f568ee874c8eb3011c5f445598b9e1852226c7490e860d741a5807b045a092454440b7816e00442da835f06ba002c06940b7801602da0a4c7490e8616d48bc866e816f02dc3a18749126e05244a985b506ba0d6400c855915ea008424480110eb21df40fd8921036e06f48bc844c8efb1d243a3874306ba0d642ed86150b8217445d1866a8eb32d845bb87490e8616d42d1847717021144593455980221d2405b80190b6216d41f1916b0c060d741a587d5089a1d5c8bc444d816e1d0c3a489370e8e2d1c0a489530a3605f4029874516921ce459391df151219bc040825917c62f5c05d844d088a1df45ed8759085a20bc3a685590b35477e1ae834b0eaf06dc12440b78e861d2449b80010292254c0be805313f2007c130800b23c6477c3ab877b017e02dc23f807b164e45ec3ea51df803e1d0c3a38749168e0b2428d817d23bd489e0be810d017e1e1c43b877aa3fb174430a47d58e861d242da835d06be034c49b85b10b4611fc2448485164e2bd43a68471085a0f8a0a4d1b902911d763ae87d48293014c3a4874311ae16ac2d1835f000e011c024804b23fa464c4c289b1244a00c40788b3b0af2489c0a4475f846631a20a4c7450e861d245a482fb0aba05ec1a9834b02921e3c3af879902c60c4c1748ad0a44b1d143a1874916920bec2ae817b0b56168c18c922902921e3c3af879902c615cc91252298e861d242d585a3244d1f4644787d0a44f0474912c54b168147f62d5835f06a647f25e1c7490e8616d42d5835f06ba0d4c21b8401009e01441fe8b4101a2054c8c98b27126e26144d8807f023a2f0a911c87b244320cc3c5521f876a32942738c9aa13b487c91083b5213a3192910cc5b18ee08bc65b521f98e632841178c56a39b013c8e652038bee480a90eccb3198a1114671520b85761baa0a5c2fb029547b61618702924347b44908c950772327a902c7490e8648142f9920aa40b1d243a1920515e945f61ae835922f928a62fa8a28a4371e1c43b882ca4331d643be4887911e1e6240fc887103d02360468006a42f13fc25a4aad821a2ab40a5486d90fe21b290ac1e1241148463a387432421484e0249192a423141c37451f980c2001a8f6c921077647b28eec7490e8a1d0c8ee91f91691483e11291dd23f548360258006a41717e44fc52098baa0692903cca508363332902c5f513b9480e0118b7ea4031d143a1874716961d245a485b50b620fac57d85f300422dfa8b7c59b0e0645bc41651ff951a193459551fb8e8a1d0c3a48b4906ba0d4c11291f98c7229128eec7490e8647728f6c3b71965478e3a487470c3a1d0c5a3895313f22bd42fc802516fd477631a863b1481475e3a487470b6a16c41ae835903ee0f8c2f0861494a316d41af835d06b200b452881f6a387005c0034b178d9e16f2589c3df07012c161ba8adba38a064a54cc7490e8e17840f5861694d31d743c04a29803e2dfa3a6c74d12ea47b24f1c35903fa07e44a7c00d000d1d363a1874516321d2458991dd236a1d32497c38b0f2742ec2de474d8e8e1d0c58b874916261e4c4f185f519d21d0c3a38b170e8a2c6451486a3160a1a64497819f0e922c4c3c986170bbe176c31987170b7a20e43a687f90e860d2c8ed835d049629a43a487470f2618741d78b171626278c2fa8263058e16c42d5835f06b2137c1ef8115129e05f454c864d18d23224115847d0fc52a661c78cbe945324bc0cf87470e862c5c3a48b130f26) (ReplayFast.packedGroup 6 0x231c0a88049000e003c00683e103f2222a46bc7450e861d1c5a585b50b620d741ac81fd07d6222e4ff92051115231e1e085d50b9a082c2e985b50b561e1421a804b00e21d143a1898700661af45508747169602c44638afb0be63114600818b01ca27fc01a8954918f17542e687450e861d1c5a580b1007200cc4ff86bd0bea2a84445c18b18891e163a28743016218e458c43c18ba60f043c287d4806717543a287470b9a174c3a18b4b016216d42d88975148a00cc1f08afb0be631141088c84806700cc3a2874311b2485a019c5cd0ba61d143a18747169602c42da85b10b56135c59a88030be617d457d89ff07c20fac01d8039003a255449c803304ca02c424587450e861d1c5a582c90a2623641af85ab06a6057c029922701ce261c40ed1a902a1200e6008c9f097e33423f0c5cd0fbf17742e547cd81621d143a185b50b620d741ac81fd07d227fc3e4d20315f51e6e27f80fa8f2b02c43a287430c6e01544c3479186ca0f341c047858b6a16ac21d47558ba61f822cac17d0592146c08492230e05132644588330f2912162ef83ea889b1d243a3844c82bf057c1b28006889b177c30b4403879a010a091c123130625e409489608247048c4d0811d159d0f061ae83530baa08921c1cbaf183e050c600433b86ca42c20afc35d06a647540af4317825230aa0afc317009e057a18bc16706ba0d2c19d815f0faa10041fe8403062e093c2d5835306be054c05887450e860e0c4c3863712d10e0e1af91930b6a0d7406880b10e8a1d0c1c1863712722a34595805501022e321c1c0b10e8628bc505898f1476193408e8c2082bf16d42d5815e86770d741a991d48247048c08d89ae85171d0c1458972862f1d243a1830f8bca19a2145c7431506308c52d40b783563192058c7490e8616ac1af8353016e02c40aa8984816b0d741a98c4c816302c405b87490e860d741ac83530696089452080b5172a0a261088b9e816b1d0c3a480b706a60d7405882251482085410b8c3281670d741a9920f0e9902c605a80b301621d5440e87450e861d245a4855d016e1d1c5a385b50b560d741a9828908760dac1bb85d716621a8c28984c901ce254c01d822303450a263a680b7177602dc3a4874306ba0d4c02d8223148108662eb838282cf16d42d5835d06a601440b0c22302bf10e43ea40b5831202c43aa87cd0e8a1d0c3a48b4905f61d1c5a380b502c2057c54f86a505860a220b0c0b3016e1d243a188d70e8e2d1c2da835f06ba481430e8baf0016050c0208c1f233e03420afc0b3031202c43aa87c90e861d2405b88d7033207845208161001247748fa815f000d05863a287430e922d2417d80b70b6a0d7c1ae80d1126e015412f8b9b043211345c6415f816e16d42d5804f087102e628090f8816b02cc2da835d06be02dc3a187490e8a2d242ae817b01621d543c8814b0e8e2d1c17d87cd031202e454f80b5126e034400488d7139a1d0c3a480b3001202dc46b85b50b5647748fa84390267013c00340b58e921d0c0568055016a290205cc6a505860a2a05ac199008246e402240b38e921d0c0588755016a2cc43c8813301661d0c3a4835f06b216c408a895301ca2a7c2da835d016e035449b8af523c602e40cc8055148104ce3a187490b6a0d741af80b701aa24dc3a28b490aba05ec2d5814b00ae47d421d837715ea1d0c3a485b506ba0d7c05b80d5126e16c41ac811516ca00844a940b58e861d242da835d06be02dc06a8937103a1e443a28b490aba05ec3a38b470b561a8c28980b50296132402b836b087647d205ac7490e8616c41af835901ce02d205cc7430e9216d41ae835f016e035449b85b106b22d7401080b5822a254a059c7430e9216d41ae835f016e035449b80b306ee1d3402b8bba816716c42d591b509bd02c63a287430e922d240bd80b70e8e2d1c39c85b50b6216ac1af835d0f0a21cc0588a9f0166254c28d82c90216042400e80e701aa2cc449b801f004227e457a80b90332290409983eb016a137a099c3770c761d3205cc73906ba0d641a9829b03fa02d634b85f10e0502ce43980b70e861d1c3a48b470e7216d41af835d016a2cec28780b9126e03544018035006e27e430e82c7175e30043808143016502e63a187470e922d1c05a8b3b01622a7c05c815f058e04cc4fc415f8e861d240588a9f016a2cec3ef817b0e8a1d0c3a48b4905f61ce405c8341105604cc8dc835f06b216c408a80ad0e861d2446b8041000e1d0c3a38749168e143c3a28b490aba05ec05b87390b6a168c0af89b10af20c742cd8a89090a11fc8fa8b271786026c1fe83cd08e1057e3a487430b460d7c0768031061e0c5c5688a89012e04c2099c35f06b216c408a801d23721d0c3a38749168e143c41587790e8a2d242ae817b11ae1ce401d8af50912166c8cb80bd0af22d0403d89b1232604cc00340b58e861d243ef874516920bec0bd8747168e1ce407780f1136200c415f831906821d0c3a480b1153e1e6c0bd80b70e8e2d1c2da85b106be0d741ac8115016a02e449b803501a2200c30e807b18022ebc0a1815e817302dc3a4874304c2097c4fc9161148102d63a48743006e00ec49b826113f102c63ef879b0f0a1d143a1874916920bec0bd80b70e8e2d1c39c85b506be0d741618ba312a602e42ca850f167603bc07889b100620c641a0816700f6))) (q (q (ReplayFast.packedGroup 6 0xd4c0aa898700ca24e4132848b01660a2403d8015002602ec05e805500ae008400f8a4516322bec4ff919923161b0a144c0b10e861d1401980651272099439c874716961a5c8dc8955059203b42f8851b0e0621d443b885b09161a0432185b50b460d741a58019002e11dc12891fe82bf1934546410382fa042a059c00b006501961af85b506ba035400480d0806703b42f886970e8a1d0c3a38b4b0e720d7c2d5835300ca00740818155130e05ec01989550592146c46340338e8a1d0c1a985ab06be040c0aa898702f603b403280b307be00742f880330e8e2d2c1ae8037007624e44ff82c702be015452290f7043d057e058848b04ca16d42d5835d06a602fc3bf88330f76076c0c4822508761f52081c0ed00ca02cc0198a99003a17c43a287430e8e2d2c46c80b10e720d741a580530206255401b803b127227fc0bf826509160b1c05f877f000e20cc02387bb10c209240ec8681228e2a32081c7450e861d1c5a5851b0592019400e817d0d2e03b42f888d6816700cc0768065153217c434b87450e861d1c5a580b10e921ce42da85a306ba0d2c57d861d0c2a121c28b85df0bb602cc0818955007e0b24060870308ee094443a8b2b151a21dc326825b10b61a02081c7450e86236405885b50b460d741a591e1006a012c5ed8047127211bc12489b316562a3403e864d17c502ce1a980ed00ca1d243a3861d03ea00cc3a286c10e8623641af85ab02aa261c0598955006a24e44e687450e86291402a8289172d02ce07680650e921d1c30e81f50e8a1d0c57d801d0d2e2d2c46c80b10e720d7c2da85ab06ba040c164803f111603441b58007009e10dc059406581da17c434b87450e861d1c5a5873906be16d42d88359022a255419f859500ca0f8c0af80b58e861d144aa88d906be16c42d58353235205444c380e7166a135c27f800717b603ea032c7450e861d1c5a5835f06b216c408a89550a360b2434b80ed0be21ce4381887b10661e2c0be810b067e21d443b882d10e6221440b85b50b560d741a9836b0eaa01941bb8b190782055406a898712722e8c00f8aa113fe02d43ea43c18162120c3a2874311b21ce41af85ab0b460d4c02991a902a2261c2ad859b084a0fb42a38b430a6a14dc60e40658e8a1d0c46c87390d2e03b42f8835f06b216c408a89550e8e2d2c2ca80330b560d4c59a838501ce261c0aa8065000d0cfe3a3835901da00cc3a4835d0c3a18542f090f703ed0afe031800681db0afc1a985ab06be03b40aa815100921d143a188d9000d0afe00587430e8a46e44aa8747169602c41af85b50b620d7419f8afb22d60fa44ff80151452034c49c40ed8e8a1d0c3a38b4b01620d7c2da835d01da46e44aa83c1067e0afc57d80d522d624e4272ca2913fd0f0600580ec857f1d0c3a280ed23722554000835f0b6a16c41ae82bf067e2bec1f48953002a034c039433f8e861d148dc8955057e0dac3a38b4b05921a5c058873906be16d41ae888b00422a3c49c42bf8e8a1d0c1af85b50b620d741f5920115f624e4490801501a503b63a1874511b20d7c2da85b106ba0d6407682bf022a0fac4aa8afb2402248449c8ab702bd0afe07687430e8a261c0bd8747169602c42da85b1003a0afc164851b067e17cc2fa8afb13fe0f8401c815f1272014c132848b23e10cfe3a287430e8e2d2c15f851b0592007449b89868673108c21d8b18857f007407687450e86261c0bd86970e8e2d2c05887390b6a16c44aa833907c200dc01d815f127227fc0298265091617d416380bf057e1dfc27f8833167a21ec8ec43398e861d1400e80ed07822a844c386970e8e2d2c46c80b10e7216d42d58afb0be6145c19c89ff04c60b1c381887910be1ee40ed89cd148a477410b8b19175e10d40259118867330043a1874512aa2a8446c8035000e24e419c80d7183d0ce63a2874300922ebc8b0805514890afe3a287430b6216ac26b8803166903b63a18745130e05ec34b8747169602c439c836b0eaa1bf457d84870be6145c6008cd112c2007444583c506720cfc15f82c7059220044048805158227fc4aa888f106621dc01a879910f61dec49c80f101da1bec05f8b3d1366050c272816292c302c43a287430e8e2d2c2f988d906be16d42d8835d06b204545bf8955004224e455b80d48dfb1d0c3a283c11542261c3a38b4b11b202c41af85b50b620d6437e811507d225540af895312fe45f44ff8a2923f224e24a9c0330e8e1d148df46fd8e8a1d0c3a38b4b0dfa22d616382c913fe00ec4aa46fd879a00743aa86970e8a1d0c3a38b4b01621ce437e89550a36254c2fa89ff007224e4132848b12c21bfc4b48b1906ee2cd40738bff116a2fea4b4c17b00ae47c24b0c0b1091609943a287430e8e2d2c28d817b10ea21ec43b88330ef61e2c05f810d00ae039c58c83771669254e3a287430e8e2d2c37e89550a36007449bc17b0d2e235e39c88c78e0621ec419878b02151bf61e6801d0eaa05ec01986970e8a1d0c3a38b4b01621ce401b803b127227fc132848b0bea334465988b50dfa21d435f887706ee1dec58c8057017d22d63a287430b62168c36584e70a122cf2445c4870be6145c45a43c180661d1c3a282850d8100ce3a287430baa00cc4ba8a4480671d0c3a280330d7a2a842ea85cd0782174c3a38b4b11b20d7c2da85b10b560d741ac835311ae) (ReplayFast.packedGroup 6 0x113c2eb87430e8a16d41ae835f00d6034c49c87490e8e476c23e444f85121d0c3a285b506ba0d7c03580d312721d243a385b107c6113c57d892123b6174423ed12900c9113e2da87450e8616ac21d91fb163110965c88b65015e2efa144c0330e8a1d0c46c835f0b460d2c14489b3235205d21e0c42d009601ca144c7450e860a244c380530b6a0d741af806b01a624e43a38b4b016216c42d18359022a2554212836b078a2bec1f485cf0782007c4ff860306722efc5fd807d00fe2cac896847117e2476c89143c180d61d0c3a285b506ba0d7c06989390512261c21285b101621d1c5a5805306b204544aa836b078a2bec1f485cf0e922d845bb8b6500fa01fc1e08339151a2cac5c086670c2d0f1628d848b04ca05fc2f98021017e0f143c087e9101510963a1874506be0d642d8811512aa00b42da85ab07c6137c57d8b350042039c5b242898066098e3a2874311b20d7c2d58353103901ae3a287430e8e2d2c058801d00d617cc2fa8afb13fe098c01d803912aa24e40be82c90a36122c14491f0867300b43a2874306b20d4c4c380e701ca2cd455083770536066403c42898e861d140588747169601ac2f98afb0bea27fc01c8939007625542da85b10be20f84019835f0b560d4c0298289067205544c3805501ca29140cc8aa08673014c3a287430e8e2d2c01688d90672261c3ca8057148a2c640cc837715422cd43538c0486730d7c2d5835302a6059e0b380068513014c05887430e8a1d1c5a5806b0be62bec2fa89ff007625542f8835d06b207e4085815f805a1d143a187471696482c604410b805a1d143a1835f0b560d641a981550536261c0728aa080d71d143a1874716960a2445a828904c6042c1ef806b0e861d140af893902fe007421288330efe02f405f833910c61fa43de885d10be21e43a38b4b0e72113c4ff803b03ea255428d833f0e050ce602980b10e8a1d0c39c85b50b561a041e083391929113e02987450e8616d42d5835d06a6076c0c4843b044a2c6402c8a44884b1d0c3a2815f12720a2408583df00d6098c00e8747169602c439c87bb10c21a043218065035207ac4ff81d9858e07620afc0330e8a1d0c46c835f0b6a0d74068815f0f0a47e4522415f8e8a1d0c46c82be80d7007401687450e861d1c5a580b106be16d42d885ab06ba16642cb848b090624e458c80d1007200dc036806b00a627fc4aa8a45130e0b1c17b8aad01ce057a085c28904c602c43a287430e720d7c2da85b10b460d745ef83e119660f040858681091611f4241893916562c64068842d08e1042e144802d19ca098c00e87450e861d1c5a5835906a62174431885f0fd21ef40858955007627fc16381db03120b0e600829b050e2a82085c78916a21d143a1874716960b2428d810a84c702c43a2874304c609944ff803912710a2600e802d0e8a1d0c3a38b4b01621ce457d84870a2e0a244aa82c319ca2f7c6598c0107320f14404883310c20f04340909904ca27fc01a893887831d143a185b50b46190c228847716550e6601687450e8616c42d5836b098a057a161c7430e8a0a244aa874716962bec28b80b1090e00b43a4873906b20d4c30e81eb03ea00d414d89391542099416180650c86176c340861510ba173c42f833f23c901962da85a306ba0d2c03242898e8a1d0c3a38b4b15f6145c0588487003a1d2439c817d0592042c3c5878d10661fa443d880b0e060f141b582890c3a07d419fc02d0e8a1d0c3a38b4b0b6216ac1ac83530536137c55086a716690a263a287430e8e2d2c39c82c915f6145c00e817d02161e2c419887b0e021b2c05884870f1a1fa440583c3106a23641af85b50b460d2c5ef82890b360cfc22789b3165605d4238805122310cfe5ef87450e8616d42d885a30afa15e42b9815b16562cf45a18c1f08e2150c284428981621d143a18afb090e00743a38b4b0a2e05f4164810b0f1a1fa440583c506d61ce43c5883310f61c0c01685b10b56130c0af4033801600ca0afc4df1669019623b825102bd00ce00c80b10e8a1d0c3a38b4b00662bec2f985b50b4601945ef8cb3051233142388447165501963a187450b6a0d741af80d3127200cc3a487470b460d2c30e806508ee057c0db825082bf1d143a18b2b01622a34326815e85131d0c3a285b506ba0d7c069893901621d1c5a5803315f617cc46c8bdf16fe1f3449080af0bae0e042168bae80cb1d243a3877d0c3900ce3a485b50b6200cc1cc828900160fa42ed91790e921d1c2da85b106ba0d2c1f483e30b9e1d5c30b40338e861d140328939165600cc8d2815f8e8a1d0c5958749151a19bc0408be281db2184047c8330efd01961af85b506ba43fa019c7450e8602c41ae834b0c861934546801704a100b63a287430e8e2d2c05887390d2e03b42f88033237225540be82c90a361c0c43a88770ef6216c0328053011e00b449c826509161a0405f86430042007c57d89ff05122cac8ef815e851316d42d1839908ed00b63a4874706be16d41ae80d3005e00b430e408f80ca014c3a287430e8e2d2c34b80332372255416480ed0be21ce428d870310ea21dc42d877b02fa02c403d80b31272023c0488a8d1656096c23e864d0d0102ce132848b017501963a287430e8e2d2c34b80332372255416480ed0be21ce428d870310ea21dc3bd817d01620d7c2d885ab06b2)) (q (ReplayFast.packedGroup 6 0x1fc4cc4579940e19245014317812e01ec1ae8353062e1e143be43178f1a0d4c1a582e906be025c03d919306ba113c12785ab0f2a012c0a9878119de187c2bc8a6d062e294a30fc28b0e92187c3248a7e8f03113c04b878119211e560748cce8f1b16ac2d1835d06a6152c3c2c04b0445113e04b807b192217143a4874506ba0d4c1a585e7089e0f9c333804b00a20ff411182e90b2a1dec11687850f17295c31b8a588f0b025c64885e700f6113c02585c507ce0ff43338051080e0d741a9822306960ba42ca877b045a10f4141829d03661dfe3d988270ee6022418b87490e8a29fc31b8a808ef708545cd459598de08b45048a0081d3025c03d835d0f0a01241a583ed089e093c3bf8c910f1603a43bd878d0b2a1d623c6c5b507da16ac21c8749143a28ac501864b0e051dee3c280490b6a0fb42d5843906ba025c03d834b089e093c648844b0ef61c0c3ac822d14011e2e3c28789809245623c2c09700f60fb4227877f0b2e32423bdc44b088e31a42f68cb68b2f0d7403d834b049e0d4c174877b0b2e294c3c0c23319dd1dee1f685ab0b46152c1af807b232633bc119844b0af20c5c5364097812e1dec3bfcc9107da1df4023804d01324564094477d8b6a168c2278474812f025c3bdcbe9009e333a37dc3b506e1025e37d809717d11d6610a8bb28eaf10845d3474183c2068a381c4211765025e38185ab06a60d7c023804d02a616d41f684391922168c1a582e90a961bf43a08cef0eae025c30f475787da16523a0c74d0e922c2c57e864919dd1c0e02680470e9232443a1866f012f025c094c35306960ba437e83ed0b56168c2a585b508722eec61590b3042a283c094898c8dfb10845dd46fb8eb2456230fc61f0d03193c32680b08c3f1d24145864914ae308c4b846038eaa33ca2ccc9151256020c47b4597889633ba2cacbbb0b6a16ac21c842109c915e63a48743135a26a432589948ab31d5464080d917e914de5868b0b0c6e288229ac5bd21760e3a272c74d0e921d1457f84838c92287431b8b00889f17142da85a307ce1794238444d94ba2b843258adc884b264c49343e78e921d0c1ae834b0cde19a42f3824887cb05ec07382c502190f162c585088787293c87d8a7887330ab4141832701f10e0e24f827901a50cfe1f285af07cd0ce624a85610b710b0e3a08680857f1274068415583060552144c2710445059e2e78b1282c316742d0843882bf14842c4848f0b71042e00880a081d70b2428d859b24360422072cce3045e3192016c02d01ca011c02780e98b6a16ac1ae835302c1039601687450e862364866406ba26206c2032c00700120fa2019c43906fd00b63a287430e8e2d2c058835d06b20194019806b005a02d45ef85f30bea2bec4ff83cd03f902d63a487470bbe0f2c2ac402d806601ac016833f17c901ae019806500d603941ea83cb005a1d143a1835f0b6216ac1ac83530536045419f84df1542255405a8c0481cb01ac0198065005a1d143a18747169602c42d885ab06ba0d641a9829b01ca2a842fa89ff03fa07e41e6803b02be137c4aa80b581d22cd2035c0330e8a1d0c3a38b4b01622bec2f9806b016a03960168ce5188a1d143a1835906a60b0a05ac0b10e8a1d0c57d84870e8e2d2c28b8065070e17cc1e18809106621ec019802d0e921ce41ac83530bbe18542e7829b067e47b4550406b8e8a1d0c57d835f0b6a0d7400e80d3127202bc072403383120194019802d0e8a1d0c3a38b4b11b202c43a4835f0b6a0d74035893901a6034405a8afb0be6187c07582890bbe47f2075c5d7057e0e0205ac02d0e8a1d0c3a38b4b01620f341ea8039051227fc2fa8ce480d7019401687450e861d1c5a580b106be16c42d5835300d602d40aa898702160f341ea84df05122cd46728c05176a03ac2fa8055154227fc0cc8a4482171d143a183530b560d7c03580b502aa261c05880ad00661d1c5a588d915f601042f981f502ce0e0a05ac01d0162122c132817f00ca0e1c3a287430e8e2d2c02980bf0f021fa440580b515f617cc28b83c2816b0194019802d0e8a1d0c3a38b4b016216c42d583cd07aa137c59a810b051233942fa89ff007602d2144c7450e861d1c5a5802d0b6216ac26f8b35021613041cc8c9b193e1bd465282638bd24362085cc0517ee302425e85e921b22ffa035c065006600b43a2874311b20d7c2d885ab0b460d6408a895500d6014c0728afb02162d94602801f13fe098c1e584df17ee2cd425e8bff000e12dc024804b0a95098e01687450e861d1c5a5835d06b2302490581fa82171d143a1805301ca2bec1af83590b6204544aa80ad00ca00cc0168747169602c42d58263130e039c59a84df07960ce427240e58e861d141af83590b6204544aa802d0e8e2d2c0588021078a2e0c1cc8b6480d71d0c3a2835f06b216c408a89550312019401680b10b560d4c0aa8425130e039c0728b351542137c2eb806b00aa015c5228b1903320ddc4ff844d0f9101ae1b587450e861d1c5a580b106b20d2c5ae83c5003e2bec4ff837722c61f52032c7450e860d7c2da85b10b560d741ac835300d6034c49c8289022a05544aa8987084a039c0858b35089e462c1f491db00ca1f542ed918d029111f62ed8616889f0a243a187450b6a0d741af806b01a624e43a38b4b01622bec2f9844f17be2dfc0578bae889f) (q (ReplayFast.packedGroup 6 0xd2c1e1807b0492025c2e387d50bca0f9c1cd47d58be20d741a583c300f609243ea828b192208b4637488f8cee32da420c5ed0bc2025c2e385b50b62223a3e4c5f513b51ed637a86dc8f331d243cc87b50bf217d456e47b58e921d1c59185f715bd02e601887470e8602e42f7478d83a606c21cfc543082102de3a3874314ea1b4c5384031806202dc2f685df0f9100c61e180b70bda17941f3807b06960d7412885e90bbe025c2e38c6f0062339c1cdc28b073e001a018c8fb0f1a0f0c05b85ed0bca0f9c1cd84e100f60d2c1ae82510e8e1d0c018829d221a1ed43ee88411256254c0588a8b0c8e2c5a4a9c7490e8e1b443248a8492571d1c3a18a750da229c247dc3c3016e17b42f283e700f60d2c1ae82510bbe0e5c3dd485d81b2300a3ddc28b19d10e6e05b85ed06ba177c04b85c706b21df41e180b70bda17941f3807b06960d7412887bb07360a2c3fcc5df19d11eee1e1807b0bda0d2c1ae85e504a2177c3fc8ce88f1b02dc2f28cee8efb07ec30fc00f000d02de1e1807b0b62168c1ae834b016e17842f385eb0a12093c30f820310361f1c119877d08a232ec01881bb0faa0a2a3bec3c3016e179c2f5861f0f8e206c11985e104060d741a5807b049e168c2da84770e921e3230fc3c3016e179c2d1807b0b6217ac284835d0696093c30f81bd0f75187e04b85c70b4616d41e1807b0bce11dc30f85e110ba16c43be888f929e0fa230fc5eb0bce17843a487470e862c745908b1f0c3e33b467186d30bea2abc0dd89e490bb32cc2288ce28f8f1f1c67648538102020c47d428b8e8e0a2a3ccc7490e8e1e6240dc88f19191ebe0e591108dcf32fc4298cf4840732cc67384e719a102de1e180b70bc617741f387af09c21b9c14187c905be080c40d8c5b08a231a240dc5c7012e206c63b8cb7196618ac85f81af03a644645bb481b8786200e2288cee84070f0c1f3807b06960d7412885a30b6a11dc3a4874714de29c44df85f5190a338c315820290030d4c1a582e88f5f24ac05b475f92c2255465b428b90ba0a2c4e285f3137902de67a85b10b4614241e1807b0b6a0d741a58249016e11dc1f38031053a1d7c3e3888f12a618ac88687af10fe1f04102878508a232fa3c2c7490e8a1e123afc031053a168c2da83c300f611dc04b85c70b8a16fc3a487470e8a1d0c5358a7714fa29ec53c86490d9a31a465b8cd30366111c3d98cc9104e104440d8533096212ec35186bf19d50f9e1f3822d046e32221f3c75f18a502de1ae834b078601ec12485b10b4614242e285bf0b56176c1f3843d100202dc14e87c91006223c4a9822d03661ebc43f87c112f243dc26c83c3045a025c2e3911904322e244908ce903a626f24bcc88f0c4e08141088c4109ce30ea4a9cc5b09ce3182447cc8109ce31da401c77d078632cc63289790efd1df63a3877d12a502de40085db06ba0d2c1e1807b049200c43e689791006223c05b4979990a08b46324973872625c685c87c092d30844103496188961144655485389ce337a3e3ccb709ce334a3bec74710a61f1c3be4955888e3322447c7470f2a1b4c36c888e816f1d1c3a189550f2a02dc4ee49558da61b64576495390a62bb42fa89d68f430654338c5bd0ce21e8249cc91d0ff524de35189ec92571d1c3a190f8924f1d243a1844c923b21bc42a48f790fa1e840c848d9a14e1fb246bc7eb06e9231e0e98b8890bb1d243a3885c832f073c0cb485b8022216a30fc7490e86187c53548b58e921d1c59b86d31569223e3e389f290a71d24429488b85620402442c62b216d21d621e8873844e19ba18bc7490e8e1d1418b48618f860e4a429c9f10f8e2baa3cac7470e8602c490287950bee2be23fcc7490e8e214a145c5f50bee2982101ccb307261fe443f87c10516080a42eca85138617e452f485b82d20402429ca79138217d453b483d856a0a0a41cc22f0b2920768de81fa902f0ac4141480b816200b4404c6350e99201641e85bc90071d243a3880315722a942fa8aa690071d243a389c9139617cc4e348018bca176c3eac0970b8e16d42d8911907d11f362f385db0f93025c2e3835d06b244640fd47bda22606c23ddc5c7012e001a3dcc2df05051e664f389e90be6274a3cac7470e8648144fe478d8cee29ba018c7470e8600c23c5c7490e8e29c453785f314b9187e590864b16390f0e30f8be880630f0c01886d30da22932018c7430e8e0f0c01886d514f91e26008816901551e0643f88528eff44cc0d9477d8be627ca30fc0970b8e43322cad1130365113e42085bc87fb20e42de435f89c20e4a18bcb4513ee17e4579428b841616fc10881a318890196032838082a7171c2df838081d318b48aa409786ba025c03d834b089e093c0748c910e9216d42d58153009201445d5877d199208cc1458439225608542bc428b8f12054e1ae809700f60d2c227824f19221d243a285b50b460d4c17483170f2a054c23b83fd0bda33bc2ca82330f16025c648844f0b4616d403d83170f2a054c23b85ed00960d741a5824f07fa101c1a982e90b2a1dec6778233087a0a0c14e877f2219054e2d5835306be012c0a9807b06ba16d4068834b05d2093c3a48781080233bc119861f051615e448b896d00aa2eea3c0c35f00f60d742da80d10696464c12787490e8a1f5467782330af21e043c2ca6f0c6e29ca3c0c649123a) (ReplayFast.packedGroup 6 0x258627089609757176c2e54ba3909620da5cdc6bd0bb12e4629084b4971b133c25b4b8389a612d2544c83b0b7a20443f98a88894f129c1ba41e98bc207a2154c5bd088e21820f4c1e90552071a5bbc0d91d512d96222910096a3125c3464b4b8f860e425a4c6770bfd2d1e09d8183029e16e25a1c5cd0b952d061e187c493bb20ec4ee8836967b036475e4b3b8ede1fd259bc75304092cd61e6917e8faf1f5c1714b31839a0642595c79316392c9e1198204964312341c04b1f875e0e2a58ec44507252c66222838a962f1bd42fd4b1385be4352586c79f06812c2e29983f895fb10f48744afb845a06ca570c79307212b7e20d910095a31fac4ca4acf8b9e26c41c0851f0ace16e2560c6190c2a0b6c55cc5230e192ade2ed8ab2956b0b7c09c4ab386c6173c2e54aafa1ba0fd2553c1d322212a961088864954320ec11690b504092a7e0e69110951f0ed41c84a8d81b23a5a544c375094e0fda541c22d04092a0649e872694ff0ee41c84a7d87ea10f41d483af132929e62eb820b14f229ee0e581a294f3104c31c8381075e17fa53bc3bb1a5d29d637a86ae94e3111c87383f494db0ebc1c84a6b809a29860b4810a94bb10f48804a5b8932034a52cc4330709295e20d84bd06dd294e057805c949f08445144a4d81b23aca522c83b216a08444f8820694830a1413e4a3b876e0e42514c1d5032128760e5819093bb42d488289dc94131db43e24a038392071c11381cb13f927fe1d7843d075127f610289f9a23a06424f9c2b1039127c616f881693d343c41fa49e58fde20fc32049dd832208140e582270389275e02489d386c6001a36ec6f507fa21b436e49cb81b23a624e4c67f041a18fa49ec831112524ee2eb8384916b1bd435586350bf521fe223839121ca0fd243ec38b10ef0fd41d78413070121361b2884c90df0f34007803e90cf10841fa4865840e20ce16f883290bf0a143d04857842220ec85a82070f42211616f8844909b00648d44845850a0a02419c281104f0a140ca47e9888e0e4a019c363006503ae0be80ea8fbb24ec49e473d806245e239dc03122590e7e028839e87cb14541f2417b916a02c20a5c17b0295184e3a386128e031cfc380414782f6051a392c73b0e491c9e39d87268e471cec39146ff8e7e1bfa05fc17f017d02ee0bf80ba821b05f4086410982fa042238cc73d0e311e5e3f487968f3f20cc3cf476f8fba1dba3b3c7dd0ecd1db6413876c8ecb209c3b247cb90be1f2a411c8771045210e42b8866907f21bc426476b90de1daa28ec87f0a3920d643f88448ec721fc3b1482f90fa2192416c87d108516f641f85bc8b3720d42cd482b905e166a412c82d0b351f96415859a8a3b209428e43418fca0d024e3c74900621d0c334417986c6430a0b1c17902c505960bc8164817b05fc05e42bf830e0afa4e2c2ff231902ce0bf80b2929700c44a549c38032468a0a4c031029127060189210937f0d8c5f649bd8a4e462a098c181026126ce169919893630d8c8b340d5830e0352069c18701a505460c1815087030d8c1c040d1830e0342206c36708191a363a4868c8d171d24345437f86c60dfa1c2c363070912d61b484b4935f18b41fb43ab86ca0eaa1d3c365074d0ea61b283a8896f0da425b440986ce1022208c367082104560c2811488170d9c205440f86ce103a388c7470e211cde3a187368e1f1d1c387470d8e8e1c32385c7470e1505d60c081748e6b1d0c39a47338e861cca398c7430e611c7e3a2871e8e3b1d1438e471b8e8a1c6a1c1c1870705059e1b18166935b00c488347b790ee1eda3f3c3410b3645c43f349ab86821fa43f349a982d2028a4d0c5e508d6266600a83ac90ab011c06080748f13073c0d84479809a1e22239c5bd215a2152129c4790b4211ca126c24d068e094a4cac41b06e1263e8ed80310e921d1c30b8a9923ad26361b490cc930f42e43d14985883632524bcc671032120de41b85bc8ea31d441fc853312f212e24c1c62921e9222e00b888a92f3138485e49618a6612e61b484b892ab479c1c84953a1ca0fe249ac1cf0f9d24ce8f4838e9257479c1b848fb86ce23ea05cc0310e8e1d0c05c48fb8062172a420c1692365207600591a890070ed43fcc4bd06e51e2e1da836e8efb0d9c2e5477585360a023b9c7dd0ee90f0e413877287371af426f41bd8b6a16c41bd83e081730ad437540978b6a16c41bc83e0806302e404b85c7006206f400340b798ee32141da8c72806302e404b85c706ba0d6401885df0ef900c61cd880307860e6c1f385a30b6a01ec23b834b06ba094401880b9012e171c2e283590ff20e7c05b85f1103a1e2a3fcc3c307360f9c2d185b500f611dc1a5835d04a21fe43c28a028ff30d4c1a582e905022acc05c47cd935a01f449a47bb935601f4499439b8f9a02e605c884106ba0d2c1e1807b0bce093c2f087bb0172179c2f083c3073632141198ce2873702e442085ed0b4616d41e1807b0bce11dc3cc868119dd02e61cd87f9073600c41e1807b012e171c2e285b50b4623ec23b80b9073e02de1e1807b06ba0d2c12483e70ebe33a42ee8cf50b4616d41e1807b08ee02dc49540b9878623ec1f385a30b6a01ec23b835d069609241a980b905d21774141829d100624ac67a48038786200c65f492b925631bc3bf8cbe91f70e6c2ed8ce88fab0a743dc439b86ba))))) (q (q (q (ReplayFast.packedGroup 6 0xd741ac81f90bf21d241a98221137608a61ae835906a60d2c3e782111921023693585f30162440c2b885170bf20ebc2f880310e921ce42da85a306ba0d641a9801b0752023411481fd044217dc0e289bb0aa20be49158b9f120a014c0bf848904be1f942cd8831110629a4449871901761bd403d87230c8611d2114d26b075e00c400d83a906ca16d42d1822924ea08a4113926b075e00c400d83a9087a11ac6679211192248f462d8cee845347f4935408da4e60ebc2f9926b06ca006c01889cd075210f405891030ae2145c3a487450e7216d42d1835d06b20d4c1a5822124ee00fc04680c108ea190c6678b570f9e32445f48211147e281c4a38551063e08a416487271126225441889ab082e47ea046c35d0b6a023406852798da61c9293bd273075e49ac1b2801b00620ea42da85a3007e025493ac4750cca172a939c3af24d60d9400d8031075249d48d1800724e6172a5cfcb9f186608545cb4b9f8422085c5cf5275875e49ac00d803101e20eaa939c5b50b46199404d8474939b07840d189cd034949ae05c926aa4e308cc537526f97c6499c5c0526d8e921d145928699220149ae2f8821f19ea1bd4679875519be036460651038be602c488186cd24d302e467a5267801205e2932c5f1006247cc1d491a7051547ce018835d06b247ca881d25d075e440c931c41307024986667925f8836329a92ec625199d440e8818ccea3e70ea400791f2910f00541d4478f8f1e221c0b1525780320ea2542c031087a495c5424c6ba22231aa92dc82f106d1e7690c879ca4b3073c0d749fb856203e22fbc3af0e8e1d1418b85f70be627ea92bc251075149561438192a4a746746005251841e4672668c6910d26339c1318cd0a49f3334665924d8d2216f2573d0db0f7d27563a4874715ce27542fa8ae4a49706d43755249887a1dfa59bc62d166d491e0e78191248b44fc0d75243853a0a1413f4b37966e0fd28bdc36522f6001c4e38250a48300c41ae834b049e092c00981c6a47f338c1da8cb6a47b32443158ceea47700c43a4874306ba0d2c125824908ce19a291ccbc30dd1335e34886930172335a91bc3b50a6948d60f089208db71bd436d52338a860cea918c62b040948be01887490e861184334522d8f860e3a128c35d0696005400d82508f6b1a443da52298b6216ac25984d4a44f08dc0d744b18d2612f42585225801e0eaa911ccf324371a443498cf504c6337a90bc22f035d484690a8cf504c6337c3499210a42b1a44908d1b519e527e64fc8206a3fb00c48fe520f82d20282902c8830fc9480e3f58372a1a7434c3e251c18c922a1a66accd1097a33925ffcbff238233525ffc4bd098a2ffa900c5070759451e1ae835906a60d2c8a38bcb18a1191632285bca3ff006c0fb51fd8562468a8fdc2f101d147e68e38190a3eb0ff441a8600a3e303d40545139a2720fd28f6c44b088a2f5a5e7c35d06b20d4c1a58cbf23da2f3c62883e70e7547b65e5873b18dd2f2e119822f179547a600b89d6a3cb004c0bc4a0b8e921d0c50551e3845e42ba8efc3e9070147760f091d4951704dc0034a858d021d243a38743150a192454551d7a16a1a6441d421f997e329c1da8ce8816f0d4c1ae821f0b6216d41f087490e86249c05b91d723b2083c505ca2f0af2282a8ecc35d06b20d4c1a58c4522d20ed461d51d786ba0d641a9834b175e2e9c1da8ba0945f1a043a487431456192c51751d5801a0712145c28b0d021e62493c7490e86249c3408a5f0c92298a8dfc20f12f11b2600986c892570ed44954b7fa3ce0e3a495c92b071d2dae8df8b7f039e2daa8dfc1cd03aa31924f1c35d13c546f6168870ea373157c2a551a3803607228ccc24d049e006c13481c6a32f0cc40ba403b80760b6408a43a58a4e147c1d251938cee2e8c31f518b889608cc62d4bd397a22f4c2dc517d8dea17f262dc83b216a204448e8c5aa2f302ac051917184d603528b3c4e70725458e15881c0a2c3139c58e4b178cee2c5a8acc44507e9455607c91338a4a0452898c71911064602896c6770bf61b443284c5b98b60812895c2b1038d301625d8c04a25308b4873512389c2378625d84b499f7175c10581a7050a104c31d893b09761ac25fdccfb1bc2074c1dc8bfb036129ee1058a7aa20f10f41c94bdb88362f6a87fc369235143ee1b4919ea1f30c1413383609c0317941d44da59b4a131470050f78dea18023d7c20b0f5e068a356c6f50d59435e102820b21ae068a873c7af21cd43a624b9182a1cf068c10590aea1bb12f476450d98842106c6e350d586560a0a85fc2730d1942f641d85bd10221f0c43b4e978bc23a5a85dce2b076e3412859c44707e942c61db8d3294db0e0485c8a6ca15b139c1c8509981b23862759c49107513a660bc84749d2f078c0e24d2f87762652659c2d303f532ae14a827e9937036475f4297852e4822646c80d21b64302634c4c52181318610a805c966f2cdc40a4c5b87ea18e43294c538b7e0ea242cc75310b131361fc8c238a6612e42708b1c984312ec8604c1f87be26c260ec1b514053026168870c980b14cc25b4c03875e072c55f4877888e21da3a7c74f0f49277610889dc90ef21dc1c74bfb87221b543004bf789f612e25fac22d1626450a5f8c41b17db20ec2de88110fe62f6e1fb8bbf8a662efa5e1c4e107212efe25b84bb06e9) (ReplayFast.packedGroup 6 0x194209913880cb011c1b185b50b6201920ccc1070ab2333c41385b50b5610e40cc843d197e189437e913883331d243a1866f044e1bf45dd835d06a6088c31287470332324410a8a25082f475c102419986ba0d4c1118745144e085464841078ab2333c41385b50b56168c23781070872052e0a5875710fd052e1ae8353044617c43a485b50b62052c22284e50cfe095c1f4414b86ba0d4c11186250e8e1d1439c8bb30e0632245a98889042a1d3421f8443144e107c51241078b6a168c23785590cfa333c31288270be21d243a387450e861ce42d8805303320fa48bf83810976104c20b867f17022d4c444843f088e110c37b86c915f22bdc31b8715142e01bc036897d125202cc3bb8779243222348a6882b0e46052c083869109c614741fe46c98be216d42d883e916a618941c08413111210fc22186f7088e2f8c02383630e8a1bd42fa8ced0f92276c36481788f93189401887470e861a641fe90b924711bde3a487470e8a1ce40588af315e2107e38a86f50dee24f439144178e92223c8db8adc83331d241ae834b0f92066463b888f196e499c5eb824f089649c20ccc01d04ae251c31287470e8a0d741a984170c7218d45168b29044217d44f58199153a0e3c34e8792882f189401887490e8e1d143a18b23164a1bd434c8ced10760ff440890b90dd2138443e4257883e105c31287490e8e1d1439c835d06a619dc22280b116462c9437c86f70c761a9438b869914562a6c41d83fd0442066448e90b913ce268c58c8257063e1e542bb8b4d0fcd21fe3a4888f236e2bfa3e4c62510fe223c65b87c90896499c5eb47c98e921d1c3e4487f803a189443f8889128f111c937488980621d1c3a1910107ea1a444078ced21721ba4270838a90ff18943a487470cee11143e4d26d164515662ac8cf28cff19dc2228adc8cfb333c2ac88270be21d243a385b50b6216ac21a83e10cfa138433f8ca308362b543a68ad70cee1b4467591ab19e119fe2da85ab086a16c42f883e10f9119f641385b50b5610d42d885f107c21564667867d0cfe1f2693087c890371d243a2899c8f931d243a3874506ba0d4c56a8ad915ae24bc35285f51426251c549467f86d216c42da85f107c218943a4874706ba0d4c65c8ca308362b5456b892f10fe17d45098be513a2088c02386c9000d19f62d885b50be20f842d584d50cfa328c20d8bff15a519f666b862507fa16f485c87f3072232bc52b8c948ab3333c41385f10e921d1c3a285b50b6216ac1ae83530cfa19fc2ac843518e60f8420d8ad515ae284c2fa822113a20664360467f8cfa17c43a387450b6a16c42d1867f07c21d5435f83770172142440d87c90c6e18e458447c980621d243a387450e861ba440d8b390c762c1a33fc67d199e189441380310e8e1d0c2da85ab0cfe0d8c3aa8c81070210e43e481cb139a17fc41a83fd0d2a22224e6c67f06c619dc31b8c89139a46a48dd91a50291273664087450b56168c2a38c170a722bba3e4c20b0e8e1d140d189cd0c6e1f2457b49cd986617c43a4835d06b20d4c1a589d9213e07546288b6f001a0104021806323c119fe2da85ab086a31cc20d892e8cfb209c2f887490e8a16d42d885ab0cfa19fc3aa843507c224bc4cec6390c762bca497c7490e8a2b5431b8ad88cff19f4108835d06b20d4c1a591b5188203645f5467d999e209c33e892f0eaa18942da85a3107616f485a88110fe60814113899d08de19fc5ed8ca0933b18943a487430cde498452e492f8cfa333c31288270e921d0c497883b07fa42d485c8205044e19bc21e8cbf071602e4373492f8cfa333c31288270b6a168c237919b0cff17c42da85b1107642d410282270f2a0fa4493467d8be216d42d8867d0cfe0f823cac03106ba0d4c1138a2f0442088c8ee90fd17951b5e6698695017233b233fc75519be02e434a8cf48cfb209c3a487470e8a19f433f8af7133a2bca33fc0310e861d1c41387450d821e5436b8cbb0dd2333c33f899d0c6a24bc56b467f8e9216d42d5867f086a325420d8ad48cfb209c3a387450d821e5436b8697199e19f44ce8749125e498c56a499d904e1d1c3a286c10f2a0d741a985f5139a28644ce89da939b1b5c3a387450d820d741a98635125e284c4a3c99d13a124be3a380310e8616d42d58435111319fc3748cf48cff1d542d885a30172142233ec6250e921d1c3a2835d06a62bc450b8af70cfa19dc33f82230c6a014c56b806f00da25f4494855d05f61c644408889111a486439180bb0aee21fa36bc7490e8e1d142da85b10b56168c36586d70d9a2bb45788af70a1218d43aa843515ad1e563a1835d06a61e544ce8a1a920b1b34368892e904f0ef404683af0be216d42d5821f197e498c1b183b917120e0421c8c91197e333c01887490e8e1d142da85a30b964324318847102922fa41138447166e2c8c31b8b288c07180c66f43bd875e498c66786250e8e1d141ae835906a60d2c3f2843d077a44044069211244644143e78229104e1b023f2c0310e921d0c1d49265234e0f9e3378cee877b333c31283f484bf0f9c5f1408d84be023493585f30162440c2b883af0be21ce41ae835924ba2d5c9088c6f0fca07ec5c485f70aa20ef23f2cccf0062003c3f28a5d07511f96209879124c10ef622791350a2e17e41de8831222206c4449831f24f1097e2f9808d0be2)) (q (ReplayFast.packedGroup 6 0xa2e01883a904a20a2a391c64910111c8634986911982098c6664715889e20dc3d590db032a1aa41b946f78e921d1c58783710d321faa36bcc7b088a31da364cc3f088a30ea33fc20d06a60d7411080970b6a168c2378cef069619fc61f8c7b0422282c92082b1049519fe8db820d06a60d7411080970b6a168c2378cef0cfe08a4517467f841a0d4c1ae8221012e16d42d1846f0e921d141148c910bef28b45158635166d10fe00d81c6841b08341d8c097199d08362e88cef19d2175c92f820c86df025c930420d8cee02c42da80970b5645742e885d50bae188c01887490e8e1d0c39c85b103fe2c3c4ef82c70bf22b541f0820d16aa087c58185130aaa0dbc67886ff0dd221ec84b8aff0af61104418436f858e1c84366919305f20974898421f994616c42d584bb09aa0dbc13187f319e21b342de420d8e921d1c58785b10b561bd410186990d46135441b826321b60dbc65242038e921d1c58786a3160507fe3a487470e8a2c444f085f5162907664978a12837f0dc43f986250b7902de1ae8359001e47fa04bc0970cfe10fc05b85c10b6216ac1ae83530442175c2ea85d1033613542da85b119de329c6798ce9245e12f41f0821f13a905ee5d18640812f324433f85c1012e48bc21f885c812f19fc21f85c100621d243a18097196e189c33582272476482c65d8695215e17043a48743006210fc65b866b234a170c10a920d174d025e05c843f0b821d243a1803102f619ac31380b70dae076433f85b10b4614243e3883721b606fc51a8635143e025c2e785cd1942446c67540978e8e28dc3a48a3519c6025c2f98a14837f1d242da85b1042218dc62385d70ba20f84650923f15d505ee0ec867f016e17043a485b50b6216ac91d920b03fe05ec27382110c6e312c2eb85d50ba20f8426a910b0406487c572417b83fe168c2d880b70b8248ec905850903b219fc3a485b50b56085410886370c762c1c0bd8bb7189610b42ea85d107c2329426a910b19ce0ed4571417b83b207fc31b87490b4616c405b85c12476482c28486270cfe00c43a1869502f60ff40df90b9041a441c334420d887e170c906875883ff170491d920b044e19fc3138cf50d2a42ba0ecc43f016e170401887490e860764106866b0c4e07fa106c0b90e8a16c42d185090f8e28e20ffc74503b21d1c521802d0cfe02dc2e085b10b46089c91d920b0a1228e436890af0d26128c1588cf1146609fc2e985cd0baa2e6a0ecc43f016e170401887490e8e1d143a185b50b6216ac0ff82290bae17542e88c9f07c213546718cd515d219ac1068b33165e0ec41db892124760b0c0f081a910c627bc50681d883ff170c2e080310e921d0c2f881ff0d9219a4335843d247617dc5cf804b0dee10b403a894f24551bde2f885b50b620f8437b821123b11bde01680310e8e1d143a18af70bea276c0da86eb0dee2aa22fbc5c1247617c433f80b70b6a16c42d585d70baa13541f085f70c4e1c522fbc5f1246a17da38ac02d00621d1c3a2874315ee2ba448285f52216492c4ed46c98cfe10fc05b87450b6a16c42d58211188e175c2ea8ca109aa0f84675923f097a2ba20ffc5f1087e02dc2e080310e921d143a185b50b621c543358a870dae07fc108883b188e20fc2eb86c90c7a0f8484e881a8e2b170c2e0923b0d922e7c0258715037e001a38ac7450e8e1d245a2802d00621d0c3758abb0def1b4c1088c4a8d9317c43a487450b6a16c42eb83e115e648d418b467f816e337a33ec02d0e921d148e08a728ab320fc31f451d875e187221fcc91016e02e467a851d189e337c34a8623106e20ec88290b5045220cc21f451d99be1d243a385b10b56175c2ea85d1194e13546798ce9097a19dc37a8b2c887f08a4103439f81621b3451e41bd801243ea05bc5c3037a0e7c02590cd016d0e7e1cf85c1037a16d42d5843b081a013c05b439f8b820d2c2e181bd073e0d4c17483590bae174c3ba437d809610b420641bd837a17043a485b50032004400b923b0e7906f628e843f0a3a170c1be86bd037914762e1835306960a048fb82e886fb170c2d885ab09be06f60038407096d02de2e085c300620d741ac83530696271c1cf89c3037a093c174828105060df4078843f0a3a02dc2e6829a816f0d741a585c1138e093c28e85c1138e170c003804b016e33ba28ec5c1138e16d42d885d1033a0f840218921124e33ba21fc35906a6105e2eb839b8ba60a6a1bec5b10b560d641a984b50d7a137c2eb829a837b17041a583530b860e7c1748283050216c42d5800101ee103425a837d0735041e33b86230c8616d42d585a307da11bc08381bd088a1a0420b915d0bae261443f441798ee1d243a3874506ba0d4c1108c3b042228fc20b8a3c837b190c1f681070b6a168c23786770be2188c34b87490e8e1d141ae8353164a2c8c35186990d4a2c6c41d8a9b037a24743cc89a3033a089c11085d914160df431d8afe883f098c26c4199904e17c43a48743199e189433e8559020e066465f841f0cde089c21f841300ca32445f48447071e1fdc3fd882d216a081453c8228887f189421f8be909c7111c89c443f8e8600c43a486690cde089c3128747048a3244637843f0d2233d48d586eb09c20a7486488c700d510fe1ae835906a60d2c87389352221107e65f81990cfa333c31288270be216d42d1843d08e2) (ReplayFast.packedGroup 6 0x173c21a85cd0c4a0d641a59169194631cc108836f020d08362da80970b56173c21a85d10b9a0d641a9829b0419076635286a31609041e3a687490e8e1d145138a2514461a6432491008163041c2ea85d30162311c0ec8ca08163087c33b80b0843f041c2ea85d3188a076464f40b1805a0d741ac81070baa16d404b85ab0ba610d44ba81fd0e92168c1a9834b0162098c20d842122d231cc5d0821110aa11d412787950af1076608385d50b6a025c2d585d3086a106c3a3874503b21b0c1428cef0c4a00b40e581930f4a20fc10f8263041618fa0ecc02d020e17540e584bb03b2311c6448211157a43020ecc1070ba617544ba84bb083616d404b85ab086a0764131c02d06ba0d640fe80970e9216d42d1834b14462e7c42a8475049e13943408a6483b316d404b85ab020e174c21a841b0e9a1894324818b955e4302083cce9005a062c0ce85b5012e16ac8ae819b0bae33cc0838ca10836083412885f303b109463a38745162a18dc512410799e600b40c5819d0b6a025c2d5915d0bae170c2d1835d06b20d4c1a58677020e47cc23a8015041a106c21090c3174108363a487470e8a2c4458786a51529062e679802d06ba0d640fc818b0d22482c67a418b805a025c31285b50b46062c6238c49188a041c8f9843d08ea170c1ae835906a60d2c8808421172a011c4f1418b831608341088c88841b00b40e58625106e44140c5835d06b207e41019255173e07f400685d9041a041c600420d805a025c2da85a31d3247ca101c2111915062e3128837220a2874016c0970e921d1c6778623041a19fc128867704c618e4016861d188a331420d8c9f0ba63394668844f0f56494a016c25104c633bc0c5802d0c9619dc101867f0c460b1c20d8317193e174c6728cd118b6321218bc5cf24bd0b1e1d7825104c618e4677818b0cee080c33f820d012e188c3a38745187e33142e785cd1932332c39087570b7a113c3f987ab06e6065425e86a719822ca41ca84b484c733bc0c5802d04a2192c33b82030cfe025c3a387450b6a168c131828b1602299c4f08b1508ea0e5404f82c71612269c368850f0aee0c843808871111a1c92145c0970b6a16ac1bc843484c71d243a3861d19de087c128c18b040619fc1c3809700621d243a387450e8616d42d18b45164a27dc23a82c700f6005413186cb0dd20e5430e8af3062e145c662870110f2201c145825116210a2e240841b077d098e2da80970b461d143a4818b04062c9423a867f041a16ac13185d3086a49845884263802a01ec04b87490e8a0d741a9825116220a2c13180530842089461f8217147d0a2e3a287470e922d1401680970bb2481c30e86d1072a2ce2131c01500f61d143a489f70e8e2d1401685cf04c60f341ca8b3908921b4462581d51709098e2e78015062e1102128c0970b6a16ac21c843506f2014c2e783170891062e101867f041a33bc04b87490e8e16d42d58251086a0ec40c585d90c3a0a2c058826306de2c3c57f8395160e1b4467a426380621d243a387430b6216ac3748263072a13545918aff1636106c3518ca285170ebc31b862319e6329c9118715189d062e677818b0cee1734674418b816217342da80970b56094421a820d19de188c3a4874719d2329c9308c4f161e277c0c585f906e109462e98cf319de083433f82030b9e174c1288ce9012e188c3a485b50b46486c627883b106e247441689a30516003c00d801516d611d44f3428b844e00c43a487470b6216ac0e28c6f039e27d48be86a319ea107c4f642518b9e33bc10fc67719d1080e33f8cef006210f41d8844b043e173c12882030cee1c8c5ef8379110d080e128821f0ba6173c1d8843d0cfe0834018828b002a0ea41bc837b079a18ec0bc851319ca2ebc21082028a271d244ba81790a262e7c2108a228c771d244ef863b12ea26ea145c251043e174c2e78cef0762112c21e867f041a1d243a38bc717be2f94145837b079a1cf45b04251843e173c67783b108961a0421e867f041a170401887490e8a0d741a5802d0cfa192412889f707520de41e68b11084211248bd8513008e093a289cb9703aa2d72224cbdf088305e45d7421f99de025c3a487450b6a16ac21a84410e9a087c3248b10888316d42d58cef0762112c33f85c30b62168c1ae835906a60d2c20d842117a643b45d0421f99de16d404b85ab086a1c8c106821f0bb21a0421e867f0c4600c43a489df14ca09441d483af189e16d404b85ab086a1d243a38b0f01620d741a9818b06e2088463982f98422288a0c5c2c70d2e1fbc3f9883f0b7a18fc36682f903162a5435e8b030aaa144c38c91d30dfd087e2da80970b5610d41d8867f041a33bc31187490e8e17c42e6861d07aa0ebc34d87230b6a025c2d5843508821124311835d06b20d4c1a5821f22d2312420d86f6843f16d404b85ab086a188c3a4821f0eea277c4f6841b0eb1087e05885b5012e16ac21a87490e8e329c20d8b0f0dee087a3bac74906ba0d4c3ba8b030c76088451847758e921d1c39c85550eb2106c5878203058e144c5aa916e8eb3328c101869f0d5218ec3d0469b8d0210f401887490e8e1d14016867d0c9209445a289f716220eb420d83ef186e328c5b98b3f039a48a462b8b2f0d3627746394757812e326433f8cef0c4616c42d584bb09aa0dcc13187f3249d1cf60ea893713e9))) (q (q (ReplayFast.packedGroup 6 0x322201cc35306ba088408381a9005a066466780310e921d1c2da85ab06b201ec0bf81b70c2e185401c81f7003a0f7c21a8855012a2e7c500890b0e9a288c12d864b09160b0c07680bc82ff041c0168199044e05fc674802d0e7632fa0bfc10703520d741a5824b029600c43a48743087a19a42e4817f043e467c400417f805a0664674814b0b56168c87d88010a9605fa10fc02d033216ac2d1854519d205fe1a9835d0442041c0d48ccf005a00c43a487470e8a1ce42da85ab06b2185c30a803903ee252c1ef843510aa02545cf890b128628843a68a0f144a289c511817f08fe099428d82c90ade154418a82f10fcd00e601680310e921d1c1ae83590c2e185401c81f6833706a41ae834b04921d243a2819b14de29cc31b821e841b333c8f6875f17c5039608381a906ba0d2c12485b50b4611c40168199199e321490e80e50f0a09420dac04d029600b401887490e8e16d42d886170c2a07d44e983e2820f06d43a38749006200b412f8617039616d42d1810708e210f40a58ccf18de32448ed898f0c5a313c0bc86fd041906d6016874900621d1c12f86150c2e16d42d1810708e2052c66785b106ba0d641a9834b051631443bd81b5008e07d48ca428b805a476c4c78179173d097e083802d033231942da85a308de11c40a58031048a27ca083c107036d09466718c8506ba0d2c5ef824f046609420dbc02d033233a2083c10718dd06d6016874900621d1c30a83af0c2e072c1ae8359185e07dc10883df036e315a083c02d0e9200c43a386170e86476c083866f138e089c12281b50c423244114835306ba0884667825f0e921d142fb425f999e052c0188a031876111c5e3410786a60d748ed8221005a1d2401887470c2e052c66786251922041c12f86c904223074505425f820e1d7c667802d0e9200c43a38615075e2a648ed898f192218941a9835d0442185c0e5814b0b6a16ac65b8b81188e2f8c22182110322280c3d187a5036a1d8c85a8029040a081c056817904b20c4411c91f108721c0c3e58a1f0e9a289444886d10e51041e016874900621d1c8ed8c91199e18941a9835d0442185c0e5874504be311c1088a2b145a064431a810684bf333c6488625005a476c3a387490062185c0e5825f0ff61e941458c3b04220642145c02d0e9200c43a3861504c70ebc1c7425f86a60d7411090b5045228bc102425789c20a7403542518e921d14539821f966e18d4537414b802e00640a5419b9796097a0a5c02d00620d74008834b049205240019174816f05444bf409d809a26a204bcacd02362602016c097199e17043a48743006200b433582270cd210f404b85b50b56324404e841322ba052a04ecc910b821d0c0188749005a19a421e866b044e027405b814b84522cda05bc09d192218b42e0874300621d24016866b044e025c1ae835906a60d2c3e7822924c208142e987bf19e644148ce8c0c813b324404e80b70bae17542e8819b06de18b42e0874300621d240168669087a19ac11386430e8e1ce459b83f50e9a082c406881510961d4c10482ed062a2d5c6748cf31392052c2b88727112a26ac37c819d84a22c3a0cdc0970b8616ac2d191a90a9502762e087490e8600c4016866b0cd2025c2da85a3234e0274238414b8e921d1429b40b78dfa02da094c84b101902de2e087490e8600c4016866b044e19a421e8c911776085459b40b18c4a440204ac35d06b20d4c1a5842108362e82016c095005a182c058814b012e02dc0cd916b0b86324400385b50b4611d402680990252333a0a5c0b1005a16c404a860b0b6a175c1f581e106ba0d2c125803907c206748b58031075a052c8f8827e8297025401685b10c1616d405885d707d6025c0ce81e107c217541ae834b0496072c9118cef0c462fa48a38ccf0896291c63540b7816200b42d880950c1616d42eb83eb0072066c14585ab06a602da058c095005a182c14585ab06ba0d641a981fd007208840588b9f016f01e48c88150816316c42da8095005a182c05b83e1012e168c237835306ba08841ac81fd00720074145814b10aa46440588cc91912165c937414b8b6216d404a802d0c1602dc1f085d3012e168c237835306ba08841ac81f903fa0a2c1d780310e8e1d0c0a58a0b036a1bac0a585b50b4611bc1a9835d04421d243a38263043e33146658ccd0cee1bd451e421f88422ebc5da8257174d052e2da85a308de3324671814b19d5080e0a8807883b308440dbc41b157d02de04b834b06a600b404a860b06b20d740fe83cd044207e48b5828b075e072c01880b710aa093c4f940b786960d4c1ae8359173e333c65386fd157e1f3a058c5b50b460d741a58475049e282a04ac3b1005a072c04b85b50b56168c1ae8353069602c42e785cd0ba210d411081d9012a000452880b700ea11bc5cf8a0b036e092a0ecc35306ba08843a3874519d6311c6508c890836084451381d91449025605885d106a60d7411085b5012e16ac2e784350b9a189401681cb0062087c20d8263075210f404a8c49040608360c8810787ea204c3d44095883617441a9835d044216d404b85ab0b9e10d431281070b6a025c2d184750b56173c21a874d0ba20d4c1ae8221173e011c106864b0c6e452404a807484c71d343a487450b6a168c23784e509061b2417c86d6843f02c42e8835306ba08842da80970b56) (ReplayFast.packedGroup 6 0x6040c2895111c601fc49f43bd871e1f0c42343b18a3e0e7e2c4818e86f7106c1fa4379a14e42e41c886d503610dbe02380c110aa0d86039830b861605421aec6e318110d66291870e86a7176c5a1434b8a0212d219cc2db0c250c7e2c5832f0dca1cca18bc62704090c5629882dd02290be617c805700b6242217cc96700b223aa17ac27901a90bb629885250dd90b1e290852f01fd0a2e32d868c84bf006490042578b1a04c2128c21518c2282410242298a621c4210fc5610ace12da106c07700e609c4069402d805a43e20ffc02d159d06fe0168b46836f00b419c415f805a057a0d6c02d230906760169188833700b48c74199805a0f220c7c02d0b7105260168360817325c41c740b7882610f420640b58f3e1f4a032c4730ca900e63a7819480631fcc434402d80720d9c01680310e921d1c1ae835300ca02d467480b919ea48542e5862f19de08a41108677073d02d601680310e921d1c3a186170c2a072c1d780b5197e02dc0a48cf524161ba4375825718dd052603286950d22180a05bc0b5192232fc016874900621d1c30a83af0c2e072c0d6898f0f4631bc85c90a70332052205ac02d0e9200c43a38615075e185c0e580650e8a488c90880b50d7e1b046278ca709760a14046cadb06e501966488627005a00c43a48747011a32fc22785bd0f5644d43e1806519d2185c30a81cb075e0e3c21e814918de476c05b41498e921d0c0d7822f044e0f9a032c19b011a32fc648862707fa20d42de87c3107620fc01c802d06ba0d641a9834b036e06fc1d7818f0f9e01940a4867719de18bc4e38199887a0e3a0a4c5ff14f618fa032c35d06b20d4c1a5818f0f9e17c40468c910c4e0664679844f033606dc0df83af07fa20d440288430ea600b467d819d0bfe072c0d1822300ca2fa4102822704660524677419d86ba0d641a9834b031e1f3c0db819b005a17c40468c910c4e066467981bf070a12ec2da85b107d22014421803900621d243a186770c6a33bc358862f050a19ac0d281e12475063e0db819b005a3244313819919e6113c3d581bf070a12ec1d783fd106a2014421835d06a606241088221031e22d4934418f8e921d140ce8a23144e17d4352818e837f00b41c041b783363244313844f0ea600e401887490e86104c2168bbb042a08148c9822722ee33ba0cdcc910c4e023422787ab035a066c67441ad805a00c43a487470b6a16c430b861503960f8c0fa80b68337329c0468cbf1922189c0cc8cf307fa20d42de87f30b6a16c42f883e1076a00e41b3802d00621d243a285cb0c5e33bc33b85fb15e61a8c1b940b7989e08a40c8408d9922189c01680310e921d1c3a2808d19d2185405a83af194e16f43f98373097602dc35f8cf2816f02d465384c5181902366488627007202343178cef016e066467986f519ea482c4d68c6f053a20e20cccc910c4e00b43a38745236a1b04627822910bd02de01c808d0c5e33bc33b8c910c4e02da0a5c463082102360468038816f20ec1fe891d106a17ec1d787e5150a118c4d1823317d1023601688fa8073052c01c85b50b56023421a80b519d2104c66786250e921d0c64880b70452113c88091930ea610f467788730409052e2da85ab011a10d401c922313821d5467a869519bd02de66780390b6a16ac0468439082618940189211109a06dc880408d8072023466786fd109a30ac2d585a30a96036c19d8cde811b1d241ae8359016e329c0cd808d029631bc0d68ce90332313c0fc81cf157e07fc31b89de835b333c3128039005a00c43a4874706ba0d6430b861507aa07dc9088ad08297066c04680b7194e202c6678625029600c40d6837121b606fc41b81c70d9a0aec67a41bf989e066c04680b7194e072c1148abe835b00e4908819b011a02dc65381bf199d066e05b8ca7029600c43a487470e8a16d42d8835d06a62c54587819d033618dc1d781ad041a0fac11081e12255083601680310e921d1c30b91db03962afc62741ad83360ebc3a28747162a1d245878637033a02dc653880b16ae00e4667802d00620d741ac8c6f041a33a430b83d5039626cc0fb8b89152e48444ca82f50fda1fcc3b190a70c8a00a4015826509160b043f1831f063606b2106cc6f075e329c0cc8c4f039e2afa0cccccf0c4a00e49088ab0816f00e401687910b560d4c0cc820b192208545dd884d016d06de615843d01b6270c66f41998072066490880b519d2333c31287490e8620dc425863f0cee33bc2de844f10261d4c648820510ea0fd20ccc039016a00b43c887490e8a0d741ac835303fa06644ef89e10c6e08844db408d805a00c43a48747075e023430a8ce8833b1d243a3819c836b15fc1908828833700e401680310e921d1c30a8ad7077a33a20cccce917120754627417f87fa20d45a441078966151a072c07f00fa2cda04ac1d3035d00e6016819919d2025401c8107035200b401887490e8e16ac2d1835d0696185c30a81b503960ebc2a580e5044e092c65f81af0f661f0c1c884e1235612e437340e5812a00e42da802d0e9200c43a386150b62185c0fa83e30e86039421e866f0c622aca072cccf012a00e4016874900621d1c30a83af192218b42da85b10c2e07d41f1814b197e0e3c3fd881107ea05e437e4095820e06a4667802d0e921d0c2da85a306ba0d2c23882490cde0394106819b179e)) (q (ReplayFast.packedGroup 6 0x1754224460b8c161032307c6910d5918363488a748bef18948c5437b8c4a0dea2f8c55d0e05166e2ea87948af30f6c3bc457780961dea145c267051515be006856e8a9f17442bc454d842a0c5a20fc5d1083d14be31683f48807003c20142c1802e0b020dac3290369146629487e28a2b006439444898bda15da23fc5df0dcd0f961e4864a84530b74114435d8a460d7217ac49f05e900ee297803a86f3175c1c041e9802e07a21a0c3790c010ce61dd83728643124c068431d85fa0a6a179c54f0b3a1532161c91d0f610b062f582bb03910a8615a827e84c3099c124425b84b60b0a112ce6d1d12111473b410382060a843e8878283b717142df84270702123c20641b58b0a1cd20aec51b05921e1a0adc04b081d056631591e28257140425c412589fa12e2091c4670eed0426179871481d7134c25b40bf8b6e16b41b38363086902ce2258233166d025e04b8181030604f46134097816604ac04b40b3812e06040c180b30242256a059c127012f06040c18125133e02cc564809706420c74091865f14a9025e0c1812512ee06044cf85b706b602cc564868d01d6025c17d855d0c8606144a680bf1596146c1648b59030e248c0bb8109024615fc3938893112a20c44d5847f04b22b143308a54821316dc1ad868d030e248c0c0899f02ee197c32e8a55158a09642be847f0fcd03ae1a885ad0e3d02ce0c28125129a02fc5658b59030625dc0c389230302267c0bb83510b5a02cc38f80968167099428d82c905f602cc0ae815b0682023c910885e81670bec2ae848b04ca146c16487e70b36056453480b3028603aa05fcb59024a06144a6818312ee061c4918181133e16cc1ab817706a216b441280bf058a0af416089cf15462a4430788231592048c245857f02121c743868339012e1b2c561855d0a3206d2084c185129a060c4bb8181133e05dc34b86bb0d6a2b1c04b85570a2a17da05fc12510c620941308185129a060c4bb8187124606044cf85b306ae05dc1a885ad06b60d048c09213011e488424488830f6e2b0c08489cf003e0f9456386b30e3a1c4404b85f10c1a076c5648189091618dc05f8a1100a60892084c12510c62094130810890c706044cf818306420c640918823154520960c1812512ee06044cf83510b5a0bcc17d8a91104a025a084c185129a060c4bb8187124606044cf85b302ee0d048c092211106122456183390d662b1c28a80e702111226910808f0a321222359c6970d66025c2ae871884c3061c491826104ca273c3078ac8904b1ad438e48238b4a0d2437087328cbf16dc1ad865f0d1912260108489021a050c05f4125823e06040c1812512bd13a6412882309d1217e05981430211183e2db835b0c1e460a42ec017038d20e606b80db1d5d20ce2b28150905720ac75a84bf1f050c2e2b2830a905712f42608ea890530b941404827841e064240dced71017035c79648098b8e00248cf4807876a2b82400c2d50fcb14ac08a47e385ae1aec38847d38c4e25a23e7c3ab091e0eb201cc5bb00711f26207848d08211f1e2b084388f3f20d43d1479b879a48923ccc62b0b791e5614a86c68f1f150c25c478585020b2c141477b885a102a242c59f0b420eb424283a688930c8c0d3844924110ec6246821f09720ec425b4779899626c23bbc62f082108661b182188eeb1774559475f907624744d147598b6e16b421a8757830e060c0394755853a03f23a6c18703020d6c1a480a70146004c125474981f203f400c85088e8f00440514745875e072c30d47438b6e16b4559843a8e7b07349228b308e7744fc0c84739876e073455f4729830206143cd47258e0a1b02391c003229d1c864d7862d21dd1c563c781468e070bec38c47018b9a1c1430d46ff81ae2e4a37ec187030a072c00f804516b51be61dd83b516e91bde16982cb038d041e26283bb0dea0dcc34c86008153157c2c08106814f029c00080a882ab01340b48841027215940aa46e787aa003c1d446e584fe0bf414146d788a2442236ac62922b11b36132848b05851b261b4836506ce162423885af0a111af629085088d63002c08046a78d4e0a0c19381750d4b13ec35246a7865a03d40ba86a58b0e12e20a9c42d02a51a8e2e2869b8392071c13f8283064a09a4169829302910876293851f0755086e10d821d02911a663f988468d1f013c231840c8d031a3c75991828cff18bc233840c856f005c15b81c88cfb17840e3464b83c200342e885e11d2e06943a08645838e0cac165802c8c77175c0d246398ac61c7a31ac71f0d8d184e197873284db19a4339826d2305182e2eb893b081e0e0429385830abe123c0c744838b02120a301c6770c7d17e62c691968bef481438c418b883a062a2fac56b02a917ce2b481548bb3069c16981a28b7307c40d145b583e206922d8c1e10b45091600985e7048a07222d5c567031d168e0d183050349165e28380fe8af3078c0d1457780360eb22b8c2fd034d15be3a081e10b7e071a2a8c0350229151e37586f10a6f148c38845178b1e1cd2289c3b706e1143e00681e7038113962f691a289ab160c2c484b8890714840db448188960fe2097c301025e0542239c32308930b34221c26f05fe0522220c4c506e5107e0f185e10c350fae1ca84708793061c0c2800d07910f9e0c0818513f50f260f0803c84bf17a412f43bf830e) (q (ReplayFast.packedGroup 6 0x146414a853709690d6638783590fa51956228865495e7071c13481c88e371c6c31c84d10e3d2bc6292852b09692af684d8abd127f148c49f4aef8a4a0402576c5212129035613a80d495d717448e74ae986560c941414ae5801603e2571c36723ed2b86005803c91031c643ebc7d711012b7e2eb81a295bb07b40d1427184e2068a56dc0f502791b9e18385f289a3134425b469b89520ff2165c2cb0dcd0ade2e380030d35090e12182b6833709fc14082cd033527ce4f98204820f074c083447384fe0a040d28473034d2b662e783d70c312b5e0e6914095ab005c07c4ad3925e12da568c2ab0381285e7ec8a171e492a163598a84959f15841fd854a959b0a341534acb856a1bc2564c34b0a020ad41508ac78d622b1640080fc95870a8c00b8aaf04fd2afe2138894957b0acc2f586f095772aec7d98fb709823af255dcabb21ba3b0a55dc4c5097e3f52557c2a505aa03e2554c13915470cb41414a9d8026070254dc56902a12a6600b916288930a5413f844905012a5e25a85d309052a560f185d103490a2e0f185e10a9e0a2c0e14a9380e6124c048820c952300642798a87822a03e21d8c5c50762103a542c51f073d120e241917e94fb10741fb4483870a120c25b4a7b8b06063a2d5d17f0702147c2d54a79885a0e0253acfef046e3e8a539c22d04663f4a4eac4bd13a929a610b8194930307344c04a67845e44dc4854a658baa174480b42518c4e094250dc3ed14350f2600683c88db71a4436d4a3d8ba228f2392c5cd0e4928c62e68a3087a3177c1e848238c5e208a3cac5df0f291e1e2f4878687cf005c1f34a5d818200240204a5b86ce00540994a5786ca43b252ac43b081529460e791f8948f11848d746458ba21912521c061008128fe0fa81a4947b000c32249a386ce47324ccc463133124e64d18939071d28e61da8b18924f0a14493467d83c619f251bc1a5034e077c10d4a358c3609dc3464a338c5e453a322c5e10c8928c638286be945f413c31690029437286c7af4a2d8a720fe2515c22d1d01289e89a910c944b4034315907294474054510c62b2109287e80a8a1d8c5a41aa50dc6291e9128661198208932b0a144ca86c4942f14e47e74a15a02a1a548114a119ec61a547a84a0f88460dc2490c921032128362c587348a2f145c3744923850a248a2d8c56904190f261e485b094171c143624a09845e435a2d8c5b123ba07843a081c7034a099c19586f70291191674b81e3034a19140d14a078dee00b214cc299034d280e36386bf05ae0d624fdc3af074d27de31290e28e7f0a1c306415d8e7e05724fac5bf0a0e1bba4f9d14b0c7d27be31189a293db084410242c38c460b0a4f5cc8d06f527562628ed4904318944ea47978f2e20824f3c46908b6063a4f1c7f3102629f24f0c629089643d24efc6290b7925f634c897c8287085c2118143139a0dd22acc55906e9277606080728e77073c117873a93ab189c4ea45178dde0cbc28b49db84f209dc02049d985a21c424a9c44712a61fa2161c67705852756311900893a33ddc2e68f7a939f08544d349cd9676017a4e4c21723910d7e21e835e938f108c10b805e93830854865473b8e7649624ddc217233926764ce883690d320bc43449a9897e26a24d6c4bf097a36a24d5c4230df526a625e8eda848b0a7412249a78c4e081a4cfc1fb0341267686d86fa92ef0edc4bb49238e26248a4cac6f30c01263e108919c930b03040384981850a064a4bfc5c10b7e09b24bec1cf169125de5bf851292eb073c92a4969807e300c01e4921924218fa4b3c3b70881257e3d5925492b716742d4846e8ab315643f74653876e24ca161c653058649624a8c6230c4e3ff24a6c2b30ddd252e03880750ad605424a3c583237100c601886ae928701c452d8076927f0b5c388493d8c522caa49bc7eb067124d60c1818700e121fe1da887e920b0c1c1828905069e0c1c18280d300e124be28f84de92530acc0e149278396064a491c1950c82248641f87a4921718ac227490986661baa482c077093201c2373c323029110a621486e691f70c8c47d48e38b7e238a47dc32509c923ae180815091c713ac10e84b4918f18941db8ad08f93104473c862b1c991046314862d1ca50e7e20887c9073d22d62ce859f09bd22562d485af09bd224e00690fe912339c437a8e6c911b12d444684b8911f188c2de488d8abe137a444c3830c39221e199873491071354238487f876e343a43ec2b104fd181e30386ee90f70acc13f4879845e49621b0c36100e921d616f828090e70edc1b943d180320f4427983aa90e3036471048698de61aba359c55f0ace103a1f8c41b07e11ab635986ad1d05218e31683f890bf036471246b3897a1aca418ce6f098a3862412d0991cd5208e0258457085210323f3c4ef09691f8e1da837323ce42b21d8c3b108211f4e29484b48fa3157c0c747b7889e0a7489a81b08f2b003c1ea83aa8f0f141c26ec0190755136e26e85a709b51e0e3128bda8ef7106c544477981b2386a3afc6250e53106c46b4727876a480a046c1cf076a023238ecbc309691c0e108911f0fa5097e230825e8dcf10bc0c746b3898a3872356c4bd097e388a153c2a704fd19863138a028cbf18b4894417d8c461d7a0aec17d02b91976311919282ff188c0bf464b8c4a316a31bc62515bd06fe02481be8893) (ReplayFast.packedGroup 6 0x18b428a8533030e060c116838d0e4226bc209805900f22e92390c80f102a429c1cdc75317e90e36299844707f2046c4074121824204de1ad834907ce09240228be70b4a0d240c08ac90e6616dc28a88830c5a0da41f385330b660d5c0c381830b5a061409b813905be0e3407e917322320a741cd8721088e44ec11687cd18da2da45cc86d111ca1eec21b8b830e191c8662c86658cca450a1cdc62d030e254c62c8ba516ea08b4057891a871b18b428a8181030616dc0c284e112a631648a1822d0f821f1485381b310260a744d78ae5082601641068ba4826f16941a4818115921ccc2db8515110618b429985ad030a0004024813701f60a0427084b3050a0e6c21b838d0e9a10944b688e512a62dd21c6c5330b66061c2db8185075e0f8c1f0803d03ea18440e5866f0e420fe4407880d217244141c6819318710e6e1ab8351124a24ec1cd8384924b16dc3e34067830e060c49a806700e51d360c381850e990be60c3818305f225ec492805514250e361c68bd916322f8237cc35706a20d6c1a491570df22ff21c6c7210719264622387e921ca0fca4abc5e11565245e0c38185007a00fc0e583af00d5195e32b86148fbb06040c287dc91cb061c0c08059015e166202cc1870302245c02c88e500b623cc041890691cb061c0c0818311d2020c47240598302060c02c807f00ae255a48bc90d00ae245a486c1870306243402d88ec92db0d5c1a8835b06922d6c5d283b7174125265bc8949195125762d28181030616b4525854512b3013409d404587ce011237cc62d12a502ce05986f9192525264a48cc28387078c2f081c2840b18b410249498b6616942db8387077211c41f48424808b01141a8835b165a2c6c11147dd856a03e23acc0d7181d1d5e5fc80d7183102ce37c8c9d07722dc2022c04500020d441ad80b314951d561168c868e431c846548b2919691c862238451198d199e5418665a1522bea059d0ff044501164c885b30b4a061c0c0818501660114008810b0e8e199433380f901f60ad42848369165d098e1139248823706040c290b9214e0e4c0d984e10ea9011608d8b3302362f640228c5d045a082c0c0818304c62ad4100426382362f640228c5d045a2644654834904c2061c0c081850f8242e48538afb035e0a740e5826316f203f42708391004a008c46f4263830e0614570411b86a20d6c4a48991069209842d285b708e2011408d820b04c614cc39082df024206040c1813884c706040c1813b02432f0406b8bbc823718b410581870306046c2238c59150608b43e2881304c623a43ab8121135d1d5e1a8835b1291098e3168a830f8a204c11684470302060c03f895902420fdc20980570eae2e92090c5330302060c090813b1831046e316820b0302060c08d891704c603a459b82df045a047c3ac4263922e06140c087dd0416104c3ab805717322e94541822d0f8242e48538262922f06040c1896d00fa257208dc20b030e06040c1835106b6245c47c88ed045a046c4a4c4130eae088a08dc181030603a416f811b0eb304e46074045932216942db8471069209841ab81870302060c1a8835b030a31e46288c75179a111c3ac88e10dfa01cc209862509c629c41fa83af09c2203c85380fd053a06c40e58025008a2db23acc18106a20d6c0c287dd0446061c0c1818500e6104c31284e3075e00845b6874d801600fa37ec35106b6088a131c1af04c61bf2059c5a50b6e2644237874d06b60d24125820b030e060c1a8818504461d6403983630826001c59c80b3195231746638bd908a208dc3158a831292245c3e090b9071e002c0108b7881672c445ea80b319692ce61ad8349049616942db846f06ae061c1a8818518f2321c6288c75179a18a4594823709c6002c4a4891700422db24c8c99114952cce5fe80d71835292e2d283510b5a0d24599499186a20d6c42682229223292c488807f13212cce174854b012d23d647a8bf2965f08841a8835b0b96088c2eb8758965b16942d6854496570d5c1a8835b069208cc11b8c50964f18ac5934b29888a112c5ea4b25a1a6081243ac875040d2c8e1169246961f11441c94747830e06043a343a38b4a16dc1d185e308ed264e5de80d917b910960c3818108490c5e1b38b0e817f119c125406780ce02fc88c831691eb035c6094317844223d4033836b017e082c20985b30b5a0c5c4c984b70972137c003829501ee09fa58dc0970b6616940c083510b6e0d2458d499386d61d642d983510692150c174828105060a5400380f711190c5e4c980071646006418b80d916c62c945fc87c50fe6144a18bcc5f17ba2dec656822d0a262b9c18b4b2586ae0d441ad8349177a456c3138a8296470d5c1a8835b069231f406c915693270dac3ac81870302264c23387469327061c0c0835b0692092c08548f580ce02fc8e146f98df22df41db8cb0884b264c2128913010623d2212c18703021092110c35106b6088258dc1bf05d12c465888be117922c561178445166d2c4622380b3166e08b46334969830e061400589688b2f00642cb4a3f8ba228fa587c00902652c2619482e8960f159c26c4b05a2662b52581c28d04fd23ae57981c906620522138c56911d507b62eb81ed04e20112580c3b523d52bfe20e90e095470c9c5514af98c76110c0d349298bd624a257bc5eb05662bca29bc35910f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31741168027248e2de466183df0e990156029805900b6011400f809705be061c2db85ad06b60d2421b83e7049202cc05a8055087a03a405f8c7918ba2de40738c3c817f107405f40e9830e31c462a8b71186a039e1168026817f0d6c1ab81f7030e02fc6168b67186208b40578914817f0d5c0c3835106b60d2405f8c5116da07340578900817f083c07440b586b60d5c0fb85ad0b6e014c21b804516be2f145e48bcd17b22f4410781cd083a26da059c05b00b202cc5e28bcd17b22f44107841d12d102ce0c2818100b6002c07d835b06920f9c12485ad0b6e014c21b80450b4a015423883950e9901661f380b300b6011400f80970b66061c0c081830b6e16b41ad8349030a01640058ae50e9a00f40fa80fb15da0f8413d8515034e457403c80b500f6092402a8bb8816b25744c940598302060c00f80b50276016205ac05b008a007c04b835703020d6c0c2800101f209ec0d381a10ba207ea059c05b008a007c04b8181030606142eb81a704f603e4000813b1495019e3168447045a450c08d87c080b7007c04b83510692016c02882e880b7007c04b81810692060c1a8813b05d100ce0e681d31885007e0c3818106b60d241f38033003e0044027810b017e028a00fc01f0066150c02ccc2701ae302a00fc01f19b606140c084e101f6006407e82b5197a139c06c8c06804f02bc1078906803f0f9c00f80e68043083c01c401f830a060400f829d15ca2e1c1f38033030a16cc2d28181003e0a743a48ae501fa141c07c82a106b60d2412480010042264c0c383510b6e009c63a8ba5045a02bc033891307c60fa42ee805b0eea2454202822300b1019e0c3835b069209240c288df000200841ab83af00ce009405981fb11fd009e1f38033030a16cc2d28181003e0a743a48ae501fa141c07c82a106b60d2412480010042264c0138393072210f422883af00ce0ee409b80b319c1009e14e81850b6616940c0874900660d6c1a483e704920a8407e850715ca03e400080210d96061c3ff9135016a02bc01383af00ce0ee40598c83045a06bc01288de816b2eb406c8b8e804f1fec3b887f70ec2061c0c180af004e00a416281ab010a021c474857d063204640b180b5053d007e1f380330302061400f82b505421f742cb8ae50242264a09bc5b706b618bc2f1840d0cda1d0c8c1412186b60d241248001004216cc1a885b702420f8c1f485dd0eea016c31784050446098c02a8b2b176104861ad8349049204dc0338221070204841fd85e304c62cac3aa8c6684c7061c0c0891084430d5c1a8841682430d9c2e583ff070102ce2ee85cf00b60e02033c00100420d9c03380b30746101409085ca826f061c0c0891f149201f44cd412186ae0d443f085d10535019e1a8835b084a02cc4b685dd00b6088c02a405b87fe1d0a010c3670b66061c0c185b70782083449a806707c608841fd83ff033e2f4421285cb0bba02ca00fc35b06920f9c124803306ce16cc2d281870302060c2db81850e92007c02583c100e6001c88c806707f6006407b8c7118aa2f445b883e3077e08b421280211235007e37e81850b6616940c0874906b60d241f3824900660d9c0c38183003e2f245cc812107f6101c003911901ee2da405788ef121e016c496412186ce0f9c0c3818100aa1004003911901ee2da409b80af10a624c200fc1850b6616940c0874906b60d241f3824900660d9c00f8ae3000e1004203812117ba036c5e0412180aa2eb406d8b9280ab061c0c0818300b216640908a0100aa25aa090c07d0102269200fc35b06920f9c1248033030e06040c18019001603dc00f8bcd173a2db409b80af10a623bc487893100b60fec496401f830e04845ea8b8b16be007c10a890e803f061410a89450042007c0354137830e060c4b7891b00aa2812090c1870302060c116896f132e246c502807f00aa1dfc5d240338b4a16b4019854481cf317c06c8bee813703645d6403387ce06040c28515006632a462e809b002203ec07c84e1053a04dc0268b32813706041f38515006632a462e8c79008a16dc1ad8349030a220c1248bd90136138425980e701f20a7457d87b30f860e441d7874d17b232a45bc8949147626c464b40e7808a145401985b711060d6c1a483e70492317463c8bd9045a026c25984e1195214cc0c38183030a0004005893516f22ea437c80af11be23a4073891881372f640c085b7030a03ec000800b126a2de45d487c711c900ce28a804507ce14cc1ab818703020d442db835b069206140198c7518a2026c4418249179a111c09083f31322203c27090b9214e03f407d838f053a002c0d88b6d004600944704121830e060c209805900f22e7204dc34906ae0d441f3835b18a2145463a8181030a004407d80f909c20a7409b804d11e900ce090801106d2001c28a8033024201343ab4033813606040c28121002203e414e80fb0966138431685150a66061c09b8047122e00cc57e80a6806716dc2d6822703661ecc3d887c3216a0e441d780330a9a25b209bc011030e060408582630145026e1f3812100220da41c6809b026e1d1a04dc09b000d0e361f381810022061c0508137809a1d645f741218c5a14540c0804507ce14cc0c381830b6e0d6c1a481851106092409b8121071a3164607844712a6138407d8001001624d45b48b99015e23b408c88f8871b) (ReplayFast.packedGroup 6 0x8f641388170b2608f421b827e8e63035c76a471181ae3d422c9c3330e2217ac39b858b0b26222a388c82b0666209c39a8a0d0e62167c159894d0a9e32ac38848679c32035c716485381ae3b3a415c333104e05dc4e2802d04fa0acc398482785462c0a3e7c28d005907ae2d7916c81a307ac068479d8b0e1e742a482f3009e027c2b0840c890318a4240479d8b0e465a0a5c04f0295198e2f484fd075b12e425a83ad0f9e160c2af821d0231163e2f483ad0de2163c19486630e69059627e888c817702ec3ce8164903f005c0e047198e32207c263419985fa06623f0c583091a0462296c52d0e191f762c481be8fa3173c3ca8c1f0f2211fc28f85670b120b3c08c418b8ba2062c8af41498646069c0d282cd029103462f091d5001a0d8c1ef8167008212644a7808b00c603423e6c23b03811f1e1a1834f04911eee21182150c811dfe223838e8ee312dc25a853b09da04622fac543085a109c215805109960464180858d0f1d0c060a0813b060217d205ccb2708a202e2289c4230a2507ee1348249068a07ea3b0c6910dea47d23acc22f246110fe2f6843e8eaf0f0c04347558eaa0ed4858475594ee3d023a7ca3b23ce144a3a6c42311ad1d2e25c84b50a6612ec4fb47498e2a16f23a3c4470ea11d0e8e381928e2b1f0c3f983910dff13846f083728dfb189420d899c8df3106c27146df888a106c49546cd888a48b44ef40b78f861fcc1c780b706e11ade1da83bb1ad918263b190b9077218241c741b78a8606dc25c40e98a0203a41a546a3818a01ca082c4ff020919fe92d86ae8c8b16f41dc8b4a836f17042a18051036d182e1da8955135518260408028820b041425c45b7896a14ec09045b3897206de0db84b68b5b0be43538ac88b570ac427245a585021e14016459980162b8a017c49d005e034a2b9c00100ed154e1a1834f049d14c68c682670686093a068c26b01a111d62c18474890b0ccc3994469868e1cca1abc4090b820e12076c6cd01da0d5a189c46907c50596189816488d311a4242451586b636bc10a8f168993159c24a811885bb14c416e870c89831b7c2c5873286af122c1ab44838906084410b8dd0890736f410a8f7088e739145398fa6889308dc1178e588887072457986f7050610de17e83250211086e2f08017056217340af821b0b9507de3148217084219dc49041c5803617b40e2843f0c762b7c19581f68853132c08c44258b82171456044178c5e10b409b4405888a08bc89d44018d2a1e4c85643ff836642a410241ab89a606aa1fdc16901f10fce2c6850887cf084459b43e18a4e2e421e8c48d00e90efe10a8d9c876320ac7bf8f95098a3aba1d1c4c9028d0e7e20d869311ad0e5e06d8e9a872b27547f584c11d9d0e364d48ff086b7085c1088db086af099405e43518b0612121a4c5ed09121f3c2c181188307160c2af84cb0306046408e8b20816703ec080852b01650be65648501107a04d425c42f7841e065216dc5df0032270c19d84ff07a2160c15b87cf0a7a04620f3c1e503ce0422167c48d07ae0e02165c589070212340df42b7896a251c25c41278b9e0e04218812684f7147c28442638c4e18948074235a00a1d7c7f541ff83fe12d200fc01f08e5088600f84488437007c15b41ff803e120a0fbc01f140d06fe00f85aa836f007c54241ad803e0e7a0d5c01f152d068600f83b08333007c165418f803e2be20c6c01f11d5062e00f8a3c830f007c51b4185803e19120c1c01f13cd060600f842882ef007c10d415f803e1a8a0a4c01f088504de00f860a805b007c0164127803e07fa091c01f036d048600f815e823b007c0d6411b803e066208cc01f031d042600f8148820b006400f85bf075a160c3e784b511c61f42074c5bf002e0aec0e386ef0c120b6c35b85290e21039e1e38427081a0e040008c5281cb013c09140bf8b76062a05ac0fb01670b3c08a409b803e0f3427f83a7075616fc04d917f0676087c24684cb14f5026e2df83970701025e40986d48107013c33f4067841e1d3c413405b8e96203202cc41d135d015e88f8a8280730b7c01c40558c4624e2022c62510cd00ce2098378804f07340c94025889618a4516401f80b6007c2d985a5030216dc01281bf149500961f3802517322e3c0138ba50a2a026a013c02500b62ea45ce801f012e0b7c0338b8b004e1bfa012c05b003e009452580278302060c4ac402580b60164022801f012e0b7c1ab818103060d6c1a48185016602d40128b5f178a2f341f3820f0c5a09240fb8bc9040e07343df89b91312258c4a089b5220a15cc093855304560374084818c804b02d402c805b008a007c1ab8187030205dc0c1835106b60d240c283e7049207dc0128b4f18a22db461881cd015e240c47388db11e223fc47e855305ee04742b98255046a1c540b18105161900961ad805906ae02d41f381f706920924059805500b6011400f809705be061c0c28027185a2d9c033822d015e30e447f88df004a00cc1e58912804f18b40c381810306083c10387c50f7e1db4882802716d208b4483898b12ca015c0724027841e16940c381810b6e0614057802714a628a447988dd11fa020c1168413121a318c012847107960be205ac05500b20d5c0c3835b030a002c3a6803d07be0f9c0fc40b380aa016402d8045030e0d6c1a48c7917b230f41f3820f0492)) (q (ReplayFast.packedGroup 6 0x245436a439b902a27ca187c88f08a248b210ec5ed096a087425c426da26a0e6a0d0c0510a86068212fc62f0bca118400c925704be0c3c8d08503093609b4302877c84db1794340846904d9295634982211d25294e3988f2a9497035c7824a0d88462832524c62f06ce2d0a523c217042237523bbc62720290c3e23085e50c5e19b4187877709091b0629f86c0947b09b424287330cda0d1c8744a379dc628d606b8f36946734c406b8d209463036c6cd4a2d81b6036474e4a199fd60364767439781b20e5a4e6c9cd06e1284e06c8ea2941b44f42a645ff83a617fa4b4c9251b1a085c71c477788c218bc4b48585148e00043bb44878562121a425c62f156d03b6116809480bb1f143df876d10960174076863e8eb308bc8558758924707740ef810882bf0ac40af460f8c1e248c518487586ea472c3f78285216a21d2434c869106d282e21891908e6f45fc58383808157013c04180e508ce158423c80ab02e21522359c4e70fd1019631480648b6f1a4439b44d58b82135423786b30b6e12da359c6b30a4e046210ec01b0439246e41b844f220a44d448d4a098a7e14ec21484b484530ad41144987934a261c53f49f5853a47e22cbcaf1111908a62cb822913e9281e25d91ea93ff12dc2e6828106060b424f2c3b5123e0dca15fc1cf13fe247c135c7ff0dfd022e0008043007a022c13582be8db71894860841b13c9195e2e0865683cb079436d4a05802a43ea373c4b705021b9c09f4a01836e191a4b9c45112e619824bcc2110c4e25e2432c20f10c927fe89a87ab12351b8e00b82b113d91b0e0ca828510f90d6600986f685a312d413f86c305a21b8c1ac49f38fea1e0a4f6c5bf121902ae00880aa886f0b4c21b455185b215422bec03515c9058e2be8162805b0b5401649e785aa04524efc2cd05a609fa4eac36724190af610a82bc938310844e049d18d66149c4e2c4650231270e0e99216936f071c0e481cb044e26da4dec42d010526e65a08086936f05f44ff817e886710cc1bf49b5842208124d8c14f086926a60e9922692bf28d430a48ed91da257c72148ed94ea08b41198fb48d8314ec08c44c98d821b1c29491bc88fb0064548810086830ee40e9883506810fae342847c86ef16241f5434984ce09ac4a5431389920ddc4de8015062508762af821d06911e2e1da88ed0f1526960ea81928627168418942bd8c4e27ca081c2bd020526264c4827e8dbb1a4436e499b8c5243aa1cac3b50729265e31290f293270acc55e492180022a4a1d1c2fb074523ae31389ec8f77189c3dd43f18c4a0fc21a4c01b06911f861738aa88a6f209c29b418f8bae063a3e6ca6513a1024e2c880928f6b002c47547358d261cd236dc0130f9919863158a188c8f0d9c51946398b062b3a307c5cd141511ae235892086070c0c31c457b8ac21f82264c5270991090e2f382428a2318ac50444878422198218dc6910f6a183437a917d0c1e1b6c30084870aaa0c6c2888393106e191c2bd8a808b171bbc2c586ea9323242c3a98b26931704240bb81ef15bd26260058011096a1a9c562497b802e0ac407f42cf8bbe0b3a4b7c523023125b610b8b3089bb179426e4925842224924b5c5890b1619ca128c42304a125a62c4858b0cd113c62c4811909e211ba4afc95f1cc52596290849d0231258e29280f892bf08bc724495d8c5a2c9222ec0a308da11724acc4bd1601254e29580fe929b07342aec20f07950efe10883be874717c42ae83a288bb117408c4949a2261e224a3c325005925167578eff03aa348238cc5550e31250647c85410231180e311860292730f7410c852b007d24d640a8753101a44143138aa4836b0ad441e8501036a24c2221c87b056617ac221493184fe12e425a86ed0de2177428c458f80320d9415a883d0bd2163c2e5492d851e0a4c0844925842a362a22fc45f08aa04642948770854f0a3c1534921802a380248fc7f50f561fb4853891b8362490c0c9485992ce471492a469b845a4344541468d802e06121e5d21721521d62167c3cb059d00ce1d78032872b0e3c49990b90d3508161198b2710b227ba05ec2110409023e04780bc81270d941b3809308e10e361ca838d2025127e6e982111b7d09e624f82792306176c3464919802e0ac4486491782420e02435c2870c1a073c4af886a922b203c85c8b1c88b7116c00a83c7074d244e213811892230ed422046ed85061bbc37685e30369243e29f8bf6921b110c13f49078a7e16842ce84b90b122952073c45501cd240e311912c92031bbc375832914191bde57981c90dee10da13bc355157217142e0842504ee186a47fc4ff003223f605984b491f312e425b88f589ee23ce267811891e31a4492d860c861701cc185807491df346406b8d2a8d8b16fc36247dd911e114443046b98b7e1bbc35c827e8dff0ed437f8a8e8757116420642cf8b9e0eac1d482cf0b9e1f7204dc00f013523b6891839091d713bc08880fe91d34494216804b11cf170420644178096105a472c01102f1238e07f83150ddd23862b3811891bf168c111466584fe0a0416f829d0cc923762c0854a8df3189437c40cf8212033c038405588a2015246dc3b5215905464a180d30b520542441c85b01f213d408a435f88f20d7c42d482b821205dc0f781a28e6f1cd4843423d856208f239ac6952125164e82086932071) (ReplayFast.packedGroup 6 0x24f205fc445017d2b1614782a504fd272e3148a7a88c31f0c4098c4c80cb163c2f08f4908c23c942ee8f630bba28442ed8a1b13963cd4032896d1e99272e2ef8f4688c3163c2ee8f630b1e1784792858f08c23d242ed85df1e8e286c79a8f5f1396134c43680649427134c4e54065845e111453385bd00ca1f0c36c8b1c88c33d242c785db1436177c2ee8461142216f43e18f471ea2284c8b08f5e88c33c6c79f85db0bbe1182560c6950f26458255ec26d089d02fe05f84bb13952ade1078158956b2764107829d09e60562554cf5d0d223d6a552cf330d223cc2542ca851e792a761db8a72952f21b47b1470d8e1a302416b827e95271f0c40988768c97111432547278e4e3d62548c96110c51d1628087448eff1d4c1cd47278f2216f43e183691e8e0ed4393877f0976181c25a84e114fd2a366dc90c71c691a760ea87a9108e1a744d24a858d223cea520c90b216e1eac16f8a410325163e48c858e94f711142de90f50f86308a53bc3b50c5a29ce1c789330ff612ec4088b0b096d1bae31686ea8dd32abc14d458f92da163a2c2c5850dd11c963148724877b11141de8b48920310c41c047f992c21fa23dcc753134d1e1e3498f608c0f38dc5398d3a8963240414143898b7a1fcc88b87f921ea0e24258458f8f723d42283c2b50a0e1e1c303858e94e7431c6dd4879907a0ad448040998132141c15a86b90b1d183e108860e873f12f41cf47b98f7215be280856e90d311144954725842221e485491148db72a6c25b460f8836189430784bb0db6472c38982850e49118631286eb08c11ee67928f6312da3c6c3dc886914e63d444368f490c4a0ff42278947214e1eac5018a7514ee1e2453d4a819d3e49547a14a7b889e1eac1b18f411d423d5453d87471c6129ee8638db524a23cb253bc29d123529d66998d3712ea344a539c7b91e3621a42e983630b96188446e8a110e3e3d2a434c5cf1ea22acc7528621035621b47b08287089e251c3d58d3b24aa0f7c60f81cb097621a430d48dd89a62e0c075843311b9299614e84f28597003c3cd83cd05960ea24fac9f509e529660e691be93c7447488a49cb896e12d429984e113350ce619c8b828f733cfc4b687b8932b10744f1496d81b23a9249cc41d0df5246e13f8283110f0bf41748345053521b63488f608f733d2478d8f510f4e1bac79a47a78c5a3cd23c8c41d17d91c7e0e7891a87e3204c1f846eb883624d410886ea88c33ca4797841b0daa118440684e121b6308425a46eb90ea30141fb45f993963c7a0ecc1cf076a07622c5c41b0a57073c48f86fa89e709fc01cc283050a00e2190c7b9216d03fe07c85f901fd057e00b815e858317ac375858b110e0b02114c44f106e480c3d5882d097626540c941ed925a0a0204cc5070452163a031c00b0bae0f3459a87910e6e13cc49c852b0e3e018c0f680fb01320c8218dc1930f461e9c88290b9106a21b4421831a859f006416749598ce225b2166c4e712b107e616681f88d331fe434c90f6928f07341fe8837214e441446cc1b12486009a3a2c5eb06960aec25c87450de11f7e2e887de8f9f209c158887d03820a0a264c5d5052a32ac140830309911e7e3f589668e8b16148dc456f897212d43e78ac88a9f005c33e41e1a1ee1e7c0c941c183c200342b789470381070e0e189470a9d1a062f0891889ef42e485383910e8a06c2275cb090dd50ce627e84f709d6174c26984330d02046204ac33911b2025234ec69d0c01280e27f83ad80320eb24f9c8b52371253e1588caa8dbb139c36e44d5846e01521eec4cd09a90f661ee83d88a0708b42a644438a0610220dac1b50971079e006844282f32a3478c408b802605e40f281e7129e042454e82d50115055e0ab888a91c312344704225844a27cc836844720ad27ce228844b208d25be2c0896e82db05b405149d9841e1d624e2c4ef02311ff61dc87fd0129245e15985eb002e243248ac20f0d35214e4298f2692273cfc479c0d71dd1239e06b8ed28f9f1a948dc46e98dd227643784771a1aa1f3a2c3c01909fe0e9c19d83c70b0e23cc25a470f84162b7a35fc8eb223a293a073c3c70d7e039a26ac7710a7e12da185c305068e0ba20d6c04b099e13540d685170616127424988e7070106b626584cf097206b42bb81210d7f17041c044d58a8606dc25c89170aed0dfe1bf8385091e135222cc45913891a3e2ce859f09b1115e29d8b8c881f18bc206840f08ae1b0226ec0190166161c19d445f88be1a3a05ac0b5020111d626e8475067510a62b384288c6b0c24387834d05ae18d2184c6c506121afa04ec011013923d625c84b50a8210a2052c01101491c7e00783a68a2f132c360414b8296117e2e2899886130c2438f4305860a088a22ac5e908be145a180c42d00a20c02021c00b0085102628f88f28743417c33b905886af13ac27b842b08120e842e08356881313ac22a88f50d8212da1abc4f709d610ac1ab83c707010d5e27b84eb085623d436083568743039c3608408873b012c00383a1073a0df42e08a788ac708545238dc08867174c501856301d509be08c879704de173c1f4426f899e10ca101c34f04de080a3cbc4cf14b11df6108869a8d030f1c8bf460d85ae2ae21ecc3d9023110ae21589128757013c1d546058f2e051a281c3d9070111a63488837105e183425d81fe88c3))) (q (q (ReplayFast.packedGroup 6 0x3d6256dc54300a216ca4f9cb530672097c7fa903f1f761cfc81e433996460ce47c7833920ea0ce473e84ff043a0ce416d8fcf20de403c39fc62b14f5185e34890768abf0064571452d8a5a185a0fdd18d03f62b7a293cadb0505137e25c89f309690f1e11083c689032c2c74a44758f661f14288441195e2137a19cc339044202d41f683c789fe006425a888d112a149c23a83a6820b1a4478840b5820a006427f809b097202d40ff43398b5a120472084811d2a1204591833909fe2e0c73486eb1cb10ce6208833907da2c2c41d8947102213fc00c833b096a14cc25d855f16ae15041fc873f087a0e9c1f08119078e0f3c6844b578d4e13745b34b0b8d223a4a240cb5706722c8c5b48b0b067614cc7ce84811ef92c2e5b4833b0a662dac0e78a7b1616407a5b5cb6921164064240c72109012da63168629203d2d9e27f80190b2e03ea5b1d0210d22408a5b0c2330d7d0ce65a98338964b08cc44249e185be2c9219cc5ad075a2d8c4f08b5f06723eea4f0c3ed09fe0064501833b096a179429984bb16b22d8426e89e096c30cec5b1854116c12d8e27f874a89bb13fc25a833b2372026c26e4b61940617945ac84ff096a0cec2af8533003243d421e83a707c204641e38fba8e7f1cfc87a4b5f9fc6161e3488fe483070a1400f40b58306132c2c380b493c320dc87a90db087a0e9c1d783731c8627847da447589fe11d222ac25f08a926de00d89b6840709d410143098b7e0c2226ec4ff09b910ce269843286930d3c1a447878f0e3d423b8c77105010e1621383848603150c18046578bb6195a189c52706251bb637684b886a316041a845078bbe141a2b7c2f90add0e761b2839c8b6f1b2c2db4b5d86d2001a1bbc48f06ed039e21380e6886f09a421b40938926024a097c565025d2d6e15a88e296b318a47f04b5787da0b6a5a3c62d21b22d1a5aac2e712592d4e2f6891892831a447cf48f9928214f447c4b4f89fe0872268c53d09a11216212866d090a19a21d6c4ff0bbe0eb25a6c0c101392d2e878852e969324b413f47ad8f5a485a5a3c93507ed2cb606b8f0693eb083c4fa8b2c968b035c7734b4181ae3b6259fd0050ade403259dc7251d9d2cc60268b309673073c8df4b37888a12aa59ac0d91a3912ae1fe90f5217212ac1c94b2f895212bc87049d181b23b8246cc11f00bd1186316844508c2274238ac715039a236243ac875180a2cba0a2c1450e312cce3138b2d94ca1eac5964b3186c64312597c62d14fa203440a9105165b1d4c4324b2ba1be14ba3c9c36322311ace35986950f252ca606c8ed0817b448405e4a73888a18a45394715876e1c52592c62d04112c8e2f28a02964318943a5841b09c229c258ed02f0d2240c2585cb0b09012c4e24884708e4f1c9c58947018bba1c02485c90b0c5609b258dc2110ef92c6606b8ef4962718b45764b118d2a1a4c7484b0ba2a2489a25fc4bf097a3bea475c97111d52b261088ac8960f00644ea437d88a221841be45ff841e1df21e9c3b90bfd048e1e9812296070edc05b437d8f8a1ecc1be4afd81ae3aba57cc7d5216d2bb63d987c517e92996313844e93a31f143d9822f1626429246cc7a90f6623623b1c2171b3d009e013802a8403083c10040278ec61e8c0134201845a08023bec66714ca2a82100c2a1107a0a1416f8195223a0802281d01d0a06382a1bec62b17e9076e313877c82b7188c2274153845e18ac888411d83b616fc0a9842d06fa04740ad41db809616fc0a9912506fa076c4e84ae181ae3bfa3d6c7ad105a2d22567cdff202221dc7404ac9839a0f2a54fc62b045e2a7a546c00f13a92a06142866493c718ac4f14a7b839e1df24f1c20f13c6065253ac5ad2001286e00589d493f7189c3a64983841e47e246ec0d71da121de1078b2280d7073c1dc8987248601aa417c96d105d21b622289828f6f1edc141482f86363d42393c81310c517e679085e71ea50eee18d85f882f305e418dc56f1ec6163c18d83bb1e4a179c2f68f490e4e27ec032886d1e8e3d7c46e84451e7e11a61da8a7287773d242c7831b0e4e0eec2348f451e46179c53d8f5c8e4f2a3450d446987760c6c4fd8f1b00ca163c7a4883710760ff4882882f216a204485c87271e7e237453a8a8108d23c942f3887688d30ff485c883b102220dc4178469237e2b2243bc3b910ee1d847ad4a7580ca237478d89fb0b1e29d47a44a8d8bce3c9253ac1d50b7e07fc25d8a7508d221945644a759d3e3d0c14388f0924f089c303c87d124e2a621ddc31b0b1e17b4792431b9e3627ec03283bb0c0e23747b18c2518523d1c752831b1ec1181e79f83bb13f63c6c7a4858b1e8d0eee78d80650b1e3d242f28a1b0776237404d8a97106e251c8828a7487773cfc2c783bb003a003c2f28f5f1e92286c2e3833b09fe14cc25a82b7074e12ec8dc83af06e61a943f687ef225e429c408829d221a29f430343bb8b1e17947af8f1b13f63d241dd8d3a93f701947ac487787721b3239fc43d13f6480a234c5bf0b8e11a40ff887709762a3456790c71b361cfc6db4acf9c261cfc71944698b7e34dc69c8d13050e11a2564c5bf182a30447998f271e623a6c143831b1e3a179c50d846886370a1c0e7886b22460c6a279c2b109e529de3168837220a293a4bec44514ed21d6316820f083a21d21ddc3bb12fa34ba49ec4e70d2a) (ReplayFast.packedGroup 6 0x3b420f2c1e502110f6e2d7870707b6257a324c5a90b5e13622a4c3b5076e35d2226c54914be298c324844c8a93089c226864f0c9a2bd2232c549009e168423291788a0f190c0fe850300323e2a04cc507013116ae2f682b10b562ba48cc4479801a27521d3c3a708f1115e27c864b024d0e16291830881d7174c26980eb1706115c1c2853f138910461db84108d73106c4bb43f1888a0fc44474551815e1d5a280c5dd0c31101613687270ffe1fe20fec1fd1f390df61db874883fb07f47be4313899a1f9a0fec31303fa140c2808f6d06fa258420245018626140c28089190bc23e144be8f9a851f207418d41fd8626111428183870d7207f414782b10e7e1ed415886e5050600441f682e915460c941cc8ad11116154427d80a712b6152c25b84bb13d507f628181fd062511861db8a7283fb07f4147c4611ed907f6008855312320ac443e85e105061b9448d828f05d20d1c19281fd15a11e561ba8393082610f42054793a20e102a189c3131f1d1cfe0b482b1158621f414186e503ca2d5414d43138a061e4c39f83128a3f0ac4445828309c2147a39fc1a10a86246439f47938a060f1c189421384262c323c5c4e1140d1cfe25c84e106f91c2648c801705620684353888b158603e4373c4ef022904ce008836902651ae62808f8486fb0df47b646638d2a3e8215ec691057914062808f9c8af712642bd809c8c970f5c20445e9802643ea280c5011ef9143e2708b1e811706ac1b1887d05621b9414d834506aa143c045824e8a3f0b7c4b945018a06147c2b78500880b1114431880f214e10143ea90a08a03140c2f48fa11426111431589410ea10aee2f580170576140447145e98a3e3e3a2b2c4e111150df61be8e408aa70ac40b4885b15862c1229ac22f0c95086e3498f9e83d317840f480170562086c29a81c915e6154c127829b05ce09f229ac01303d20ac40b4915510b50c762ee8879054220f438487050639147e281838706260fb40288adb0a86087427e84b7097203ac19d84cf0bea102c2c48477024212440da84248a2f11448b3437f80960dfa27ec1a112310cee7c7833b09fa140e75c80d91f2d13fe3f18eb689fb188456d831288bf140415a86b886770cec22f8f8e88b311647c6445f879e117a26ec04f21990f76317804b104616cc1ee86c086730ed419c44d58b7a1f0c3f9878a86730ce4403442781ca020c29f84270856145c3f3445f862618bc56d8f9688b7036c7a4445981b23ab222ac3b90a690cee1e7833a882302dc2de440785420ad40088169155e220a1e7c0d91d710e9e8b8809c86773e3c1898f6d074e3e2c2a184b909c212dc25d83c7079e0cec7cc8e3f06fa3dda19dc411080e3e047bc833b151d101e1be840688232c0471d44079c723dbc1da84d4879f01442a184b909c212dc0db837f01d617d4373840b05be10f42c4839308861fec3ff90b90b5a42d489a83cf1f3238fc4b98f76879f0ff424089410a0626a46a043c786d246ea10ec543096e12e428f8051099e17d410e43a79f0e3e347c88f93074e38f41e38f7f0dae1ffc1368f74878f38f422882370ffa34f41d6c0510f250e9e7c883171a7a3dd40e983b90f590dfe21681ad06fe23a21a8c5ef0b950cee3e18aec8673448c90143139e360b6e06b8eb8857b0d041fe421d88b2102a0dac5010369054e0a98f1482e3036c417414b883a2a220a1c0d91d81048e107899081f7083c10340b38cee0af204dc0470ac215944ee40198032005427f84b50136118c22f812306260e9a04dc019013603ec04d84ff096a12e400c80150671026e27f84b9096a12ec05980190136295c10e91b91e9205c45b382211dfa3e3c6fd81432065048e27f8019002a118c0a5812308bd02ce00c801509fe0fb425c84b501660b6c19cc4dd06a246e216dc0b301f60062059c0b309fe0fb416d8019002a198c04d821d06720c6a10ec019024b0d948dd40b389fe12d425d84b90a660fb416d80b30032268408b84dd237205c45b48b670442438c06b8ee51d522cec77340fb82d223fa059c01914ae02cc5a784ff07da12d425d84b90a66268407d8aff1b9d02ce1f684ff024a02cc1d684dc816713fc00c8015067612d41a891b902d202ca092c3ed0032005433184ff01361e540928a050671049627f84b90a66006452b809b043a04921d6c019096a116c26588f8874b09dc30d89df02110d5e2628afe867312e426484de82cb035c766415381ae3a9a092cfa3168e3d9207dcb591f9d02d610a81588033054c05a835713e6049427f8019075a0cec07d84b5099214ec2084125816a0d5c0a985e909fa049425a82210a7611541d2816482470e9c29f812282fb05f481e40b5816a0f1c0a9c15306720d5e1ab80e714120cea0a9c1531c82054c19c83cf1cb2097c7478ac91a22286c27f8d990f2a083c39d8e8a879f054c5a98e4682a7054c19c873f04be3e744f984ff00320cec07d84b516ba3df457884070c56199436083a7079e20024f9d2330d4d1cfe0a98b531ed9054e1d6833924660ce412f8a0313e61cfc0a985bb14f6242e06b8f0882a70ce412f8a0313e6054c485908a82a727cc19c825f039e21dc0a98b071c1927ce4f98b530672097c7f084ff00320cec25a84bb16ba27542038dcf074e083c1d78b2715ce0dca501c3391406068479a8b0b81ae3b7a39fcf5f0e7e)) (q (ReplayFast.packedGroup 6 0x81468342099c9a04d61f7813483cf12d428c86ec826b0a8c006839503ce246409a81a109c2208423482b105060b7c83a87e90fee1fec88290b5124e0822234c23311d62c3a0f3c00d072a04d427081e7203d04d61588283097204d444541e785461144006839509fa208434081e71fea403c234901883cf0a8c58787f7220a0e5400682b105060b9c43e82850dca1a0427e808b130e284c0f38606872b003435382a3090e0e5428f84f28a2f1a443a34395890e003415181a90a2e1a0448c82b1072a0a0c37282e9064a181c3d5856504d62cb42fc4565968a3ce228bc6a70a3d13ce1ad903f1116138415886e505061a0427987a30f5642e413587e920d913ce8a98606890f003435385650546121c5a08f2e890f2c3c3fb91050562181c14186e522a50a8e1f78486807300e413f41b985560a8c0dc83eb021112ae02489051051121e006801920be00641b48681056221f414186e5050a0b7c2558607064a0ba482c8487103a26946b844ab8f4a42d43309002890f400c6fb8233004222121adc6a706b5120e00c8a748867237479443bd801a0e56045870886b7022c158888b15861b9c56a41e981b23c4a006c3ef03d20034158835b1c9d00360f4800d077a10cc00b82b1210a24342f0828321020b7c1ca86d6886707a480a43bd902e07a42d58ff8872b25c433041e987de245c0f4800d077e0e541e1862314890e5648b839501b23c3a1cac4510c560e5424186950d0242320f4c9170b561d8c0f48951148907a62d58b28804b27c4592400d801a009481c408987de40da012c479001b0094044800d03d1079e4e2829a81a342f4802400d87de00347278211144613ca006c1e7144603440068a4f05621b8c85e8a1506b721f401cc2c10505003651180d1001a2b8c1ad82b11436291c1de8a15007221f21dec44f0ea6035c5318ed486b73d3479589f71e950b06142870283d30fbc0448e8701120b040f48a7320290b06012808906b61a0448b8a73142a0b021adcf4d1e561efc69842c181ae193a102c3b903aa0ef2044c3ef0111064e3168efc8113022401282a903ce03440c9835b1042113c3a980d913e629320c9c0d1001a081421985eb05662bdc0e489ed038e093c16081cb064a1bcc13e82850a32064c8bf87a3075e20d43008e8a886708141e18432840b079c102435b8d2a145a102c00d13aa0034571848701a212ac34a80db06b63ccc7ae82051ead12ae22787ab01b60d6c3614487801a2b8c47f43c38d2a3a52044c3ef01110efe06c8ede8113245c04441578d264082044c0250112055c1df87c91d1a25cc73d43bf877e26a424383c31af1121e223864b09550f0e3df9072877f4074806845114050aa606c8e2682af20840ab89a11042394c5608e4c82af055c2f082a9002e121a154c8210d2a139c15485bd0f8629020abc8210d2a139c0ab82a910c241b43048d7682af1a5427382a90802355c1dc9006811300941df8e950ce2036476e8f0d10c21e64119845109c20f0c0ab80888ce31cfc50a87bf1b0d145e39f8a1508a226d484643bf877e1a54219c6230ce2005c4ea89690d850efe01285170b9e10cc06c869508020ebc53c8433089e1eac2f080170562071c0e583bf0321145e06c8695086616f43e185171a4a3c1c3048ed88c9712bc39f4025804a2d4c739402587de009223cc0d91dd1048e06c8dac804b16ac82a89170b5600942f0876312a2400c82f80170f69009648b85ab205611e42d5905512a21d8c2de88132006417c8278123004a37dc8f48f4688f316ac23c44838422264223cc64b20aa1d8c3f3847909051f9e4a887e68c9741544a88763089e1eac06c864a94e742048428b611afd298e5938f0084d71fd41354a5f8c4e3df2527d00520ce27dc8324a4d9da6272477c4a41a012403428b900493ef11444da4783906e20ec4ce90db10221e0c2118d908e4f114477c46a193ee1a843934a258c4a189c7f4420588a20812311c6270c46394a504c62d2041281e3138f34940b2f0c25c4a03895e18a425549f3888e12aa47bc0d91a052366105894290c31144430879889d331fc27446bf8eda2362304c1d5149e1afc30487a28f7f084459380b913721efc01188f69373114411989b9164d277e310837c823b171408e417f877207540bf45b38a86014431785b293bb005c8d440b3884602ca4e4c211164d02ce11980b2938b0d54127478b8bc2134a3a2c0d91dd51c9e4e4839a8e3b42e438e45e9826617a43a2463589721e2c25b44d386d22d0a219c6230e4d0e1626984b509a616fc21983850c69261e80389871aad26a63168a2489e713cc42b49a18d2a291240bc87d050a205c381c2df0e0523fe06d88fe92fb189c42b497787de141e2838f88894f07f41f7c5e7123104a630181290da901162228044871349341c487f309560fbc2534973966e12be25684af1335257e06b8f4c928b035c7a748ff8c46189c79748f98a0e3e4a474c69520851ee63dc8a64911f141c52648839346220c4478a4b105d238e06d858e911f268c0b888838aa6202448c487981b23bf2431c5610a89216e060803c8ffb41543fcc0d91de51f9e41b91050d851ed615881c9038e089c0e58a408ec71a5483145b78b6e42223abc6951e2514b629686188e7f1a5484843bf877e1d8a393c627203d193e4a289791da9192e68e8eef149e) (q (ReplayFast.packedGroup 6 0x174400f828d105501e603c85d1003e0a44146882b0ade08921d0c8330db508960378221019e1dcc313822506a3088400c826f8742219a112c7fb09be138431383fd157a42e41c890bb01ae385c1be8d02833f1a44821415195a612e2097c63106a101e603c80cf808e263203cc06f044201e40678343068a0d1c551877309be0ab4277827f022a067c07c800102a2252a067c079044a12dc25a858104de012487f84ab0a7a03dc277827f05060464146819f025e033a137c225096a12dc2c080790c4e006403782210a9616a4238856f0e6625fc137843101a7034c4188e5a886300641d0cabd04e3041406b8f46844b01e4313801900de08840d484bb112a22d4238856f0e6625fc345824d04de034c1168abd090a08941d08a6e844b1b0c2258225012a35ba137c6270ff616f455e87c30fe639a437f853481a7396c2408e6d126e342a03cc01f051a0a44037822100f20d1c3b984df04e212dc41985810a96169c2d4821f022a034c13742718ee6137c1a3889510022a6c49780d3043e09be0398001073101e600f828d052208840848177034609d413784b7096a160403c90ff22e604bc07b828280f3152c419807884df2254137917313624642137c4df153624bc03cc21f00f101be1b4806f0f5e175c00f8291051a01bc3e48369218e1dfc0ff844304421fec13182038bae030c8948e928187098c2eb801f050a07fc25d82210ff644a4054ce9511e23a2a037c5d7003e0a3414881ff09961e5c0d4827100de030c084817715be09d42b286a71296080c000843104de2fdc05488fc8acb282c13784fb11e9030e0d482710efe098c2eb81ff0996007c1a38aa319662b7c10582ad05062b1c16f84e109f6081c13787c1086229b2037c5d7003e0a3414881ff09961e5c023806f021205dc0618adf1296282c134826f11ea1a942c480a680df175c00f829103fe132c00c8369068e32cc56f806f15361594137918308ae18c42e585ef09f30abc27c81e688af091c236872f0cdd01be55180470bae07fc26587e105ce115c034806f0ee209bc053848f0701115e55182e70a8246ca093caa309960ab456384fb04de0f5c09342718bae07fc00f8291051a262c22b88010efe098c110834711ca0ab41cc87fb0506000441d82df05ce09c485a88d9040d20863488d868ff7120415184848fd7098c2eb912901ae1dcc71b47e78d062b62221c2af03ce13e4204c443086210223e4c10902ee2b722a3c5e3055e1cb42a347b58bae007c14281ff0976088400c90610f6a1efe34890628f6b44a4448867e8eff15bc13180190442418400c877f20c51ebe5758167001647ba22bc77508ae18c23d2c2ad05051dfe2eb801906d21a4489490cf1ce51dce156876688af115c157872d12611d9e17382828b4706f40d58e928aa307d446f8aea851307d457583df0b460a2402044759b2a06f46da4461845e11d42288550874f119c04180e508c20e9a182c9b307d60c123b1cf6323763a52128ce8723763d42011c22f042a28341288023079518ae3158f0e8e7f1d34532821501c21dbc02f46d78dae16f239ac7eb0a251c8e06d8ea48d73292c7a8434f876a1ae217fc34f05fe267a381c62f0e051c260d185a3051200f2381c369229d1bb631787228dcf16f43f983fd21720df437f8d5a8dc7125c33746d793be2c0a36ac0f302751b0e223844b204d16162cf85810b091ae61db8d5a8d4721347a846718fe6204c02c464f888a1ae204bc09708e9192e3a68d8e8c53401c6e989ab1fd1188e3bf854c80b310745df805889ab394420d84d48c2f3fa42228fee8c1318a45b24607909a3cda2fcd005225239d22e9c177034514d629a8e768b6f091c0b780a08b5708bc515457b8ea644d42884565808e10c435140338bae111423a87c310260e3c01986d48a6b14d474441af836206bc14e8227066d147e835869320ed146614e894882af055c80a4507844e0d7a27ec09906b513ce00a919e89d708b431387af154113762eb865e87b717741ed44a78b8a13aa137c01904dd121e2f689b6890b185c83c41e783ce09fa082c1051e2511862d7857a86ff00641bf4405941241da0d6c42d03590d6e39a85b68633002442d425d86ce1372109c1d11ed100360c4800c83a3220c04541638bb61212057c35b1c81021e2e982ca810b02bc11687670ee644d43a98029010e021457d8a8304ba074418c821302c50ef62a6914b0f750d6e1ad850286a718bc1a9439586a60cea1c2c5db14910d6e7be801900ce022c2d680191f160e142ed8a5f06b63e3c31784d3026a113c1368f6c870b006419d835b9eda0a8e316844708090816136826a826b25047d0408b826a0034102801705620a8c7c3808b0bca2432151c00d040a00644bb4205801a129a09ac4a107de022e00688f9001a223a033c1fd0a0d003600685ad07de0034033808b026a081427e82091cd23a3c73e887508c234444498d98841300647394067811604d4006806707de1a9c00c8e690d020ac444582830dca13848a986070f4642e473e8e731d1e28e47454067840a04d400683ef0c460ac43848a1b05061b948a982df1532072c0338d98840b04d472c408b87de003409a808b077a08143e4863112ae005c48c887d13ae0e14142892509021e82102c35b0019022e1f783bd041204d400680191c96394c340808b1ca2) (ReplayFast.packedGroup 6 0x6bc0db83e2814f17441b485db0b960a341488033005e0f8429486570c2a186c342865b0cb2072c0fa80d5014e0422102c29104c600cc25b84b50a8214f4270860d035e0ebc4b281210722027485c87fb07f906be2e883690bb6172c1318033005e195c13b86150c360e942a8865b0cb20bd40e580a795460b9c05381af0ff6444a037c5d1003e0a34148801900de04240f7868503460fac280918d0e0e2234260866f06ee123c0de83e283cf1a240f7861c806700cc00c81e6820f37c44788df4806700cc08385d7003e0a140ff84bb0442081413a8f61140e3d644788f630c8e06d213ac03304ea08847b0427580663d243d38205020e175c00f828503fe12ec110856f152e19fc7b186f51eb1081601982051d49089634183d70c290816019802f040a36ec7af8f35042a09d2102c033020e175c00f828d052207fc2658221005e06a4425826f055e2a5c386830515be07bc08482051e6a1fac08342059096175c00f829103fe0894123820505050abe425856e85131dbc3a9827180be083608f89ce8067088410681070bae07fc019801f050a12ec01780d71dbe36b4313821504ea3c3c425864704e109d608385d7003e0a4401783cb0eb2072c14e8adf06160a0a138cf0911e23c4a019c221041a00cc08382630bae007c14281ff0976035c78488f10ade3c4a137c5d700160a22019c0d71dfa3b7c0178dad042a041c2eb801f051a0a440ff84cb04420a8c0198e271e1e0894141829d07fe089c102810903de0fac342870d06ba1b8415b866e840b175c1a3832f040908962eb82e916120c941a38205840a088c56f42058996133c102838102c210a447086e2840b0f5c30884570231041e0838f35020e2c2a0dbc00b0409041e0db810700323d1a103c2df139d041e11081b7020e3d82102c2210ba228fc0fa8aeb0522088c38483eb00f20b72083c107036e3cfc110802f044a3d2418b8207140e38dc1028f58840f08841b485d115d601cc1058f5f040e0562112cdbb1d4a107431684c511ae081e03c8a96836f06dc1038221041b035c7884207844223cc10380d70c4e3c241da874900f20412103c221005e0da42e8820701ae08343108bab0c5508361b480791e260414093924d1e1e1fcc409807300b23bf2103c0d71b59049e1178af914cd041e00c8221020e10cc03c8b6316163cc474d81271e4d041e00c810703cf3d1c0dbc019035b035c7794107922601e411081071ec22a5c7528127940e1e7c69d4107922601e4110802f01ae041406b8d271b5a189c39a40798ade04cc2d640738c5e2eaa030c2231966068a017c061009200bc2eb81ff0f2e007c2658291051a01cc3e48aa305ce05042a083d912020462039c5d7003e0a3414881ff09961e5c3b9810902ee2b7c13a8564805f01841b4881d005e018487f822106d20be48dd84ab0ee6089403c854300e501e602484b902a203cc0a7813a80e72d8c00c8263035a1b9c083406180c2175c00f828d052207fc1b48073218e1f2435382ad0d6213ec204407380c2175c00f828501a600bc11088e50ade01e40ff84bb0032098c0398fff090623c47fd40798bae007c146829103fe049c4c5407384c63b7c06b8e291e922a943a3406180c2286c01782210032018402581a900f2214c0398107069e206c0db8621140e408481180b701ae211c68c81d321ed06de1a786e7036e0412039c1330096275411085d1003e0a441d08225068e0ab44a18989136613ec277860d03020834039849d111101861b4806122320064017856f0016431c11081ad200600bc11082631dbe06dc1d783b5103607d45218aea836f1d2406b8aa4835b00647f38ff31fd228947f885171c91041e7688fff1aaa3fec083900080c3098c0178221003215bc26f8369219e13847fa81ad04c601820d6cd071c963854240879f1ca9018600c900f2006106c538402f844201844ea804b01a600bc2a181b702a2007c217814f051a15cc3f08176805f01840698a1b005d03de19287c881a7175c0d6402f805e06a4030807913aa012c00c8221067e079c069820705060a0415280f7052205dc25a84b9074204244a58077097622d41a48383082618e4399862704e2235c08280d704dd09c629a8abd08620412069c1a900c2275400c81e7005e088403c804b06860d1c15683a11286262410584e109f613bc0c0840f00e6189c0568271055e16f455e87c301a621fc1c842af820a035c54b42718c4e14d46b583510d3626e40e9903a840f0ba41a6820684df19bc5548755089906b60d681fe805f174400f8291044a1e942e8801f052208941a383a10352018403c804b13aa088419181e7131213ec2778181124201cc2068383005e10920f3c25d00c101e64ea8221159a01e40f3883d040f0ba414882fe83cf012c1a182af09f20e8413f828303ce13b449f8181094e2484206407993aa174437681b480c30da403c881d00c101be157876680c315bc1b48079218e01bc110801909be189c2708061040e09bc3fd85a7100e389c06b8e30840f189c00c8e690a9640aa030c36900f20884037856f2232002c26f84e10c4e006451f81f515d60a34105817700c20ab40208283075e0b7c10387c1216a42e41c882711075169e13682a30ffe2a3c83745358a6a385a2a5c2a3163a2af229ac0d71c55110e6b182a31a1110c606b8a84844b))))) (q (q (q (ReplayFast.packedGroup 6 0x111c33a878706b64214743880921921cb433440c3898a00bc82a8d7f0f3e0edc329835b23d6111c2ee84e101ae09440018b5a812b131401784db012a415484083b5240624cc06b835b088a111c12890850b86030a04ac4c5067e42046bf86b7012a035c45e822d04a104be26292030d6e03d46be4127805e40e208dc02f00b2046c816851f20d237e477a84c513f5046e02c802f143a3c1482a9039210e380c262841d16560dd446b80d7088e1fb43f7835b0f0e20f415a8e87217242d416f914506bd03f62e8828d03e6069207ad0510f3e40d202cc0f500b20efa07ac05900c300bc80a4059844203d4030805906c600bc28f85d701b2064c06d91291e9213cc70d405981ea018402c874481eb018402c802f0ff202641ad85d706c6036406d8ea50cbe13cc7134061844200bc50e805906c603d428f8b191e9246ec03040f581ea00bc2eb83630d7246ec32f8e8681eb00bc1ad809920a9030e06182a081ab433c68140d181ae1e1a061c291051a151c3e44059844200bc02c80c3072e294a061c0591dbe0364017805902ae175c50f836301a246ec72740a781ae36ca02cc02f00b21ae4037c0db12d90166017826306c646ec02c851f00c2175c894877880c3175c2fc405980c2016426e82a880b3175c02c8a5480c3175c0178e8700b32a4c57640339b2603646c4402f806603540178061014e00cc06a871b00de00645178061005e030c25b859b0a6601647f38ff71ba23b441ab8ffe80b300cc06180d50e36166c0378019145e0184017801920c2006481582f90f7e3bcc2de883b098a1fcc85a805902aa0b7c86089cf1bd9030e0378019200612ec0378019145e0184019802f05f20f1c02c82950cca39ca02cc01920c200643df80590c96396a02cc01915da1c8455e87f31bee1efc24280592051018601980d5005e175c0ff85f300c2150c0288ae30daa12e2030c06f003228bc019802f035e01840de826f0f6a400a030c5d703fe132c11081af0e1a007c01980d5005e17cc0d4880100c2175c00f828d03fe133c06a80fc80c3175c00c836900c204ba037c03300de175c0ff84cf0186150c02885f509720e04090840a8187030c03785d7003e0a3401980d5005e07fc2f984cb099e088400c83690352098c07a900f05f21c34097813b097223d429983d70702104c24b83f70c3a203c0e581ef214e06c4084829d0ecd03d60618221006606bc5b180f5037a098c72c8747201d03d603785d703fe132c11081af0e1a030c5b18263003e0a3401980d5005e06a4030830515be072c0f7810905ce1eda030c5d703fe132c267801f01aa00641b480f500c204641a386870e6646ec0fd866f091a046c1c040c380de175c0ff84cb044206bc386801f051a00cc06a802f0be6133c00c83690352030c4008127025e03f609d88f507ae0e0424b861d03de042455182ad01f904ee2eb801f051a07fc26584cf01aa12cc27d852702320b9c1eb81e70211030e13181af00de0884019802f037a09bc3fd80c3157a168a093c06f0bae07fc2658221035e1c3400f828d0066035401785f3099e06a409383050bb62b7c0f7810915460b9c09e8541044a0462093c263035e01bc110803306d246ec3fd820281eb16840b091de80df00cc06a802f00de029e2a18051096e241c2f9813b0a8612dc25c8adb0c5e014400c813301ea32ac0a88895043e11dc205406f805e029c03781af044210147f8900b1bb62d8c3c8406f844206bc037802f014e1014820815920e21214093415982b216f44e587f31026016470441599c1e02fc847406f814e10140d7806f0066056410283c70ff5056681782a3078e3992053c033005e006434b80a715b6150c028862f02b108160198117005e16f455e87f3102608140de8272840b16f440987f306fa1d241da854900b233fa053c0a70d2e00cc0178263040e0be45b185bd0fe618a43a38ff5040a06f426a42078d2e029c1318033022e00bc0d7820704ea06f43fd85bd157a1fcc409827284eb1a5c1b482050d2212141518762840f06bc34b80a704c600cc06a802f0a96081c0de8e68840f098c34b819f107642d41fe8835214e42e42a5801904ea0abc1038154855f110c73383411cc109d66f28bfb1bd109ce3c1847500b239da102c5bd0fe60df43a483b50a9231a469140a78d2e00cc017801906d21744053854300a201cc0acc4b702a2241c44a821f081604cc23b40a78ba2007c14281af005e029c0ac8ff5098a3b7a0acc69716c6098c2e8867f0de605646b0855115d607d47fa82730a3a1d220acc2630b7a1fcc13a40a7840a06bc05382630ba21a5c0198159078e1fec2278abd0af638842628e6882b3174434b8033055e06f457587fb0416056415b42af855e113c2bd82b78e9a40fa157c6912122410c0118d8684ef1c3455c87d2840b17441b485db0b9606bc131869700660354017801f050a08145b185bd07fa1f0c13b84bb096a1384306839109ee0ebc14e8767074909de34b826316c616f43f9880510861abc37982771ac209d61be82751d9d09de2e8855103ea0faa13ac9671fe9081634b806e836f1a4470841af85f200ca06ac2911051029e0178ddf0ba21a5c131803306d201bc31887df237600bc3fd883b07fa2af485a90a70a22365a037c5d1003e00cc017806f0522098c0178019040a2254053888d0e1a) (ReplayFast.packedGroup 6 0x42a087c29d0f11042e0858011010a043c0f7410b848e0c9c08541ef85d2042411f8a60835f045418a84f50ddd029e011806501923dfc0118b76810b0e641fd82e880cb03240d781ef11ca01940538317040e086c06c8085156e2964692421b862e081c06c821b19ed081e06c8756814f3c1418b8207044a029c115808512bd08ae2ae81cd1465029e18b8207014e089667e821b839a25e2103ce030436029e1d39085129a35fa032c0a7040e2cc401180d90eae28c459c8064840f029c1b18207044a1d5c59c80232376019606d80651d41089667b8dab039a1a544bc420781b2029e1038b311e0a008c10d80a71672035c102421b81ae2842103c363237628cc0fd8946840b01947a541fb949628420f7c363019201cc0f78023079d07be011836303de46ec0bc4085802202120f7c02315f906be0fd8317035e0a8415a883d002207bc1498b0905d20e6417689e6837b0a8441e81bd110d07ee06481fb04070a84160883c83f7008c0fd81ef9662101a0d7c02303de06ba0fdc179004620e20f7c023037b0a8441e801102d20bf4374419384363e5a082c2d30c39032608281ab019105861b4862f01ca119c0418353104614fc29d8181147a133425a896f06110326099802306d246ec479831a8013002408c80c908b904160de8369020a013c0c9819f02c207bc863890703f6058c81f8ab71bd5058e0728467010614ec21d84950b5e1a0c0b1888c83df067c0f78160832704140de836900e6008c18b821d12360a741018205084e251c0c9420583ce06dc0e68982840726f41bf407387da008c0d4833b00ce173c03941fb889e1eac0fd8b39207907ee6f38da112ea37920f7c947089e35a468d87ab131d067e0cf9040820b06f41e38023063607bc42b80d7020907ce3df9060836f06dc70741ef80460c6c01182da8327113c0c99135214234020f3c8211b09074e0e68158837b06f42b781b508be1c0a0dec56f036a008c50081af856a246a0c9c947156e360a0b6c1cf14a21f544fc416180463e120acc21123f20a7401c413d81ea17540bb82990f9104ee1da92370d9a111c710412986562422093c17715ba092a08ec4e109ed046e22387ff102a2a443f440fd80920304004846d02d903d60f8829681db286c68c40e7903a38da06ac047130903461b487ae818714cc31a405980b235f205ac4210251024604c8dee80b341f483f8eff0d2203d2017c0d91dc900ae5168a3680531af413d917e8047008c76f80d9005e4054011c22100b2008c583802880470164014804b06ce446402c8023005203641b3802b00c2189c0178abd1de603541db9203219e1ab2030c6931e2100ae014805900460364313802b06ce00bc2c98abd219e385a015c02f0bae047403082cb012100a611080290056008c02c85990e4502ae3498e928057008c02c802b04be00a47888dad1e1e1a4c05a40858c5e0e9c0728083015615843ce84648057008c01580291e2236b477484bd0d2627ea015c0590bae008c015825d01b236b46938f0f1de61184713402b80b2175c011802f0c8e0d6c12e80d909d6389a014c0d9004708840118029005e3c1406b86a2805300a401780590046421c025836720aa1ddc01591191afd00ae0178f0512ce1fcc06b8aed04a1008e02c802f0056008c0078ae30d71008e01780590056097c0148e031afe008c842402b805e3c1438880590b3200bc35c802f1e0a045c017802900b20d9c66e9055210e33647018d7f076e259c3fa82510eee0212014c059005600a4546802f01223b8c2af8a348123012c2eb912501ce0e7408e842d14f2461c4cc85b0805300ac02c802f0eee01842c99025005200bc18b8abd1cbd00a601783ed06ce359401490350ba244a48678e5e80c30d9c01785d7224a105c53c868f230e16a44df85690aee0f0423b8091218500ae015802f1e0a1c442cc805880570164017802b1e0a00bc2af8a3504be28842eb80d12252035c52d8e2e805700bc782802f20aa40e47018d7f0e22175c017908700b20d9c08b8777042a00ac840806122520942030c36706b601cc1ed90850e6e0ebc05c825080570ee40e982bd0f5a4224323908480530ff441a844f226a16f43b287c30772074c553834114fe03b43c689c307a60e3c300802b005208ac24585750592114c14f875d103101660308059077d018602c8060812f108c39f4095887a027202cc22100b2025c52b802f012a147c07e8193157a386a04ac09700b2025406c8f1101b2295c349862d089e09b47134059812a016401780970186147c08d84bf01fa3bac77d81930b7a1fcc9018803075e0edc77b8d1f0ba207d48948a5d1c35046e02c809513a2030e23c80d91e2218b41cf4097812a016401780970a3e030c25f80fd13f6368a07ec0d90129030e02c809513a2025e316847901b23c44349814b1b5902560178f0500b20254061802f20d603f404b802f109a251204bc02f143a025a07ec02f1dc6035c30340c3818600bc84340c380b200bc061902d0a3e3bd4262802f13f637e2061c059005e025450e802f024e3c1404bc02f098a13f43944095805e287402c811b012a40b4822851f20d23bd4262879f240635cc1d783b520ca17440fa8a5d0bf102560178f05005e421c0178a1d024e131404a85d101fa030c575820b02ee415420d89eb0ab2035c46b8097087a)) (q (ReplayFast.packedGroup 6 0x1cec0e5903507aa1c02043c05700320e1c3e880ab010e02b473f907b1502278a055c0190fa20d94011831709e620bc1088ae1014f1cec842409b804e029c04b4087839e2b3c2ae80aa80af026c02b85e5003240e43e8800f06ca46a401181a9010e1e6c48d80f110de100c06581f88137006404d80bd018e35940d78e5e818f074c00c82cf1af9026e52b8057814e026c2f2801900ae02b410780c5206a397c1ea89151542072c2c9870101d5031600c87d1210102b600c8de30fa237f202bc019070e073c05588771672397c0438056814f074c05340ab9b2608b40489110814f00646bf409b803211ac04d83cd2071026e04d8019070e07344bc81cd13ea024604880de8137006412f80231a42035c092882e812f009c04b80a704be026a053c02304be006447c409b8046223a04bc027012e008c05780db024a05e204bc027004600647cb406181822982013c02710ae025a023c20f13f9009e01387fd004e008404b83690046026c05380471ce608b4332828515ae35c450d881d0155011e1b490c7008e01846b88ac920bd011e1b490c7004635c40e6904f008e02ae0d6831a808f0044562804706d2431c268816911fa13bc27d8119022a03141fd8a61053a089c0d887430f620a1485a89e10501029e0538e730bfe37da053c1331bee21d4827409b83e616b401181bd03e5025e01380231f1501be30284c6804f025c013885680bb26b46d2405781563a1a013c021012e017402b809b004e029c0378a1b03a628ca053c367022e029c3d48aed1d0e0f0c07382a113023442053c04b0f861fcc0538b03147621cc31784a30b56084439e40a7814e286c06c8d26814f286c6bf40278042017404b805701360d9c863802703a6349a04dc7150266026c58d8a1b1a06035c682409b8e2a0d9c08b80c715da029a030c3dd02c1015e010809700ba018404d8057057e047c55a80b7018e02b41b3835312163d6208fc11f15da366208fc0c7021736b406b8dba818f1fcc3e180510a8612e425b84e109761e5204dc061013602dc0998367017a381c1a980c701bf081c70140c780460c7205bc7c50f52219204dc0610266026a056c0c71e1d026e04d8123156a3c3c06c9084804f009c06c8d7e81371fcc027862f010602dc20983b506ea0d9c1a9876d09523bfc6fe80e1138d01861b5825d023e01843e1810b0c5e02b406b809b01be2ad47af409b80a2026a08fc7a90f8a2bb44328d988217008c0308adb12360a7406f820f0cce032206fc5ad036d01861ad806101b23a1c1008e02818f035c7af40ad9b5a2ad4787409b8a8612e40a884e1043e1e4a04bc02300ba0fb41b38021035207f419d862f072a026c05781fd0106104c317804f06ce025c2de8b03015e431c46b8d3f098a345204bc1fd06d602bc041841301ca1584233862f0876235c2d083b102c6280404b891a8137008c09a81bd015d025e2d78683111a0c7c8d8405d80ba21e402e80970042026c83583690e2a02b468f82110072431c14e86671c3502b61b48023021635ea04dcefd1bf6026c107877d1cf9026e83580d7078e3d2204ac41d165d017604b88570042025c375809b00ba076478287570c1e3c2202ec021012e1bac02e809a804f07341db891f06e6037c071802680bb017420d80d91d0e08b422383e680bb01742c580230422106c0ac80d901ae1ce40e582051afe030452e83af012a2d2a02ec023015a083c20e80d901ae14ac58a8739040a083c03d805d134e0b7c140829302a902b606c8e0280c30184782409b840602b42de87f30dd6026c3bd8f048137036404d40ad8dd60d6a04dcc69210d025e0118021013602b422c80230c6e1dec463843d1a7a3abc01180af012e035c6e08b4d02f102b601180af17e23ab406b83c702f1026e056811f004605b401181fd004620e40bc80af009a0a9c15082b5107a101c04d829305ce031c084416d8cc63e5a08fc023032502b601180211f1e1d2c20d84e10e9e0da401180af015a431c6a140ad804602bc1cd87530ede106c6e18623042a273c02f8c61044e047c0568a6b02f100be01790348043008403281db1cd103ae4749038817b073c0ac406580ca00840ed816d004602bc10d862f109607bc0758adb017a3a2a10dc023015e0dfc7478ab51b3107be07580c8817b146448d40658042019405e8e5d03b7008c58d80ae817b008c0578e69045a199414280bc835f07340ed40658042019401180af163605b202bc023015e05b4332828500ae083c091c1231c0505b61548e868217035c14740c98b5a1202032c023015e0324032821100720a743338d9913b23a3a064c023015e084401c80c9053a035c3338e2681930d8c01180af042200e40ac829d039a199c053c0e71a21019601180af042200e40ac816d053a072c0e686671a223a2c2ed81670fce087c21c402181920194053902b04ba008204dc10b0505008681c802111d2215a042c2f3013603f42a24021a072274481c8023010a00840d782b5107a0b7c0f790c70b8e086a0f7c83d05be06bc85180231ace29dc18e903a835f12bc81f402180460a8441e828505be008418e802f01b22ce46d04085a072178c11282a1056a20f400882fd010a0b540d7804703dd08962f1802305420ad441e828505be008410dc0db07fa42dc2c790b90a0d00860108dea82171b9408541ef8182) (q (ReplayFast.packedGroup 6 0xc2719101075e055c50a89db0e5a24b203ac06b00c2003c1b4836506ce171c03a8413091a29c4880847109c228543958aca80eb01ac1b2836700c207ac042800f06d20d8c002807500ee03340658093033a0504173892d02ae0e344f98234829701ac00783631fe902160358285001e323c03080af06d20d8c10580fd1cb202140a58a1900d6111c0ca841508321e8c3d491052172204c41b87e9071e0fe450a850d095a15b436584e882970da41b2812d96523fe2042c06b001e03f472c8365010a044e2239002810b01ac007808501fb0d9c807408580d6082c02d83f480c30024002806080130da4087800506ce052c0a683550492092c04291ad02960da408783550492092c07e8785000a053c096800902260c6421b819a829b052c1b4810f02aa092408482e5029a169406a415580060d8c002836704d2032c133804100ea45cc24a856b0869052e1958766821f170c2e383c903a104361628aad021a0cf40eb402d81161f3c0358b53104a022c01682ab002e245c121867d0296253c749810f07fa3a146868e7f1d0220d41dc8b16805b245c03582b116a6209404580170cfa253c749810f1d0a343473f8e1d0d220ee4322879f0ec2138472f81cb12f62b7c31d802d1531043e087885f00d6139c06c8d030c8a387a0a8c2b1090d052e1e18e86828701ac2de413580d62ac208fc06b07f9043e045894f162102a62d6806b021e02a409a83e50115043e08f810f1c8d047e05480190116209c0a185e103c6062c2e8852d04ee107c1f0849b07c62a54145818515be0a440dc90be821f01ac0a18481004602bc4a38d10815301ac09a811f011614dc0a185d7003e0a4405485eb021e264c15984b10e5a248a054c06b0116047c2eb801f03fe12ec142814301523a4a08fc11f1c8e022c41381431d2608240a5827f05061b940e08e6910fe0544240806b06fa480c2628d0282a3043c4c983291245052e08f82b11c8d047e035800f0032047c725414380d6048c09ace47024b003c72c4123929e022a08fc06b004602bc0078e49057e394208cc06b1c2e387c09d8e1a81f3095c14140e981d217ac07c410f904e0acc43d892904420a0c11e81c3132503e61e482ba81d701ac33b821508461562073c06b0671037e06b8f24818f0594792408d81b60232062c00115de03e205ec2b105ca02d6148827c815b0b5416c81a481570064053c0d91fb1026e18d80210b1d026650d8d50812f011c7ec40958af210ac0b3407381b634a2035c2630c4201ac3138b0b15b6281a035c627077e1dda018c1431f91009e06c8eba804300c406c8027012a0dac2f2806b0c4e0082035c5e31dba025404c85c7004e17940398031012e176c76b84e7072e01ac1d68d188133009c04a85e506d63b7c77e862d0041025e04b85e51de5025e06c8030812b179c0238031812a40543bb800e804f009c81c8479004f176c04c9081012e17942f180310b76009c50a40318bca00c404b8099013641540e785bf076a1ddc114409b8132025c0118f96813302642f181e8813317943fc8097004600c42f285db0bce139c04c809b076a236c8f587f70976441441680a70c4a0cea053d10f039e0a1430086f30d89026e2ed80d91e1102662ed809709ce1a54403800f01b23b5a04bc09501b2179c75e809501b217942f38ebf012a03642ed85e71d8a025406c85e30bce3b2c1da8097012a189c2004097812a03642f38eba812b179c7ec408d81ae3b0a018c5e50bc6176c2f3803100462aec04680951d863afc76287e31d9502562f38031004602542f385db0bc61794018808d00462aec06c8fbf1fae3f4434886f5076a244490187ed0fe220d442185fb0c661aaa046c023010d00c604b80310132036404d8f970bca178c2ed9081050e1314435808d20a5026e06c908681333c442f285e30bb6026477f8eaf1e063bb40e786f5076a18040f08849050a44d4087827e813317942f185db097a026475584ff1d6102662ed8f09097a17942f181cf013227947784099839e179434c83b51de5025e77480d9207100c62f38031010f3af406c8fb28063179c2ed85e30bca024404385e70bca024455d8031012b03647ea40318bc6176c2f380d91fae084c7e886910dea0a1c01889108123326c7df40879d923b0c76282cd1d95011e06c8ecc8067085c05a401581b2345a007c097008e009c00a8091010e2af4007825f010e00cc04a8a9f10e1025654688f68067003c043825f01b200cc55b8e2080670064019400f810e2af41b28023012a026400791a902e1026604380d9128e340a04ac0871b3203640a58e1a8123005404b802700322c6c7434015804e295c0138097008e005404a8856802b025c02380270132005422787530f56219401380191c0500560138015012e0244231847f014e083c04d83a9075e02dc3f98a0e814f097c00c80231bfe37f41178563248d02460138015012e00641c38091041e02dc04d899520d5026e00c85df0bca029c84040998136025406d894706ca13cc69d40958d2a02ac04a8a5b013241e2055c0190132037a04dc0190136251c6bf409b80320d94279809903f5011e04b8027008e215c043c099040d015e06c8d22808f009c04b80190136011c0629038808f011c02b800f0032275483587252109011e02b8019010e40dc6f1822f156e083c2c980eb008e) (ReplayFast.packedGroup 6 0x2ae1db80c3132d029e0538fcf01563f1c0b684471f7603640868fd881ab058c06a40a7814e02ac7e380d71e4a150c2d984b91fc213842348fae82db3b34053807b80f606ac7f180fb0b5a161a0b5c019012d058e20d8fce82c3357c0d58d5282bb093c29881dd15bd05661f4873682af0d541a682230bb105562c8858d0911053e29c89c108421da440689ae829b084c00c8f66829703645988d1682830d0c196818c827f1a4c09ec2211fc504ee7e7800f1fed04e6882806c825f0d64045412d836a3f12042c3b5010904a60048e4680d70edc31a400f80d6003a032c06b00c902de03580b6824f01ac38f412580d604ea02cc06b00b1041e0358106824301ac39a411780d604ba089c06b0dad04460358654821f01ac190410d80d62a72081c06b082103f6035845481f701ac3a340f780d60e2207ac06b01f503be035874881bb01ac4a440d580d627a2066c06b0e99032e0359202818301ac3c840bb80d61b72056c06b12b1028e0358946814301ac478409f80d648da04ec06b2165024e0358a7c812301ac926408d80d61d42043c06b216d0216035840080ff01ac2ac407d80d6267203bc06b100d01d6035817a80e301ac227406d80d620da034c06b107500fe035863e807b01ac31e403780d6190201ac06b0ca100c676280d71e410016002881c804f01ac3d0401d842a180a004d0c7000b014c00e85c306c6000c1b4810f00120624011800503e202b42dc80f50b6a00f4034806d09b62aec16b88a1113e231445488d50ab6146c06e810c800b170c004802306d2043c1b18005003a01dc013813d0ba605dc3e480cd00ea07d40d382eb0f8e0c1c38584db157601c445788b91156235401a831104aa057444f402780ee1724004802306d2043c1b283670b8e007418680311c8e00dc0b5817306620cb419a803f013e19cc0658085115a234445988cb004e1b641198fde807f391c1b483650b920d9c2e386c901de0fcc339850b0a46032c46788d1116622743698102806f01dc1b4836501fa01f401f800900460da408780770062391c2e185c900060d8c1b283670b8e0ab4358857d15ca258c0d180370a1201b42ce84d7050603dc3398091019622ec461836d119101f603b80310d920ab4358403f8012008c1b4810f00ee00c47238365000a17241b385c7007e1ac4195832f064601fc129866b092211c42c180871162229c03e889a80ff0d942e483670b8e19cc046403f80ee000c03f81110a4200fa03fc6c90012008c1b4810f1c8e0d9400285c906ce171c284858100fe021c07b896b011b032c456889900fa2292043c141142d01fe46688a700fe226a018c0c102de00c435880870a4a2b9203bc003000a01dc060808d0b6e01d600485c302ee1f2403a81a6811b01dc04e80a106ce0d9403b809d12b610f4060807b0012008c1b4810f06c6014c1138093011a00c419983250d6213c4090847b091a124452e836f10aa07d408b8841041614cc05180bb01aa0ed47d8895d1f4503567de895d1f4902ee7e5895d1f51028e45f8897118222dc45182650afe02ea046c5c300120da4087812680ef00240118369021e0d941b38e4700ee094c12680cb115a3ebc1198fe080ef00241b485c3000a0d9c2e3808d01aa04f42e981770f9203340fa81a7060e028c2c2886300ed03561b285c906ce171c15c872d0de219cc335896b1625033600485c302ee15c43e440a3811a00240118369021e170c0028367019a04f40bb87c9034e0c1c05140cd8b92171c15c872d0de20cdc339816b01a90236004802306d2043c72385c30b9200141b385c70f8e03dc3e4834706660cc409482b90de21414089814101aa285c33488cd114e023403f8705113603348c1411386d200141b382f30a8a053c09c40f78b8600241b4810f0f8e03da051c13f014503f619780fd0d6204441e240fd866a0cbc572409f86ca00141b3809e81ab0d9400283670a0a027e23885a9092612341b0409386ca00141b383310126027c2c8826107a211c2051ca17011902861b2836704a603044ad8003000a02842c8846f091a483c1b7409d86d2043c0018005018243f40518331049602741a440cb81963ef42258fc2819711442238fcc812309341b2836704a6391c1b18fb111da1b0c456408d86d20d8c55d84db11a5021e1b4800306ca001405186b10b121422030c06b0f79016e0358594801301841b385c70012163c02d806b001e0da4398406186ce171c00480610b1d01d618380d480c30da4087808c80b70d9c2e3800911c500c6001800506560cb405040098012016c1b4810f06ce00c202dc369021e00241b1808706d2043c004836501220da408780090196009c0048369021e018472380af00ea0a14223805a819701d4142806106d2043c0048e47088e02bc02d8fa6810b0da41b2836704a611cc456405b86f6084402d407580c20da408780091c8e3f640358369021e09fc35980d9056a3b2a004c06b00c2003c0048e5900d6003c1b18ff500d6003c1b2900300ea01ac1b48447001e0a8450a863680eb01ac00780fc801301ac007806106ce002403a900f00d6003c1b2811280eb01ac092400980d6003c0308e5900d6003c1b3900f029601ac007836906ca04b40358061001e00241b2836700ea094c4568237203d01d603585c9001e00242e380750ce619b420d806b06d2)))) (q (q (ReplayFast.packedGroup 6 0x1bc06080c31ee501be80786a11ef9014601e803f0a8600dc34b8423028a014c48b8b6300fa030406180e102420f947b9403f828a3cd201ec4b7006e108c25d83750fe602440959022806f108c0a2805306d601bc01b84bb06ea1fb43f790b9102200f479880e3007e402c02884b909c20e4c21e840b043e2afc21d403f80de108c01b84bb06ea1fbc408803d028a3cc41b4809d23763a4a01ec423006e12ec1ba87ef102201bc01e83ed013a011409281451ca60f1c797403d80de051404d803d006e108c25d83750fda42e4037900f070a407c25c84e1161e031a01ec06f007a0ed480c403d884600dc25d83750fde20443f690b9007a024c2998a04807b108c01b84bb06ea1fb485c806f028a00f40708a04807b01bc0a2860b09c2026c25c4037884600dc1b8871d0fd900de0378423076e0ed401f8713007a405c6af80d5006e082c10b8aeb1ef500f601f8713076a0edc1d7806f084602bc01b820b042e1f3401e83ed0292356c7bb80230e823ea20a4c149024a18c20a4c36902ed00f62118713015e00f433a8037042e082c25b814506d203840a481778b961e2c2ed81fd00462bac6a24149828a038418185c50c2a1ad414040af896e14cc0a2884f1026024c04d84b6807f01bc0a2803f109e204c05740d5909e204c0a28148807f01bc01f881301a9052679884b701c714cc2a18093201503560a280af896e14cc049809b82923cd201fc06f028a1ea401f8643013602bc1428a690b3607f2057c9ff0d8d026e25a84e1096e14cc79885431336402a01fc7a9076a0edc1d7806f0846014c04d90172036357c06a8f7b042e0644534803f03960a1425a867501c5026e1da9019096e014c0a283af076e0ed404d85430f521734363828514d23584057802307ca04947d5409b9a563cb479780d5070a026a070d0070a863cb2037c423028a08540bb806f00be1db442787bb0aaa1f142a689cf06220bc4440406f82ee108c0a284a101c21eec42788510fe61d4c1b889cf07660bbc03740e181c20e8a037c0e10aae01ba0bbc215084605141ba87ef0ed642d441f805f0a9a273c3dd831105f61f5c2f8414596160854211814506ea1fbc3b590b504e1051658581770846128425d84b509c205144aa8370828b05e42118215076605ec42887bb028a1db43e289cf05c2035c38c4145a196051402f417b842a0a220bcc423042a1a4404886bf0f7105de0bb80e91616085421181791b0e144c1db87ef139a42d41064179961605dc48c82b10f9e179c01c81fc82ef2c2c0b9c00f0095018e0318d4e81eb0bdc42280f482e30d141a682e90f0905be8f2808a82db286c6a5416982d23eaa0b5c0d71e6105a648b901c81df03bc30b838e82cb0a7406e4107820e37ca0b1c15310fa0ac42a98169155e1b940f2415385ce4592074c5e901d1053651487ab04d501961b5801909423dc4032814c8293150c807413f9246174a07ec45100d2247407e8d67046627ba075d04701d64122084c23b0482042209dc013218504e625d80a0815f0f1c057412180323fdc6e981211aad049611083ef009606ac092800f1fe904961f780190942049409d8137001e1bac0a641378032400a092c125201e04dc59080a8826f04941e38135961620ba092c3ef001e3f3c092800f07de1bac0a94125878e1bac0574119842e127a089c0191f9e0cec0078fe9057e401a082c1051436003c807410587da062406b8005105d040e22387ff102a1fa44b0912681e709fc386810481c718741ae827e81bf085c06680e3004d031e09980a8818b1d7c60283f0818701b48828217084603340ca86a900e902e60cc81488163031454340ab86d604943938118814f036c1dd40998272467203dc6cf0c01018e0048dcc809701ec7b680970942012c0b6816e8097018c7dd804b1f9e029c6e7841d013201ec7b6809700323f1c058813500fa11141d78fdd01aa3f82053c07b1eda018c7dd809700323f1c0258fcf0186391c22380a702de18da053c097094205b203dc0990016018c7dd809700963f3c766807b1b9e21d47d7407b812e0da48d480de80c7026404b80191f8e012c7e7807b0356391c7f180091f5e373c0318f6d0ade2d7c036910524a23b32031c0990096018c7e74099812e012c7e780191f8e35440558fbb00f6391c1b491bb018d012e04b804b1eda029c7dd81651e4a04cc1d68e4701323542053c163018d012e0538fbb02ca3c94028804b15c6025c3c780f30601029e0638ecd01b2058c7ec404b82e2011c6e7825d026e0de4723862f1f5e0ebc7f082150171011e50d8d510096011c7238099814e3b32025cf6d00963f6409f809880973db402580d31f7502660258fbb1eda10b41bc83af082e3f844728171061e391a025cf6d0132044c0b9862f02d63f1c0258102822704fc0898fd882e705ac7e383671fc2286c6a883b7219e391c228830f0ca605bc09f84bb06963f62061c009018635420b8c16b1f8d05be1108b5e82db01e47ec416380323f1c2a1859902c5044e11080790225058e0358d508227034c7dd89d5009600647e38b5f0226002c6a84141868a0502074c0e9011504360118fce805b02a401640f78d2603da031c363021a3f1c00c861f0442018a086c16d1c8e2cc406340d583ea17442ed86190d0a1542061c3b707da011c723844701a9011e02380cf1fb1) (ReplayFast.packedGroup 6 0xd200ec12f051a070a006c00d00331a04003400d803200cc80140078032001c00e81ab001a003c01285d7003e07fc14284bb00623f047f180a1025900c600e81ab000e006448b81f3000e00fc0548917003a00942eb81ff0976007c142800d03560064018810701a60144023905b0bee412a028c01d004a006400385d7003e0a140d5891703fe12ec018810701a600fc054800d20ae17dc8234047803a009400c80070bae007c14281ab122e07fc25d8031020e034c01f80a9001a028482e85f7209900c601f80a90062003400c8007003a06ac82d8215132100fe0128047003900c6003801d004a175c00f828503fe12ec00c891700620284831403180324162012c00d001e001c00e81ab004a3f8c032897d001a003c0038030804b00740d580070032245c0f98019001a25f4033401d800e006482f8019007e245c0068007003a02a4045822103e6009200ec03f003a0da409d401d800e00648158019000e37dc00c800720be007400380a9001a00640599058803b001c00c905f000e0064815800d000e014400e8133007e245c00680070032411c82680eb042a108c25d865d0c0612dc348885120961eac3a984c901ea019a00ec0190ce21074427801d20b1014600c8df6807f05cc00640338032003c7e3403180321a44096400d8032400c003c03301d200cc01f8123006600fc0458031001a001c1b480530bae01441f686310b96015406481030ea6198459382df04160a0c0dd8ade80ab11143cc886d0c121f0c29984130972143c1bc4053833e02a4119845102f90146019803f0116175c018800d06d20144054882706fe08cc3188485021e172c15581bb0ba50146019803f0116175c0ab81ff09961f3c08a8017056225ec56a80f913a500fe019803f0356011c00982b102c6246a023c013104e175c3e781ff003e1f94148810915320e64491403f806600340288033001a001c01f894f208100fe01f8697122e067a01fc069216a0da409d82b105060b7c4e78dea8067012c007800c8063003401981ab007e00c40078fe2806300cc01f803103fa008c2eb8fdb0306011c03c8fde808f04e42eb81fe8063003401f803100da4414108919d001e3b1a01fc033007e175c0d58369008e014c48b801f03fe0a1414884bb00be035c02a815323a205744918a9880bf3c1c78580a11e1901567a98f5d01423d6a023c033007e175c018801f03fe0a1425d80471c0a47941bf8e8901f641b2023c9170356011c8f2837f015203ec83880a120e5011e70580a11c1100fe01981ab006200340fe816f00da01a488290b501ea3824108919d1b4d00c60da9091006606ac0184033800e40fa018c691211d003600681fd006200cc011804b0356245c5b14033801a07f40198023122e012a019c0310286204c00681fd004640641b48033007e407472b8fad0276268c6ee8045201900fe80c800d03fa00c40198007203e01a448e806d105a050c3e181ab0cee00d402385fb007e1bd4222900b13463a4a023c6770bae0ebc1dc8379082619741058adf0e82072c8be8160807f240c1c540358046012a019d023203e01a448e806d105a114418787dd0cee00d41d786d106f217f420981cb0e1e1972018c0071fe900360038ff5000e4064006891700622d8c0039019001a06240b7803f00da44140198dd913763b62019c18902de022c036910502fe011c6ef8033201d011e18b8cf91376346201fc1890116245c018901b1fe205bc6ed803320160c5c5b1817f02c100c60d58ff4801b407c006804b1cb2112422882c2801b3fd44728ddf0096073c76f81f7201e035c10e8f34800f003480c803f001a003c0038fdb006207f41108fe3008e3f3c20d84450a5e203486d8c691d8900c6007800d000e00fc3758fcf02da01ac2a18030800f001c028c81703f9001e003803f806e381c006c037001a00fc6fd86df1c1900fe01b800d076a18d42a1810a801b003411081fd057e012c006803f076a18d4110808b0a7e0c4c0af86c103020eaa01fc00d007e08840fe82bf00a23f3c36f8faa80a308840fe82bf076a022c004900f08361bf437d88690fda05a46ae88350e9e075403d403f801a088400781fd0dd6205c7e7400d801a00fc0118fe3000f1f3c41383690276005c4ee82b1000e1a9c058403f83fa00fc045800901ce00fc48b8b6303ce08440a6403f857e3f8a006c03f03fa003402882bf008e3f3a028c08b122e0024073869103ce07540a6885904223b72006c3b508361be437e86fb10d21a443f9869d057e00340048d4d122e3602006c00d1c8d00fe02f80cf076a0da4250801713ba275403780a9007e0c3c02a869104662cfa01fc0e920e61a44028803e80df0ed437c80a880bf033c01183b51c8e1be4023810c80a30ed404887f3088100fe055809e806f05142118037007a08540378051007e0dd403f87ef0cf619e43b590b518c2017c2a689cf164e0bbc326823105c6194c04787da80df00f40078215006e108c0a28051007e0dd403f87ef0ed642d4630805f0a9a273c12c82ef06220b8c3ec87cb155608e42458b27010224ac12d403f842a108c34f84c3098a0ef43dd884f10a21db43a9805f139e0bbc01f4051807a08542118037028a29943dc80cd00ea1dbc3a984c3098a1c5c02f854d007f051c188875a807b00f401f85430a6600dc028804b0046)) (q (ReplayFast.packedGroup 6 0x63a006c2b10169002e1df80052029000e2e385c30006002c155890c8017209c0c38291027d002600287fc800f001400c800d002607440038fc51a923e947b3869500122ccc6e44007800a004400981d104ba00647e7800d002a001c34a8fad1ed6018c0058fb916620eec0a78eca8017002c49c4007800a0054008801303a2097400c8fcf001a001c031814301b61fcc1dd893916623ee2003c00503a2001c59880a6800f00140e8800716790056002801900260744008800d1a9e00540428d46802b001412e80190026074400680db02960eea009c01900960034009801f1669004e006825d0026007c2a9845a8027003400f801301b6154c69c4013801a036c0068011003e24f40098553010a34b2009c01306c608848cf8d371a6a091405d40118022007c00c804a8023001400680190022074400a4011801a006412e801d1f9e35240128d470022274c0268072804b353c07b813c803b003400980db0aa60ac433e8d32801b0064006801c803f00143e781d0801b00343e7804a801b00140064019800a0974011800f003235647ba8009142a007c7f58b310269007e0028dd501be3b7a00ec0051afd006600783be801b0744025400b8fe602da003c4e700ed0016012801f0062003407d900f000a0094019800d003e00f401f40058016009c01880250032003407d8005003e001c04c80350b66402a005c025003200cc006801f007a0dac00e803101f6062400580070226375c2d9880b007100ce00e801f006606ac0138fec803b006400e800d00e21eac00280dd2486065a019c00d003e007400c8189000e00cc2d98035006e212c48d81651dad00de00380330b6600dc01ac00d000a007c00c809902d500ce01880250032003407d8005003e00d404c900a801b00342d68042800b00342d680050032007c0c4803300860104473882e8087007c012801d00322d8c0d580271fea0afc80c40418082001400f801d0032062405180d70a2a286c6954041803e007400c8007008200dc0d5884b16c6049c76b4041803e009400e8019057e01045b180272031010600c8217003e00fe6cf8039803a0064051801f01d900de00f8ece806b007c76940338062007c012800707da03ec0928b62800b006410b8031003e00940068007006600142d985ad024a374c5b180fa806700c400f801d004a006400680070b6616b40928b63014603ec6ab4031801a02a2013c007070a0492006c00d0033007c00e80231ef9003600f801d0046001c0128027006205c401980a3024e01e413b800d1236206c14e85db0b9e212c030804703960f7c30d400d806200740b8802700f209dc012803302861f0c00f81270046001c48d80511036003414e86130bb6016c03082270396186c2e08673087a119c04680191fd100ce013801f00f22d8a018c01f019e377c00e80311662009c00f80350046357c01980ac806b085c00e8027003e008c76f8099006706f45b14031803e3fd400cc025003e033c00c40278356007400f80cf000e04940728083009e119c2d983850a76104c21d8499014a089c123823f125a07b45a48303053a0b440d984bb0f661fcc1ba8852804b04dc00fc00f003b002c025400d8b3e13ec446400b87de001e003800b050609fc00685e10039003600f800d000e0da43188027004a1dd43ef81fd0062012a012c027001609fc006803703560a540fe8035001e00cc0128d52806b0034005827f006e0a540fe81ab004e007c7e78039006900de00f804b001a003c80f900f16c6272a013c01f0c62002c372827f000e009c0d5877502ce0f7c2bc803705360344137403786aa2d4407940278096007c006800f004e02a47fa8b21201d009e01b800f004600247fa800d004e403c05f8dde804f00340fe800b04fe0a1401380c5023100de007901e803f012c00f8033004600340d581fd001e00fc7fa8edf006e04146ef403f801e3582019c023001e06ac00681fd0e2a3fd200fc04b001e407c0da8b63204604cc006811f0f02056c89a80a908921f7488686d90221002e00f8045007e003c00681fd00163fd438a8d611436006601b8dde8017011400c80331f7600640198fcf008a002c006801f03fa1bac01ac00d1f563e8c3278d448067002c022800d003e07f4018c00f1fea0096007800d0e2a3582005c01900163f3c00f800d008a07f401880331c8e00243758025006a371a019c00d0032011400f800b1f9e00c40fe811b0ea600cc4e48fb480671bac7e740319f4600c4590812880170034022829d001e002c7fa900f203e02fc01980a90012377a019ca270205002e022800f001a050c3e1800b075e03ba005c041053a01840e5800b008600cc00f8045001e0da407884b5097212ec35d8281151620bc06b8ecf0ebe3b4a020c0070c6200cc269829d00c2072c0204033801a0a7402280610396050c3e18051008a00cc0214051875e0f841c884e111190116006801f03fa0a7400381ab007e003c03c82a516c609dc0518061039601143188ab3008e0f7c020c00b008209e430e4047835601b48828d571abe346407d89bb0152239467c40458356003400f81fd000e00fc007807916c6028c08f82a504ee0a74022890f012a23ba022c0070b9e00340d0811d0f1d00fe00c804a806b24d4022403381e2165a018cfa3006e3712012c00d1f6a00dc6e5401f8032) (q (ReplayFast.packedGroup 4 0x3fc01d87e50431002e1b191c3000a07442eb85eb0bda001c8f2801f0bc2002c01482b100020a0c0988100801700142eb85a10b3e0562004c00503a20ac40ef881f06aa0d148f283ef049d001e00281d10f9e001415881d10bae005c3468157000e0de449d82c70c921f940044007800a074400582190c92159c003400b800a074434685d702ae005c15882c7092a0454004c3e915aa17b4008800d0319001e0028017056207442eb868f230e13640df89528007005415880030032004c00a87cf0012005c0ef8007001611f2003c00903c632ac3e783ef000d002e2f681550282063405e81748013153c002800900422172004c7cf195610fc003c0050012245c016800700160ed41db805700b1002e002800902861f0c0658391071e12942288f01022e420a003c00506b5000e00980150562000c002891719560d6a001c00b002a004c1588827000613941138109052209f416f80868007005400980190562000c48b8005001232ac00383b700da032c86d851300b9000e001813a8033004c00a800b000a245c346894f0f9e006c321819f003200ac00e800901fa154c016401d922e253c0cf81508037001404480d907de3b9a00cc005005d005600280130046025a009c0050a05003e007800a802307140ef81dd003617b447d80b90dee) (ReplayFast.packedGroup 1 0x7804b000200140e840018312000c00980050046025c00281d1044200041b191c28003001400580070012479400f81d10562000402481c70392)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33930 : (runProg 6 (evenMask 217) (s33930,get4 s33930 0) p33930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h61 h66 h74 h75 h85 h89 h118 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s33930 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3652,(R Z7658 u85 85),(R u65 Z24 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5422,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1906,(R Z6212 u74 74),Z1906,Z1906⟩,⟨(R (R Z2652 u50 50) u51 51),Z7019,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z310,Z3873,(R (R Z7822 u61 61) u125 125),Z310⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5579,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2041 48),(R Z6468 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,Z7154,Z2865,Z2865⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4790,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1548 96),Z5794,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2231 75),Z6727,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3077,(R Z7274 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5185,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1761 u66 66),Z6016,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2428 112),Z6879,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,Z7527,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3715,(R (R (R Z7686 u61 61) u85 85) u125 125),Z159⟩,⟨(R (R Z1143 u85 85) u118 118),Z5476,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u54 Z1934 54),Z6336,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2681,(R Z7049 u74 74),Z2681,Z2681⟩⟩,⟨⟨Z347,Z4164,Z347,Z347⟩,⟨(R Z1385 u11 11),Z5652,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2083,Z6556,Z2083,Z2083⟩,⟨Z2956,(R Z7196 u74 74),Z2956,Z2956⟩⟩,⟨⟨(R u9 Z625 9),Z4848,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1582 32),Z5827,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2273 112),(R Z6757 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3229,Z7417,Z3229,Z3229⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5267,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1809,Z6062,Z1809,Z1809⟩,⟨(R u112 Z2474 112),(R Z6907 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3488,(R (R Z7566 u61 61) u125 125),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3774,(R (R Z7767 u61 61) u125 125),(R Z190 u66 66)⟩,⟨Z1191,Z5505,Z1191,Z1191⟩,⟨Z1980,Z6376,Z1980,Z1980⟩,⟨(R u54 (R Z2759 u50 50) 54),(R (R Z7094 u61 61) u125 125),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨Z380,Z4588,Z380,Z380⟩,⟨(R u32 Z1425 32),Z5707,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2146,Z6604,Z2146,Z2146⟩,⟨(R Z2994 u121 121),(R Z7219 u74 74),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z4937,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1642 32),Z5865,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2334,Z6804,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7455,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z983 u81 81),Z5334,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1840,Z6110,Z1840,Z1840⟩,⟨(R u113 Z2507 113),Z6952,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3519,Z7599,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z276,Z3831,(R (R Z7795 u61 61) u125 125),Z276⟩,⟨(R u32 Z1218 32),Z5548,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,Z6424,Z2015,Z2015⟩,⟨Z2823,Z7131,Z2823,Z2823⟩⟩,⟨⟨(R u9 Z466 9),Z4743,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1474,Z5767,Z1474,Z1474⟩,⟨Z2189,Z6658,Z2189,Z2189⟩,⟨Z3032,(R Z7249 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R Z746 u11 11),Z5072,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1658 96),Z5960,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z6828 u61 61) u85 85) u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,(R (R Z7487 u61 61) u125 125),Z3351,Z3351⟩⟩,⟨⟨Z1018,Z5388,Z1018,Z1018⟩,⟨Z1865,Z6154,Z1865,Z1865⟩,⟨(R u113 Z2605 113),Z6992,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3616,(R (R Z7629 u61 61) u125 125),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3658,(R Z7663 u85 85),(R u65 Z115 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5429,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1918,(R Z6228 u74 74),Z1918,Z1918⟩,⟨Z2669,Z7031,Z2669,Z2669⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3877,(R (R Z7832 u61 61) u125 125),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1329 u25 25),Z5583,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2048 48),(R Z6480 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2885,Z7159,Z2885,Z2885⟩⟩,⟨⟨(R Z588 u11 11),Z4803,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1558 96),Z5805,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2236,Z6738,Z2236,Z2236⟩,⟨Z3087,(R (R (R Z7282 u61 61) u74 74) u125 125),Z3087,Z3087⟩⟩,⟨⟨Z883,Z5193,Z883,Z883⟩,⟨Z1770,(R (R Z6028 u61 61) u125 125),Z1770,Z1770⟩,⟨(R u112 Z2432 112),(R Z6884 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3436,Z7535,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3758,Z7738,(R (R Z164 u2 2) u3 3)⟩,⟨Z1151,Z5480,Z1151,Z1151⟩,⟨Z1954,(R (R Z6347 u61 61) u125 125),Z1954,Z1954⟩,⟨(R u49 Z2693 49),(R Z7070 u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z351,Z4288,Z351,Z351⟩,⟨(R u75 Z1394 75),Z5670,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u9 Z2093 9),Z6570,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2965,(R Z7205 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z634,Z4865,Z634,Z634⟩,⟨(R u96 Z1602 96),Z5835,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2280 112),Z6780,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3236,(R Z7425 u85 85),Z3236,Z3236⟩⟩,⟨⟨Z936,Z5288,Z936,Z936⟩,⟨Z1814,Z6070,Z1814,Z1814⟩,⟨(R u112 Z2478 112),(R Z6914 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3495,(R Z7572 u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3800,Z7772,(R u65 Z225 65)⟩,⟨(R Z1195 u85 85),Z5522,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1991,Z6392,Z1991,Z1991⟩,⟨Z2795,(R Z7108 u85 85),Z2795,Z2795⟩⟩,⟨⟨Z386,Z4624,Z386,Z386⟩,⟨(R u32 Z1432 32),Z5743,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2162,Z6616,Z2162,Z2162⟩,⟨Z2998,(R Z7224 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z695,Z4971,Z695,Z695⟩,⟨(R u96 Z1646 96),Z5871,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2344 u125 125),Z6809,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7467 u61 61) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z988 u81 81),Z5359,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1846,Z6118,Z1846,Z1846⟩,⟨(R u113 Z2516 113),Z6962,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,Z7605,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z287,Z3848,Z7800,Z287⟩,⟨(R u96 Z1232 96),Z5558,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2021,Z6436,Z2021,Z2021⟩,⟨Z2834,(R (R Z7136 u61 61) u125 125),Z2834,Z2834⟩⟩,⟨⟨Z475,Z4754,Z475,Z475⟩,⟨(R (R Z1516 u85 85) u125 125),Z5772,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R Z2212 u11 11),(R (R Z6672 u61 61) u125 125),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3046 u121 121),(R (R (R Z7256 u61 61) u74 74) u125 125),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u75 Z761 75),Z5101,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5978,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),Z6845,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3372,Z7494,Z3372,Z3372⟩⟩,⟨⟨Z1024,Z5394,Z1024,Z1024⟩,⟨Z1869,(R (R Z6168 u61 61) u125 125),Z1869,Z1869⟩,⟨(R u113 Z2615 113),Z6999,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3620,(R Z7644 u85 85),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3665,(R Z7669 u85 85),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u54 Z1102 54),Z5459,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z1923,(R Z6301 u85 85),Z1923,Z1923⟩,⟨Z2673,(R (R Z7036 u61 61) u125 125),Z2673,Z2673⟩⟩,⟨⟨Z333,Z3884,(R (R Z7851 u61 61) u125 125),Z333⟩,⟨(R u89 Z1338 89),Z5603,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2064 112),(R (R (R Z6492 u61 61) u85 85) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2895 49),Z7170,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 Z600 75),Z4814,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1574 32),Z5812,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2253 48),(R (R Z6747 u61 61) u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3104,(R (R (R Z7291 u61 61) u74 74) u125 125),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5223,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6036 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6893,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,Z7546,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z175,Z3762,Z7746,Z175⟩,⟨Z1163,Z5490,Z1163,Z1163⟩,⟨Z1963,(R Z6354 u85 85),Z1963,Z1963⟩,⟨(R (R (R Z2731 u85 85) u118 118) u125 125),Z7076,(R (R (R Z2731 u85 85) u118 118) u125 125),(R (R (R Z2731 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z356,Z4404,Z356,Z356⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5686,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R Z2104 u33 33),Z6578,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2971 u50 50),(R Z7209 u74 74),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z658,Z4877,Z658,Z658⟩,⟨(R u96 Z1606 96),Z5849,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2287 112),Z6786,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3259 u125 125),(R Z7431 u85 85),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5309,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1819,Z6086,Z1819,Z1819⟩,⟨(R u112 Z2482 112),(R Z6934 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3501,Z7589,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3817,Z7776,(R u65 Z238 65)⟩,⟨Z1199,Z5531,Z1199,Z1199⟩,⟨Z1996,(R Z6402 u85 85),Z1996,Z1996⟩,⟨(R Z2808 u51 51),(R Z7112 u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z403,Z4648,Z403,Z403⟩,⟨(R u96 Z1446 96),Z5749,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z6632,Z2168,Z2168⟩,⟨Z3005,(R (R Z7229 u74 74) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R Z720 u74 74),Z5030,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),Z5930,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2351 48),(R (R Z6817 u61 61) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,(R (R Z7473 u61 61) u125 125),Z3326,Z3326⟩⟩,⟨⟨Z997,Z5373,Z997,Z997⟩,⟨Z1852,Z6130,Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z6973 u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,Z7612,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3858,Z7812,(R Z294 u66 66)⟩,⟨(R u96 Z1241 96),Z5563,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,(R Z6454 u85 85),Z2025,Z2025⟩,⟨Z2838,Z7143,Z2838,Z2838⟩⟩,⟨⟨(R u75 Z548 75),Z4768,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1523 32),Z5783,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2223,Z6704,Z2223,Z2223⟩,⟨(R Z3051 u121 121),(R Z7263 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u75 Z768 75),Z5111,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5990,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R (R Z6855 u61 61) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3385,(R Z7503 u85 85),Z3385,Z3385⟩⟩,⟨⟨Z1029,Z5404,Z1029,Z1029⟩,⟨(R Z1892 u33 33),(R Z6184 u74 74),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2628,Z7003,Z2628,Z2628⟩,⟨Z3637,(R Z7649 u85 85),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3688,(R (R (R Z7677 u61 61) u85 85) u125 125),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1116,Z5471,Z1116,Z1116⟩,⟨Z1929,Z6314,Z1929,Z1929⟩,⟨Z2677,(R Z7044 u74 74),Z2677,Z2677⟩⟩,⟨⟨Z341,Z4020,Z341,Z341⟩,⟨Z1351,Z5624,Z1351,Z1351⟩,⟨(R u112 Z2071 112),Z6540,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2947,(R Z7189 u74 74),Z2947,Z2947⟩⟩,⟨⟨(R u9 Z619 9),Z4819,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1578 32),Z5816,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2260 48),(R (R Z6752 u74 74) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3181 u61 61),Z7404,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z920,Z5231,Z920,Z920⟩,⟨Z1798,Z6050,Z1798,Z1798⟩,⟨(R u48 Z2465 48),(R (R Z6900 u61 61) u125 125),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3460,Z7553,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z186,Z3767,(R (R Z7753 u61 61) u125 125),Z186⟩,⟨Z1173,Z5497,Z1173,Z1173⟩,⟨(R Z1974 u118 118),Z6366,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2750 54),(R Z7083 u85 85),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z375,Z4528,Z375,Z375⟩,⟨(R u75 Z1405 75),Z5702,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6592,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2987,(R (R (R Z7214 u61 61) u74 74) u125 125),Z2987,Z2987⟩⟩,⟨⟨(R Z665 u73 73),Z4903,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1628 32),Z5858,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2313,Z6791,Z2313,Z2313⟩,⟨Z3264,Z7449,Z3264,Z3264⟩⟩,⟨⟨Z970,Z5322,Z970,Z970⟩,⟨Z1828,(R (R Z6098 u61 61) u125 125),Z1828,Z1828⟩,⟨(R u112 Z2487 112),Z6944,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3512,Z7595,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z263,Z3825,(R (R Z7786 u61 61) u125 125),Z263⟩,⟨(R u32 Z1209 32),Z5540,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z6414,Z2007,Z2007⟩,⟨Z2816,(R (R (R Z7117 u61 61) u85 85) u125 125),Z2816,Z2816⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4732,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1456 96),Z5759,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u74 74),(R (R Z6649 u61 61) u125 125),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3018,(R (R Z7234 u74 74) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z738,Z5059,Z738,Z738⟩,⟨(R u96 Z1654 96),(R (R Z5951 u61 61) u125 125),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),(R Z6822 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,(R (R Z7478 u61 61) u125 125),Z3335,Z3335⟩⟩,⟨⟨Z1014,Z5378,Z1014,Z1014⟩,⟨Z1857,Z6138,Z1857,Z1857⟩,⟨(R Z2574 u118 118),(R Z6978 u85 85),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3594,(R (R Z7617 u61 61) u125 125),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3862,(R (R Z7817 u61 61) u125 125),(R Z299 u66 66)⟩,⟨(R u96 Z1247 96),Z5574,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2029,(R Z6462 u85 85),Z2029,Z2029⟩,⟨(R u54 Z2843 54),Z7148,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4776,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1534 32),Z5787,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2227,(R Z6719 u85 85),Z2227,Z2227⟩,⟨Z3067,(R Z7268 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5147,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1750,Z5998,Z1750,Z1750⟩,⟨(R u48 Z2408 48),Z6861,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,(R Z7508 u85 85),Z3393,Z3393⟩⟩,⟨⟨Z1037,Z5414,Z1037,Z1037⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6198 u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2648,Z7009,Z2648,Z2648⟩,⟨Z3644,(R Z7653 u85 85),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R (R (R Z7659 u61 61) u85 85) u125 125),(R u65 Z27 65)⟩,⟨(R Z1064 u17 17),Z5423,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1907,(R Z6220 u74 74),Z1907,Z1907⟩,⟨Z2664,(R (R Z7021 u61 61) u125 125),Z2664,Z2664⟩⟩,⟨⟨Z320,Z3874,Z7827,Z320⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5580,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),(R Z6470 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2872,Z7155,Z2872,Z2872⟩⟩,⟨⟨Z565,Z4794,Z565,Z565⟩,⟨(R u96 Z1549 96),Z5798,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2233 75),(R Z6731 u74 74),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3078,(R Z7276 u74 74),Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5186,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1762 u66 66),Z6020,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2429 112),(R (R Z6880 u61 61) u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,Z7528,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3719,(R (R (R Z7687 u61 61) u85 85) u125 125),Z160⟩,⟨(R (R Z1145 u85 85) u118 118),Z5477,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1943 54),Z6340,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 (R u49 Z2682 49) 54),(R Z7050 u74 74),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩⟩,⟨⟨Z348,Z4216,Z348,Z348⟩,⟨(R u89 Z1388 89),Z5658,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2086,Z6560,Z2086,Z2086⟩,⟨Z2958,(R Z7200 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z628,Z4854,Z628,Z628⟩,⟨(R u96 Z1599 96),Z5832,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2274 112),(R Z6758 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3232 u61 61),Z7421,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5269,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1810,Z6064,Z1810,Z1810⟩,⟨(R u112 Z2475 112),(R Z6909 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3489,(R Z7568 u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3793,(R (R Z7768 u61 61) u125 125),(R Z191 u66 66)⟩,⟨Z1192,Z5506,Z1192,Z1192⟩,⟨Z1988,Z6378,Z1988,Z1988⟩,⟨Z2787,Z7097,Z2787,Z2787⟩⟩,⟨⟨Z382,Z4592,Z382,Z382⟩,⟨(R u32 Z1426 32),Z5712,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2153,Z6606,Z2153,Z2153⟩,⟨(R Z2995 u121 121),(R Z7220 u74 74),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z676,Z4957,Z676,Z676⟩,⟨(R u96 Z1643 96),Z5868,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2339,(R (R Z6805 u61 61) u125 125),Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7458,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z984 u81 81),Z5336,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1843,Z6112,Z1843,Z1843⟩,⟨(R u113 Z2509 113),(R (R Z6958 u61 61) u125 125),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3521,Z7601,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z277,Z3832,(R (R Z7796 u61 61) u125 125),Z277⟩,⟨(R u32 Z1219 32),Z5550,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z6426,Z2016,Z2016⟩,⟨Z2827,Z7133,Z2827,Z2827⟩⟩,⟨⟨(R u9 Z469 9),Z4745,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5768,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨Z2197,Z6660,Z2197,Z2197⟩,⟨Z3035,(R Z7250 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R Z747 u11 11),Z5073,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5962 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2377 112),Z6840,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,(R (R Z7488 u61 61) u125 125),Z3352,Z3352⟩⟩,⟨⟨Z1019,Z5389,Z1019,Z1019⟩,⟨Z1866,Z6156,Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z6994,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3617,(R (R Z7631 u61 61) u125 125),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3660,(R Z7664 u85 85),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1095,Z5430,Z1095,Z1095⟩,⟨Z1919,(R (R (R Z6230 u61 61) u74 74) u125 125),Z1919,Z1919⟩,⟨Z2670,Z7032,Z2670,Z2670⟩⟩,⟨⟨Z329,Z3878,(R (R Z7839 u61 61) u125 125),Z329⟩,⟨Z1333,Z5585,Z1333,Z1333⟩,⟨(R u48 Z2050 48),(R Z6484 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2887 u118 118),(R (R Z7162 u61 61) u125 125),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z590 u11 11),Z4804,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1559 96),Z5807,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2242,Z6739,Z2242,Z2242⟩,⟨Z3100,(R Z7287 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z894,Z5208,Z894,Z894⟩,⟨(R (R Z1786 u33 33) u51 51),Z6030,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z6887,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,(R (R Z7538 u61 61) u125 125),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3759,(R (R Z7740 u61 61) u125 125),(R (R Z165 u2 2) u3 3)⟩,⟨Z1159,Z5484,Z1159,Z1159⟩,⟨Z1955,(R (R Z6348 u61 61) u125 125),Z1955,Z1955⟩,⟨(R u49 Z2694 49),Z7072,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z352,Z4344,Z352,Z352⟩,⟨(R u89 Z1397 89),Z5671,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u9 Z2096 9),Z6572,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2967 u50 50),(R Z7206 u74 74),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u9 Z637 9),Z4868,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1603 96),Z5837,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2281 112),(R Z6781 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3254,(R Z7427 u85 85),Z3254,Z3254⟩⟩,⟨⟨Z941,Z5289,Z941,Z941⟩,⟨Z1815,Z6072,Z1815,Z1815⟩,⟨(R u112 Z2479 112),(R Z6915 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3496,(R Z7574 u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3810,Z7773,(R u65 Z227 65)⟩,⟨(R Z1196 u85 85),Z5524,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1993,Z6396,Z1993,Z1993⟩,⟨Z2796,(R Z7109 u85 85),Z2796,Z2796⟩⟩,⟨⟨Z391,Z4628,Z391,Z391⟩,⟨(R u96 Z1440 96),Z5744,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z6620,Z2164,Z2164⟩,⟨Z2999,(R Z7225 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z697,Z5001,Z697,Z697⟩,⟨(R u96 Z1647 96),Z5872,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2345 u125 125),Z6812,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3318,Z7468,Z3318,Z3318⟩⟩,⟨⟨Z989,Z5360,Z989,Z989⟩,⟨Z1847,Z6120,Z1847,Z1847⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6967,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3540,Z7606,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z288,Z3849,(R (R Z7802 u61 61) u125 125),Z288⟩,⟨(R u96 Z1235 96),Z5560,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2022,Z6440,Z2022,Z2022⟩,⟨Z2835,Z7138,Z2835,Z2835⟩⟩,⟨⟨Z478,Z4758,Z478,Z478⟩,⟨Z1519,Z5775,Z1519,Z1519⟩,⟨Z2217,Z6692,Z2217,Z2217⟩,⟨(R Z3047 u121 121),(R Z7257 u74 74),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u75 Z762 75),Z5106,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1712,Z5980,Z1712,Z1712⟩,⟨(R u112 Z2389 112),(R (R Z6847 u61 61) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3375,Z7499,Z3375,Z3375⟩⟩,⟨⟨Z1025,Z5395,Z1025,Z1025⟩,⟨Z1870,(R Z6178 u74 74),Z1870,Z1870⟩,⟨(R u113 Z2616 113),(R (R Z7000 u61 61) u125 125),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3632,(R Z7645 u85 85),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3668,(R Z7670 u85 85),(R u65 Z126 65)⟩,⟨Z1103,Z5464,Z1103,Z1103⟩,⟨Z1924,(R Z6302 u85 85),Z1924,Z1924⟩,⟨Z2674,(R Z7038 u74 74),Z2674,Z2674⟩⟩,⟨⟨Z335,Z3885,(R (R Z7852 u61 61) u125 125),Z335⟩,⟨(R u89 Z1340 89),Z5608,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2065 112),Z6534,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2901 49),(R (R Z7171 u61 61) u125 125),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z611,Z4816,Z611,Z611⟩,⟨(R u32 Z1575 32),Z5813,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2254 48),(R Z6749 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,(R (R (R Z7292 u61 61) u74 74) u125 125),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5225,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6042,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6894,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,Z7548,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z177,Z3763,(R (R Z7747 u61 61) u125 125),Z177⟩,⟨Z1164,Z5492,Z1164,Z1164⟩,⟨Z1968,(R Z6356 u85 85),Z1968,Z1968⟩,⟨(R u54 Z2736 54),Z7079,(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨Z357,Z4484,Z357,Z357⟩,⟨(R u89 Z1401 89),Z5692,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2110,Z6580,Z2110,Z2110⟩,⟨Z2984,(R Z7211 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z659,Z4880,Z659,Z659⟩,⟨(R u96 Z1607 96),Z5850,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2295,Z6787,Z2295,Z2295⟩,⟨(R Z3260 u125 125),(R Z7432 u85 85),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5312,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1820,Z6088,Z1820,Z1820⟩,⟨(R u112 Z2483 112),Z6939,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3505,Z7590,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z247,Z3820,Z7780,Z247⟩,⟨(R Z1200 u85 85),Z5534,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2001,(R Z6404 u85 85),Z2001,Z2001⟩,⟨(R Z2810 u51 51),(R Z7114 u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z404,Z4656,Z404,Z404⟩,⟨(R u96 Z1450 96),Z5754,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z6640,Z2170,Z2170⟩,⟨Z3006,(R (R Z7230 u74 74) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z721,Z5053,Z721,Z721⟩,⟨(R u96 Z1651 96),Z5938,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2352 48),(R Z6819 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,Z7475,Z3328,Z3328⟩⟩,⟨⟨Z999,Z5374,Z999,Z999⟩,⟨Z1853,Z6132,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z6974 u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3578,Z7614,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3859,Z7813,(R Z295 u66 66)⟩,⟨(R u96 Z1242 96),Z5564,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2026,(R Z6456 u85 85),Z2026,Z2026⟩,⟨Z2839,(R (R Z7144 u61 61) u125 125),Z2839,Z2839⟩⟩,⟨⟨(R u75 Z556 75),Z4769,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1531 32),Z5784,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2224 75),(R (R Z6708 u61 61) u125 125),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3052,(R (R (R Z7264 u61 61) u74 74) u125 125),Z3052,Z3052⟩⟩,⟨⟨(R u75 Z769 75),Z5114,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5992,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6856,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3388,(R Z7504 u85 85),Z3388,Z3388⟩⟩,⟨⟨Z1030,Z5405,Z1030,Z1030⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6186 u74 74) u85 85),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2645,Z7006,Z2645,Z2645⟩,⟨Z3639,(R Z7650 u85 85),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3704,(R Z7682 u85 85),(R u65 Z130 65)⟩,⟨Z1133,Z5472,Z1133,Z1133⟩,⟨(R u54 Z1930 54),Z6318,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2678,(R Z7045 u74 74),Z2678,Z2678⟩⟩,⟨⟨Z342,Z4032,Z342,Z342⟩,⟨(R Z1359 u74 74),Z5628,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2073 112),Z6544,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2949,(R (R Z7190 u74 74) u85 85),Z2949,Z2949⟩⟩,⟨⟨Z621,Z4820,Z621,Z621⟩,⟨(R u32 Z1579 32),Z5819,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2261 48),(R Z6754 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3206 u118 118) u125 125),(R (R Z7410 u61 61) u125 125),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z922,Z5248,Z922,Z922⟩,⟨Z1799,Z6052,Z1799,Z1799⟩,⟨(R u48 Z2471 48),(R Z6902 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3462,(R (R Z7556 u61 61) u125 125),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z187,Z3769,Z7755,Z187⟩,⟨Z1180,Z5502,Z1180,Z1180⟩,⟨(R Z1976 u118 118),Z6368,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2754 54),Z7085,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z377,Z4560,Z377,Z377⟩,⟨(R u75 Z1406 75),Z5703,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2136,Z6596,Z2136,Z2136⟩,⟨Z2988,(R (R Z7215 u74 74) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R Z666 u73 73),Z4923,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1629 32),Z5859,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,(R (R Z6792 u61 61) u125 125),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7450,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z971,Z5323,Z971,Z971⟩,⟨Z1834,(R (R Z6100 u61 61) u125 125),Z1834,Z1834⟩,⟨(R u49 Z2499 49),(R (R Z6945 u61 61) u125 125),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3514,(R (R Z7596 u61 61) u125 125),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z267,Z3828,Z7791,Z267⟩,⟨(R u32 Z1210 32),Z5541,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z6416,Z2010,Z2010⟩,⟨Z2817,Z7128,Z2817,Z2817⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4735,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1457 96),Z5760,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2186 u74 74),(R (R Z6650 u61 61) u125 125),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3020 u51 51),(R (R Z7235 u74 74) u85 85),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z739,Z5062,Z739,Z739⟩,⟨(R u96 Z1655 96),Z5954,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),(R Z6823 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3337,Z7483,Z3337,Z3337⟩⟩,⟨⟨Z1015,Z5380,Z1015,Z1015⟩,⟨Z1858,Z6140,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6979 u85 85),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3595,Z7619,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z300,Z3863,Z7819,Z300⟩,⟨(R u89 Z1281 89),Z5575,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2030,(R Z6464 u85 85),Z2030,Z2030⟩,⟨(R u54 Z2844 54),Z7150,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4778,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1535 32),Z5788,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2228 75),Z6721,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3073,(R Z7269 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5148,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1752,Z6002,Z1752,Z1752⟩,⟨(R u48 Z2409 48),(R (R Z6862 u61 61) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,(R Z7509 u85 85),Z3394,Z3394⟩⟩,⟨⟨Z1040,Z5415,Z1040,Z1040⟩,⟨Z1899,(R Z6200 u74 74),Z1899,Z1899⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7015 u61 61) u125 125),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3645,(R Z7654 u85 85),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3654,(R Z7660 u85 85),(R u65 Z30 65)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5425,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1911,(R Z6224 u74 74),Z1911,Z1911⟩,⟨Z2666,Z7023,Z2666,Z2666⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3875,(R (R Z7829 u61 61) u125 125),(R (R Z321 u3 3) u5 5)⟩,⟨Z1307,Z5581,Z1307,Z1307⟩,⟨(R u48 Z2045 48),(R Z6472 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2873,Z7156,Z2873,Z2873⟩⟩,⟨⟨Z579,Z4795,Z579,Z579⟩,⟨(R u96 Z1556 96),Z5801,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2234 75),Z6733,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3080,(R (R (R Z7277 u61 61) u74 74) u125 125),Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5189,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1763 u66 66),Z6024,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2430 112),(R (R Z6882 u61 61) u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,(R (R Z7530 u61 61) u125 125),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3726,Z7734,Z161⟩,⟨(R Z1147 u118 118),Z5478,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1946,(R (R Z6345 u61 61) u125 125),Z1946,Z1946⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7051 u74 74),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩⟩,⟨⟨Z349,Z4224,Z349,Z349⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5668,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u9 Z2087 9),Z6564,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2959,(R (R (R Z7201 u61 61) u74 74) u125 125),Z2959,Z2959⟩⟩,⟨⟨(R u9 Z630 9),Z4859,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1600 96),Z5833,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2275 112),(R Z6760 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3234 u61 61),(R (R Z7422 u61 61) u125 125),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5277,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1812,Z6066,Z1812,Z1812⟩,⟨(R u112 Z2476 112),(R Z6910 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3491,(R Z7569 u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3794,Z7769,(R Z193 u66 66)⟩,⟨Z1193,Z5508,Z1193,Z1193⟩,⟨Z1989,Z6380,Z1989,Z1989⟩,⟨Z2789,Z7100,Z2789,Z2789⟩⟩,⟨⟨Z383,Z4596,Z383,Z383⟩,⟨(R u32 Z1430 32),Z5727,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2156,Z6608,Z2156,Z2156⟩,⟨(R Z2996 u121 121),(R Z7221 u74 74),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z679,Z4960,Z679,Z679⟩,⟨(R u96 Z1644 96),Z5869,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2342 u125 125),(R Z6806 u85 85),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7459,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z985 u81 81),Z5337,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1844,Z6114,Z1844,Z1844⟩,⟨(R u113 Z2511 113),(R Z6959 u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3524,Z7603,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z282,Z3842,Z7797,Z282⟩,⟨(R u32 Z1221 32),Z5555,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,Z6428,Z2018,Z2018⟩,⟨Z2829,Z7134,Z2829,Z2829⟩⟩,⟨⟨Z471,Z4751,Z471,Z471⟩,⟨(R u89 Z1498 89),Z5770,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2201,Z6664,Z2201,Z2201⟩,⟨Z3044,(R Z7251 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z748,Z5088,Z748,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5964 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2378 112),Z6841,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3357,Z7491,Z3357,Z3357⟩⟩,⟨⟨Z1021,Z5391,Z1021,Z1021⟩,⟨Z1867,Z6160,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6995,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3618,(R (R Z7632 u61 61) u125 125),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3661,(R Z7665 u85 85),(R u65 Z117 65)⟩,⟨(R u54 Z1099 54),Z5453,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1920,(R (R (R Z6232 u61 61) u74 74) u125 125),Z1920,Z1920⟩,⟨Z2671,(R (R Z7033 u61 61) u125 125),Z2671,Z2671⟩⟩,⟨⟨Z330,Z3880,(R (R Z7842 u61 61) u125 125),Z330⟩,⟨(R u89 Z1335 89),Z5586,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2058 112),(R Z6488 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2890 u118 118),Z7168,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z591,Z4805,Z591,Z591⟩,⟨Z1572,Z5809,Z1572,Z1572⟩,⟨(R u48 Z2247 48),Z6741,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,(R Z7288 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5213,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6032,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2434 112),(R Z6889 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,Z7539,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z173,Z3760,Z7741,Z173⟩,⟨Z1160,Z5486,Z1160,Z1160⟩,⟨Z1957,Z6350,Z1957,Z1957⟩,⟨(R u49 Z2700 49),Z7073,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z353,Z4392,Z353,Z353⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5679,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u9 Z2099 9),Z6574,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2968 u50 50),(R Z7207 u74 74),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z647,Z4870,Z647,Z647⟩,⟨(R u96 Z1604 96),Z5847,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2285 112),Z6783,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3255,(R Z7428 u85 85),Z3255,Z3255⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5291,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1817,Z6074,Z1817,Z1817⟩,⟨(R u112 Z2480 112),(R (R (R Z6916 u61 61) u74 74) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3498,(R Z7576 u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3813,Z7774,(R u65 Z231 65)⟩,⟨(R Z1197 u85 85),Z5526,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1994,(R (R Z6398 u61 61) u125 125),Z1994,Z1994⟩,⟨Z2797,(R Z7110 u85 85),Z2797,Z2797⟩⟩,⟨⟨Z392,Z4632,Z392,Z392⟩,⟨(R u96 Z1444 96),Z5745,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2165,Z6624,Z2165,Z2165⟩,⟨Z3000,(R (R (R Z7226 u61 61) u74 74) u125 125),Z3000,Z3000⟩⟩,⟨⟨Z705,Z5007,Z705,Z705⟩,⟨(R u96 Z1648 96),(R Z5906 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2346 u125 125),Z6814,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3320,Z7470,Z3320,Z3320⟩⟩,⟨⟨Z992,Z5362,Z992,Z992⟩,⟨Z1848,(R Z6122 u85 85),Z1848,Z1848⟩,⟨(R u113 Z2550 113),Z6969,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,Z7608,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z289,Z3852,Z7804,Z289⟩,⟨(R u96 Z1236 96),Z5561,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2023,Z6442,Z2023,Z2023⟩,⟨Z2836,Z7139,Z2836,Z2836⟩⟩,⟨⟨(R u75 Z544 75),Z4760,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1521 32),Z5776,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2218,Z6696,Z2218,Z2218⟩,⟨(R Z3048 u121 121),(R Z7258 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z765,Z5107,Z765,Z765⟩,⟨Z1723,(R Z5982 u85 85),Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z6849,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3378,(R (R Z7500 u61 61) u125 125),Z3378,Z3378⟩⟩,⟨⟨Z1027,Z5399,Z1027,Z1027⟩,⟨Z1871,(R Z6180 u74 74),Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z7001,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3633,(R Z7646 u85 85),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3670,(R (R (R Z7672 u61 61) u85 85) u125 125),(R u65 Z127 65)⟩,⟨(R u54 Z1105 54),Z5467,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z1925,(R Z6303 u85 85),Z1925,Z1925⟩,⟨Z2675,(R (R Z7041 u74 74) u85 85),Z2675,Z2675⟩⟩,⟨⟨Z336,Z3886,Z336,Z336⟩,⟨(R u89 Z1342 89),Z5621,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2067 112),Z6536,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u49 Z2907 49),(R (R Z7172 u61 61) u125 125),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z617 u74 74),Z4817,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1576 32),Z5814,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2255 48),(R Z6750 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u54 Z3175 54),Z7398,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5227,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z6046,Z1796,Z1796⟩,⟨(R u48 Z2457 48),Z6895,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,Z7549,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z184,Z3764,Z7748,Z184⟩,⟨Z1165,Z5495,Z1165,Z1165⟩,⟨(R Z1971 u118 118),Z6362,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2748 54),Z7080,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z359,Z4512,Z359,Z359⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5694,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6586,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2985,(R Z7212 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z660,Z4882,Z660,Z660⟩,⟨(R u96 Z1608 96),Z5852,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2306,Z6789,Z2306,Z2306⟩,⟨(R Z3261 u125 125),(R (R (R Z7433 u61 61) u85 85) u125 125),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z967,Z5313,Z967,Z967⟩,⟨Z1821,Z6092,Z1821,Z1821⟩,⟨(R u112 Z2484 112),Z6940,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3506,Z7593,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z261,Z3821,(R (R Z7781 u61 61) u125 125),Z261⟩,⟨(R u32 Z1203 32),Z5537,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2004,Z6410,Z2004,Z2004⟩,⟨(R Z2813 u51 51),(R Z7115 u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z405,Z4664,Z405,Z405⟩,⟨(R u96 Z1451 96),Z5757,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6644,Z2183,Z2183⟩,⟨Z3009,(R (R Z7231 u74 74) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z723 u74 74),Z5056,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),Z5942,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),(R Z6820 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,Z7476,Z3331,Z3331⟩⟩,⟨⟨Z1005,Z5375,Z1005,Z1005⟩,⟨Z1854,Z6134,Z1854,Z1854⟩,⟨(R u113 Z2557 113),(R Z6975 u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3579,Z7615,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3860,(R (R Z7814 u61 61) u125 125),(R Z296 u66 66)⟩,⟨(R u96 Z1244 96),Z5565,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2027,(R Z6458 u85 85),Z2027,Z2027⟩,⟨Z2840,Z7145,Z2840,Z2840⟩⟩,⟨⟨(R u75 Z557 75),Z4774,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1532 32),Z5785,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2225 75),(R (R Z6712 u61 61) u125 125),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3054,(R Z7265 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z774,Z5137,Z774,Z774⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5994,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6857,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3390,(R Z7505 u85 85),Z3390,Z3390⟩⟩,⟨⟨Z1031,Z5412,Z1031,Z1031⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6188 u74 74) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2646,Z7007,Z2646,Z2646⟩,⟨Z3641,(R (R (R Z7651 u61 61) u85 85) u125 125),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3708,(R Z7683 u85 85),Z141⟩,⟨Z1138,Z5473,Z1138,Z1138⟩,⟨Z1931,Z6324,Z1931,Z1931⟩,⟨Z2679,(R Z7046 u74 74),Z2679,Z2679⟩⟩,⟨⟨Z345,Z4092,Z345,Z345⟩,⟨Z1360,Z5630,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6546,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2950,(R Z7192 u74 74),Z2950,Z2950⟩⟩,⟨⟨Z622,Z4822,Z622,Z622⟩,⟨(R u32 Z1580 32),Z5824,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2266,(R Z6755 u74 74),Z2266,Z2266⟩,⟨(R Z3207 u125 125),(R Z7411 u85 85),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z924,Z5257,Z924,Z924⟩,⟨Z1800,(R Z6054 u85 85),Z1800,Z1800⟩,⟨(R u112 Z2472 112),(R Z6903 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3464,(R (R Z7563 u61 61) u125 125),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3771,(R (R Z7758 u61 61) u125 125),(R Z188 u66 66)⟩,⟨Z1181,Z5503,Z1181,Z1181⟩,⟨Z1977,Z6370,Z1977,Z1977⟩,⟨(R u54 (R Z2755 u50 50) 54),Z7088,(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨Z378,Z4564,Z378,Z378⟩,⟨(R u32 Z1419 32),Z5704,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2144,(R (R Z6598 u61 61) u125 125),Z2144,Z2144⟩,⟨Z2992,(R Z7217 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R Z667 u73 73),Z4929,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1633 32),Z5862,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2328,Z6799,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7451,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z972,Z5330,Z972,Z972⟩,⟨Z1837,(R Z6102 u74 74),Z1837,Z1837⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6950,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3515,Z7597,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3829,Z7792,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z5543,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2013,Z6418,Z2013,Z2013⟩,⟨Z2821,Z7129,Z2821,Z2821⟩⟩,⟨⟨(R u9 Z460 9),Z4736,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1458 96),Z5764,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u74 74),(R (R Z6651 u61 61) u125 125),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3023 u51 51),(R (R Z7236 u74 74) u85 85),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z740,Z5065,Z740,Z740⟩,⟨(R u96 Z1656 96),Z5956,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),(R Z6825 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,Z7484,Z3339,Z3339⟩⟩,⟨⟨Z1016,Z5381,Z1016,Z1016⟩,⟨Z1859,Z6142,Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R Z6980 u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,(R (R Z7622 u61 61) u125 125),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z308,Z3866,Z7820,Z308⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5576,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2038 48),(R Z6466 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u54 Z2852 54),(R (R Z7151 u61 61) u125 125),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4784,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1546 96),Z5791,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2229,Z6724,Z2229,Z2229⟩,⟨Z3074,(R (R (R Z7271 u61 61) u74 74) u125 125),Z3074,Z3074⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5154,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1755,Z6006,Z1755,Z1755⟩,⟨(R u48 Z2410 48),Z6863,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R (R (R Z7511 u61 61) u85 85) u125 125),Z3395,Z3395⟩⟩,⟨⟨Z1041,Z5416,Z1041,Z1041⟩,⟨Z1901,(R Z6202 u74 74),Z1901,Z1901⟩,⟨(R (R Z2650 u50 50) u51 51),Z7016,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3649,(R Z7656 u85 85),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3656,(R Z7661 u85 85),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5427,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1912,(R Z6226 u74 74),Z1912,Z1912⟩,⟨Z2668,(R (R Z7026 u61 61) u125 125),Z2668,Z2668⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3876,(R (R Z7831 u61 61) u125 125),(R (R Z323 u3 3) u5 5)⟩,⟨Z1327,Z5582,Z1327,Z1327⟩,⟨(R u48 Z2047 48),(R Z6478 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2876,(R (R Z7157 u61 61) u125 125),Z2876,Z2876⟩⟩,⟨⟨Z580,Z4799,Z580,Z580⟩,⟨(R u96 Z1557 96),Z5803,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u75 Z2235 75),(R Z6736 u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3086,(R Z7279 u74 74),Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5192,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,(R (R Z6026 u61 61) u125 125),Z1765,Z1765⟩,⟨(R u112 Z2431 112),(R (R Z6883 u61 61) u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,Z7532,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3756,Z7737,(R (R Z163 u2 2) u3 3)⟩,⟨Z1148,Z5479,Z1148,Z1148⟩,⟨Z1951,(R (R Z6346 u61 61) u125 125),Z1951,Z1951⟩,⟨(R u54 (R u49 Z2688 49) 54),(R (R (R Z7052 u61 61) u74 74) u125 125),(R u54 (R u49 Z2688 49) 54),(R u54 (R u49 Z2688 49) 54)⟩⟩,⟨⟨Z350,Z4236,Z350,Z350⟩,⟨(R u89 Z1390 89),Z5669,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u9 Z2090 9),(R (R Z6568 u61 61) u125 125),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2962,(R Z7202 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R u9 Z631 9),Z4860,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1601 96),Z5834,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z6763 u61 61) u74 74) u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3235 u61 61),(R Z7424 u85 85),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5283,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1813,Z6068,Z1813,Z1813⟩,⟨(R u112 Z2477 112),(R Z6913 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3493,(R Z7571 u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,Z7770,(R u65 Z221 65)⟩,⟨Z1194,Z5513,Z1194,Z1194⟩,⟨Z1990,Z6388,Z1990,Z1990⟩,⟨Z2790,(R (R Z7106 u61 61) u125 125),Z2790,Z2790⟩⟩,⟨⟨Z385,Z4620,Z385,Z385⟩,⟨(R u32 Z1431 32),Z5733,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2159,Z6614,Z2159,Z2159⟩,⟨(R Z2997 u121 121),(R Z7223 u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z694,Z4962,Z694,Z694⟩,⟨(R u96 Z1645 96),Z5870,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2343,Z6808,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7460 u61 61) u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z986 u81 81),Z5353,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1845,Z6116,Z1845,Z1845⟩,⟨(R u113 Z2513 113),Z6961,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3525,(R (R Z7604 u61 61) u125 125),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z283,Z3847,Z7799,Z283⟩,⟨(R u96 Z1229 96),Z5557,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2019,Z6434,Z2019,Z2019⟩,⟨Z2832,Z7135,Z2832,Z2832⟩⟩,⟨⟨Z472,Z4752,Z472,Z472⟩,⟨(R u89 Z1504 89),Z5771,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2203,Z6668,Z2203,Z2203⟩,⟨Z3045,(R Z7253 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R Z749 u11 11),Z5092,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5974,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2385 112),Z6844,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3359,Z7492,Z3359,Z3359⟩⟩,⟨⟨Z1023,Z5393,Z1023,Z1023⟩,⟨Z1868,(R (R Z6166 u61 61) u125 125),Z1868,Z1868⟩,⟨(R u113 Z2614 113),Z6998,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3619,(R Z7643 u85 85),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3663,(R (R (R Z7666 u61 61) u85 85) u125 125),(R u65 Z118 65)⟩,⟨Z1101,Z5455,Z1101,Z1101⟩,⟨Z1922,Z6298,Z1922,Z1922⟩,⟨Z2672,(R (R Z7035 u61 61) u125 125),Z2672,Z2672⟩⟩,⟨⟨Z332,Z3881,(R (R Z7850 u61 61) u125 125),Z332⟩,⟨(R u89 Z1337 89),Z5597,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2061 112),(R (R (R Z6489 u61 61) u85 85) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2892 u118 118),(R (R Z7169 u61 61) u125 125),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 Z599 75),Z4807,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1573 32),Z5811,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2248 48),Z6742,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,(R (R (R Z7289 u61 61) u74 74) u125 125),Z3103,Z3103⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5221,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6034 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),Z6892,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,(R (R Z7545 u61 61) u125 125),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z174,Z3761,Z7745,Z174⟩,⟨Z1161,Z5487,Z1161,Z1161⟩,⟨Z1959,Z6352,Z1959,Z1959⟩,⟨(R u113 Z2719 113),Z7075,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z4396,Z354,Z354⟩,⟨(R u89 Z1399 89),Z5681,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u9 Z2102 9),Z6576,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z2970 u50 50),(R Z7208 u74 74),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z654,Z4875,Z654,Z654⟩,⟨(R u96 Z1605 96),Z5848,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2286 112),Z6784,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3257,(R Z7430 u85 85),Z3257,Z3257⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5306,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z6080,Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z6932,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3500,(R (R (R Z7577 u61 61) u85 85) u125 125),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3816,(R (R Z7775 u61 61) u125 125),(R u65 Z233 65)⟩,⟨(R Z1198 u85 85),Z5529,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1995,(R (R Z6400 u61 61) u125 125),Z1995,Z1995⟩,⟨Z2807,(R Z7111 u85 85),Z2807,Z2807⟩⟩,⟨⟨Z395,Z4640,Z395,Z395⟩,⟨(R u96 Z1445 96),Z5746,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,(R (R Z6628 u61 61) u125 125),Z2167,Z2167⟩,⟨Z3002,(R (R Z7228 u74 74) u85 85),Z3002,Z3002⟩⟩,⟨⟨Z706,Z5028,Z706,Z706⟩,⟨(R u96 Z1649 96),(R Z5907 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2347 u125 125),Z6816,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3322,Z7471,Z3322,Z3322⟩⟩,⟨⟨Z993,Z5368,Z993,Z993⟩,⟨Z1851,(R Z6124 u85 85),Z1851,Z1851⟩,⟨(R u113 Z2551 113),(R (R Z6970 u61 61) u125 125),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3566,(R (R Z7611 u61 61) u125 125),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z293,Z3854,(R (R Z7807 u61 61) u125 125),Z293⟩,⟨(R u96 Z1238 96),Z5562,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2024,(R (R Z6448 u61 61) u125 125),Z2024,Z2024⟩,⟨Z2837,Z7142,Z2837,Z2837⟩⟩,⟨⟨(R u75 Z545 75),Z4762,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1522 32),Z5781,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2219 75),(R (R Z6700 u61 61) u125 125),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3049 u121 121),(R Z7259 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u75 Z767 75),Z5109,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5984 u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6852,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3380,(R Z7502 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z1028,Z5401,Z1028,Z1028⟩,⟨Z1873,(R Z6182 u74 74),Z1873,Z1873⟩,⟨Z2626,Z7002,Z2626,Z2626⟩,⟨Z3635,(R Z7648 u85 85),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3672,(R Z7675 u85 85),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u54 Z1114 54),Z5470,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u54 Z1927 54),(R Z6304 u85 85),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2676,(R Z7043 u74 74),Z2676,Z2676⟩⟩,⟨⟨Z340,Z4012,Z340,Z340⟩,⟨Z1348,Z5622,Z1348,Z1348⟩,⟨(R u112 Z2070 112),Z6538,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,(R Z7188 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4818,Z618,Z618⟩,⟨(R u32 Z1577 32),Z5815,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2259 48),(R Z6751 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u54 Z3176 54),(R Z7399 u85 85),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5229,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1797,Z6048,Z1797,Z1797⟩,⟨(R u48 Z2462 48),Z6897,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3458,(R (R Z7551 u61 61) u125 125),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z185,Z3765,Z7750,Z185⟩,⟨Z1167,Z5496,Z1167,Z1167⟩,⟨Z1972,Z6364,Z1972,Z1972⟩,⟨(R u54 Z2749 54),(R (R Z7081 u61 61) u125 125),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z374,Z4516,Z374,Z374⟩,⟨(R u75 Z1403 75),Z5697,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6588,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2986,(R Z7213 u74 74),Z2986,Z2986⟩⟩,⟨⟨Z664,Z4900,Z664,Z664⟩,⟨Z1624,Z5857,Z1624,Z1624⟩,⟨Z2310,Z6790,Z2310,Z2310⟩,⟨Z3262,Z7446,Z3262,Z3262⟩⟩,⟨⟨Z968,Z5318,Z968,Z968⟩,⟨Z1822,Z6096,Z1822,Z1822⟩,⟨(R u112 Z2485 112),Z6943,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3510,Z7594,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z262,Z3823,Z7783,Z262⟩,⟨(R u32 Z1206 32),Z5538,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2006,Z6412,Z2006,Z2006⟩,⟨Z2815,(R Z7116 u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4720,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1452 96),Z5758,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2184 u74 74),Z6648,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3011,(R (R Z7232 u74 74) u85 85),Z3011,Z3011⟩⟩,⟨⟨Z724,Z5058,Z724,Z724⟩,⟨(R u96 Z1653 96),(R (R Z5950 u61 61) u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),(R Z6821 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,Z7477,Z3333,Z3333⟩⟩,⟨⟨Z1010,Z5376,Z1010,Z1010⟩,⟨Z1856,Z6136,Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6976 u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3589,Z7616,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3861,(R (R Z7816 u61 61) u125 125),(R Z298 u66 66)⟩,⟨(R u96 Z1245 96),Z5573,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2028,(R Z6460 u85 85),Z2028,Z2028⟩,⟨(R u54 Z2841 54),Z7146,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R u75 Z558 75),Z4775,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1533 32),Z5786,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2226,(R Z6714 u74 74),Z2226,Z2226⟩,⟨Z3066,(R Z7266 u74 74),Z3066,Z3066⟩⟩,⟨⟨Z777,Z5143,Z777,Z777⟩,⟨Z1749,Z5996,Z1749,Z1749⟩,⟨(R u48 Z2407 48),Z6859,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,(R Z7506 u85 85),Z3392,Z3392⟩⟩,⟨⟨Z1036,Z5413,Z1036,Z1036⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6196 u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2647,(R (R Z7008 u61 61) u125 125),Z2647,Z2647⟩,⟨Z3642,(R Z7652 u85 85),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3710,(R (R (R Z7684 u61 61) u85 85) u125 125),Z158⟩,⟨(R Z1142 u85 85),Z5475,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u54 Z1932 54),Z6328,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2680,(R Z7047 u74 74),Z2680,Z2680⟩⟩,⟨⟨Z346,Z4096,Z346,Z346⟩,⟨(R (R Z1383 u11 11) u25 25),Z5649,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2076 112),Z6548,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2952,(R Z7193 u74 74),Z2952,Z2952⟩⟩,⟨⟨(R u9 Z624 9),Z4839,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1581 32),Z5825,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2269 112),(R Z6756 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3208 u118 118) u125 125),Z7416,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨Z927,Z5263,Z927,Z927⟩,⟨Z1801,(R Z6056 u85 85),Z1801,Z1801⟩,⟨(R u112 Z2473 112),(R (R Z6905 u74 74) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3465,(R (R Z7565 u61 61) u125 125),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3773,(R (R Z7765 u61 61) u125 125),(R Z189 u66 66)⟩,⟨Z1184,Z5504,Z1184,Z1184⟩,⟨Z1978,Z6372,Z1978,Z1978⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7089,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨Z379,Z4576,Z379,Z379⟩,⟨(R u32 Z1420 32),Z5706,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2145,(R (R Z6600 u61 61) u125 125),Z2145,Z2145⟩,⟨(R Z2993 u121 121),(R Z7218 u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z4931,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1636 32),Z5864,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2332,Z6803,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7452 u61 61) u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z979,Z5332,Z979,Z979⟩,⟨Z1839,(R Z6104 u74 74),Z1839,Z1839⟩,⟨(R u113 Z2506 113),Z6951,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3517,Z7598,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3830,(R (R Z7793 u61 61) u125 125),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5547,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z6422,Z2014,Z2014⟩,⟨Z2822,Z7130,Z2822,Z2822⟩⟩,⟨⟨(R u9 Z463 9),Z4737,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1466,Z5765,Z1466,Z1466⟩,⟨(R Z2188 u74 74),(R (R Z6652 u61 61) u125 125),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3031,(R (R (R (R Z7237 u61 61) u74 74) u85 85) u125 125),Z3031,Z3031⟩⟩,⟨⟨(R Z745 u11 11),Z5068,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1657 96),Z5958,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),(R Z6826 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3341,(R (R Z7485 u61 61) u125 125),Z3341,Z3341⟩⟩,⟨⟨Z1017,Z5386,Z1017,Z1017⟩,⟨Z1860,Z6148,Z1860,Z1860⟩,⟨(R u113 Z2604 113),(R (R (R Z6981 u61 61) u85 85) u125 125),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3615,Z7628,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z309,Z3868,Z7821,Z309⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5577,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2039 48),(R Z6467 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u54 Z2853 54),Z7152,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4785,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1547 96),Z5792,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u75 Z2230 75),Z6725,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3075,(R Z7272 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5164,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1760 u66 66),Z6008,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2411 48),(R (R Z6868 u61 61) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,Z7524,Z3397,Z3397⟩⟩,⟨⟨Z1046,Z5417,Z1046,Z1046⟩,⟨Z1905,(R Z6208 u74 74),Z1905,Z1905⟩,⟨(R (R Z2651 u50 50) u51 51),Z7018,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3651,(R Z7657 u85 85),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33930 ok33930)
