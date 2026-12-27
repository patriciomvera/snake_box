import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s24825 : Store4 := (node (node (node (node (node (node (lf 172041) (lf 7600770210677578252312) (lf 172041) (lf 172041)) (node (lf 65424767508503) (lf 9372062999808240975958) (lf 65424767508503) (lf 65424767508503)) (node (lf 50033349713947) (lf 8707628889501600137224) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 1062942977796227114) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 47832447000599) (lf 9371783744745506291740) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 90170758299668) (lf 4228341791) (lf 4228341791)) (node (lf 1826977) (lf 127550328356884) (lf 1826977) (lf 1826977)) (lf 3522841)) (node (node (lf 12081004709) (lf 9372080983420424912926) (lf 12081004709) (lf 12081004709)) (node (lf 57730333745223) (lf 135250735710234) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930605) (lf 1108015258624950292) (lf 68727060930605) (lf 68727060930605)) (lf 3408207)) (node (node (lf 130304007577765) (lf 9371864823832450269238) (lf 130304007577765) (lf 130304007577765)) (node (lf 185823505580115) (lf 1062958374515998790) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 1044925280483311652) (lf 139104664330421) (lf 139104664330421)) (lf 3506557))) (node (node (node (lf 92369178460297) (lf 7896134288639582126104) (lf 92369178460297) (lf 92369178460297)) (node (lf 8120639529) (lf 137449759055994) (lf 8120639529) (lf 8120639529)) (node (lf 6241869853) (lf 9224434961141814099976) (lf 6241869853) (lf 6241869853)) (node (lf 14093889002893577470014) (lf 127550328815684) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 972878685320454280) (lf 6641584558137745408030) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 17247649812) (lf 17114325167) (lf 17114325167)) (node (lf 15638257863) (lf 765703198936973332) (lf 15638257863) (lf 15638257863)) (lf 3260711)) (node (node (lf 57727649128487) (lf 7896134297435675148328) (lf 57727649128487) (lf 57727649128487)) (node (lf 1486246156383649867) (lf 1157562554194542628) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 139104127393965) (lf 891806189405683734) (lf 139104127393965) (lf 139104127393965)) (lf 3318163)) (node (node (lf 11879702699) (lf 9298059835337991585850) (lf 11879702699) (lf 11879702699)) (node (lf 134155184308437) (lf 129753177489490) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204444672183) (lf 1044925280483426340) (lf 140204444672183) (lf 140204444672183)) (lf 6420169578360718196752))) (node (node (node (lf 43432789811215) (lf 7600770212876601507868) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638576050203) (lf 141296371646472) (lf 34638576050203) (lf 34638576050203)) (node (lf 16980353181) (lf 747675608972312590) (lf 16980353181) (lf 16980353181)) (node (lf 2105593) (lf 1126010965704982602) (lf 2105593) (lf 2105593))) (node (node (lf 1302559) (lf 8855247890182446678046) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 17247535126) (lf 1564849) (lf 1564849)) (node (lf 1621361843598065704) (lf 1107978974740693012) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3522861)) (node (node (lf 8560118009301034123400) (lf 9371864818334892130348) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14832738507) (lf 93469293445162) (lf 14832738507) (lf 14832738507)) (node (lf 17114652879) (lf 90165456699418) (lf 17114652879) (lf 17114652879)) (lf 3178861)) (node (node (lf 7583703085) (lf 7600977402648716738632) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215151126) (lf 639585918440816648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955257345633878072) (lf 91264968589350) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7600842263873569800208))) (node (node (node (lf 10035389081661512728584) (lf 8043564128240474112028) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4094074909) (lf 88520216051726) (lf 4094074909) (lf 4094074909)) (node (lf 17114587343) (lf 4563582996) (lf 17114587343) (lf 17114587343)) (lf 3293455)) (node (node (lf 999903581619609742) (lf 8043681222930297585694) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 93469293232154) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 1126008766681628692) (lf 8255266891) (lf 8255266891)) (lf 3547567)) (node (node (lf 1417261) (lf 9371909855430677545006) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 108860308766788) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 747687702660694052) (lf 16175177961) (lf 16175177961)) (lf 3408249)) (node (node (lf 1482805) (lf 9298276018015710412876) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 74771354304520) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 1062942977796112426) (lf 69827243499579) (lf 69827243499579)) (lf 9372026932528314974224)))) (node (node (node (node (lf 565269) (lf 8855148807692109463576) (lf 565269) (lf 565269)) (node (lf 11437512784544570728470) (lf 9372063002007264231514) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 138003542139083) (lf 891787497708224520) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 909835981346619460) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1252047979033067543) (lf 7896134290838605381660) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 141298384551956) (lf 8523341879) (lf 8523341879)) (node (lf 1810593) (lf 137447140966420) (lf 1810593) (lf 1810593)) (lf 3293467)) (node (node (lf 161631833489447) (lf 8855256902879259574312) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502125705) (lf 1157516374705487908) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429788193594314407980) (lf 91262015455254) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227987)) (node (node (lf 15906218149) (lf 8855401025763917086774) (lf 15906218149) (lf 15906218149)) (node (lf 64327403610195) (lf 1126008769299300422) (lf 64327403610195) (lf 64327403610195)) (node (lf 138554908508340) (lf 1125990074983940132) (lf 138554908508340) (lf 138554908508340)) (lf 3408255))) (node (node (node (lf 900812294652559497) (lf 9371909843336049639448) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639129) (lf 88519813021704) (lf 12416639129) (lf 12416639129)) (node (lf 8389369933) (lf 891790796242714638) (lf 8389369933) (lf 8389369933)) (node (lf 17114816759) (lf 137447141425220) (lf 17114816759) (lf 17114816759))) (node (node (lf 50031738724379) (lf 7895963155152276619294) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 141303619682324) (lf 516153) (lf 516153)) (node (lf 1892519) (lf 91264968343572) (lf 1892519) (lf 1892519)) (lf 3506473)) (node (node (lf 89464347826477860678565896) (lf 9298239969427482083368) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 129207314784459) (lf 141298384797734) (lf 129207314784459) (lf 129207314784459)) (node (lf 1135037413930401964) (lf 5503483926) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3473761)) (node (node (lf 96218744414351) (lf 8043735281518988918842) (lf 96218744414351) (lf 96218744414351)) (node (lf 16376365269) (lf 141303753916498) (lf 16376365269) (lf 16376365269)) (node (lf 135805189939383) (lf 1125990074984054820) (lf 135805189939383) (lf 135805189939383)) (lf 8043483056850111528976))) (node (node (node (lf 1216014783430656015) (lf 8855148809891132719132) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11585104751533025091626) (lf 1157559253780561928) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6376087583) (lf 1044913185855406094) (lf 6376087583) (lf 6376087583)) (lf 3252619)) (node (node (lf 34636696870927) (lf 9297978755151535980574) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 127554154201110) (lf 1548449) (lf 1548449)) (node (lf 136905372803241) (lf 5503483924) (lf 136905372803241) (lf 136905372803241)) (lf 3424565)) (node (node (lf 58827831894059) (lf 9298140892434703007788) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523106831) (lf 909820594022334506) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262452797646) (lf 1044926379994693658) (lf 1144046262452797646) (lf 1144046262452797646)) (lf 3441009)) (node (node (lf 11879702701) (lf 9150503904843137646664) (lf 11879702701) (lf 11879702701)) (node (lf 135254830153943) (lf 765686706262409224) (lf 135254830153943) (lf 135254830153943)) (node (lf 9445854497302812229816) (lf 1107976775717650470) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7527109330774125920272))) (node (node (node (lf 9731956873) (lf 7896026204447548293148) (lf 9731956873) (lf 9731956873)) (node (lf 8389107741) (lf 88520216166414) (lf 8389107741) (lf 8389107741)) (node (lf 778329) (lf 127550328324116) (lf 778329) (lf 778329)) (lf 3457297)) (node (node (lf 270361) (lf 8855364983772758523934) (lf 270361) (lf 270361)) (node (lf 179226167279687) (lf 108856349040666) (lf 179226167279687) (lf 179226167279687)) (node (lf 16846266603) (lf 1098989367538040852) (lf 16846266603) (lf 16846266603)) (lf 3260743)) (node (node (lf 11068316686594672508964) (lf 8043618184630142189620) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436465169) (lf 10805198916) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 765702101170208804) (lf 2007157) (lf 2007157)) (lf 3506553)) (node (node (lf 11363716799950966136868) (lf 9298122896727891165262) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711885013) (lf 6272631650169745866760) (lf 16711885013) (lf 16711885013)) (node (lf 13946306040904549089338) (lf 7453376411968333201450) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 6420169582758764707864)))) (node (node (node (node (lf 2751602697) (lf 6862972505321892069400) (lf 2751602697) (lf 2751602697)) (node (lf 1107989974287311014) (lf 9372081028500401651824) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 137453853442267) (lf 1098953083654275080) (lf 137453853442267) (lf 137453853442267)) (node (lf 139105067245805) (lf 1098987168514752580) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48929945346069) (lf 8855419025868775440412) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325111) (lf 4563673108) (lf 12819325111) (lf 12819325111)) (node (lf 2105553) (lf 891802890870751252) (lf 2105553) (lf 2105553)) (lf 3473693)) (node (node (lf 127005875314855) (lf 8043618178033072422952) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443769480) (lf 909817295487451172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788193594314162220) (lf 90164517175318) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3391829)) (node (node (lf 26941189349415) (lf 9150566945342316298294) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 1157552661139882058) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440148023) (lf 9076689887159191650340) (lf 66528440148023) (lf 66528440148023)) (lf 3539327))) (node (node (node (lf 13758734493) (lf 6198817663272125448220) (lf 13758734493) (lf 13758734493)) (node (lf 16711622837) (lf 1157516372826439688) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 1098956382188765198) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099733975230) (lf 1126029657402867780) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1270064576834273307) (lf 6862972508620426952734) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 499761) (lf 141304022384660) (lf 499761) (lf 499761)) (node (lf 1908841) (lf 1125991174495322132) (lf 1908841) (lf 1908841)) (lf 3244331)) (node (node (lf 128104447402149) (lf 7896026213243641315372) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1157536166049300518) (lf 1679437) (lf 1679437)) (node (lf 16175128783) (lf 135247849619478) (lf 16175128783) (lf 16175128783)) (lf 3162467)) (node (node (lf 11745452175) (lf 8855419042361449857082) (lf 11745452175) (lf 11745452175)) (node (lf 48934106587159) (lf 1157560359734657128) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050110474928310) (lf 9224434976534976888868) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 8043492064049366286352))) (node (node (node (lf 113261375783055) (lf 6862945485923151052828) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819325099) (lf 141296773808142) (lf 12819325099) (lf 12819325099)) (node (lf 6375989279) (lf 1125977980356034574) (lf 6375989279) (lf 6375989279)) (lf 3416479)) (node (node (lf 52231030431767) (lf 7600896314765679738910) (lf 52231030431767) (lf 52231030431767)) (node (lf 1450145) (lf 134151224066070) (lf 1450145) (lf 1450145)) (node (lf 1117024664621465768) (lf 135247849619476) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3506491)) (node (node (lf 1342130966965370923) (lf 8043591159733843034158) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12322848423588720623686) (lf 1062942981353209898) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1144046262184165550) (lf 108856349327386) (lf 1144046262184165550) (lf 1144046262184165550)) (lf 3539313)) (node (node (lf 16174686381) (lf 9150548940839411433544) (lf 16174686381) (lf 16174686381)) (node (lf 5973401685) (lf 74772293779464) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979499) (lf 8707773021182350671910) (lf 69827377979499) (lf 69827377979499)) (lf 8043699229632225706000))) (node (node (node (lf 46731190542357) (lf 7527109337371195686940) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 1157554856136638478) (lf 12685058221) (lf 12685058221)) (node (lf 761937) (lf 137447140933652) (lf 761937) (lf 761937)) (lf 3211543)) (node (node (lf 1319065) (lf 8043744273325080887326) (lf 1319065) (lf 1319065)) (node (lf 126457663258823) (lf 141300800765978) (lf 126457663258823) (lf 126457663258823)) (node (lf 1925323) (lf 129749620506644) (lf 1925323) (lf 1925323)) (lf 3244363)) (node (node (lf 97318390292645) (lf 9372026952319524274228) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965201) (lf 141303082745924) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 8560054952304818077732) (lf 68727329169461) (lf 68727329169461)) (lf 3219847)) (node (node (lf 12685058213) (lf 9372026969911710318676) (lf 12685058213) (lf 12685058213)) (node (lf 1794139) (lf 738665111182671880) (lf 1794139) (lf 1794139)) (node (lf 1144052860663447738) (lf 9002902914162754109482) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 6198817661073102192664)))) (node (node (node (node (lf 40133852274697) (lf 9371765728147973521432) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639543) (lf 10805583898) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 8707754990291166740488) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 1044946171204288580) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84628054252200188107194376) (lf 9372026939125384740892) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 108862456250388) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 1062939679260966932) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 126456052433063) (lf 9371783751342576058408) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829979623499) (lf 141298250694692) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104127639725) (lf 1107975676205760534) (lf 139104127639725) (lf 139104127639725)) (lf 3539287)) (node (node (lf 34637770711055) (lf 9372062982216054931510) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327135043605) (lf 1157560357721391178) (lf 64327135043605) (lf 64327135043605)) (node (lf 1684412239320891446) (lf 8707773020082839044132) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7895891089861657165840))) (node (node (node (lf 13691617436) (lf 6715326497336932417564) (lf 13691617436) (lf 13691617436)) (node (lf 9150418326558640242840) (lf 891801246032773128) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16980353237) (lf 1044913185855062030) (lf 16980353237) (lf 16980353237)) (node (lf 1056889) (lf 1044943972181098566) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069845) (lf 9297942726354516951070) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056817) (lf 141298384551958) (lf 1056817) (lf 1056817)) (node (lf 66527500509225) (lf 93463991631892) (lf 66527500509225) (lf 66527500509225)) (lf 3391789)) (node (node (lf 128104447385737) (lf 8043618180232095678508) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052440094493458500) (lf 1157559255793827878) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16174932143) (lf 747687700647411738) (lf 16174932143) (lf 16174932143)) (lf 3309923)) (node (node (lf 3288719401) (lf 9298239979323086733370) (lf 3288719401) (lf 3288719401)) (node (lf 47834326425623) (lf 1126029660020228204) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295481) (lf 8707628905994274553894) (lf 66528440295481) (lf 66528440295481)) (lf 6862963493724590800912))) (node (node (node (lf 26939175854089) (lf 9297933718055750565916) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124085) (lf 747686058359308302) (lf 4094124085) (lf 4094124085)) (node (lf 17114587355) (lf 1745010708) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 104464343359630) (lf 8855274911780210950174) (lf 104464343359630) (lf 104464343359630)) (node (lf 46734412161093) (lf 90170758299674) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 1044943972181000212) (lf 1925227) (lf 1925227)) (lf 3440961)) (node (node (lf 1053944579064430763) (lf 9297996778346138517550) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13893198023) (lf 1125993376136511530) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132188991536) (lf 134148203773978) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3252619)) (node (node (lf 1499317) (lf 9371900864724097204300) (lf 1499317) (lf 1499317)) (node (lf 8120901705) (lf 765686706262425608) (lf 8120901705) (lf 8120901705)) (node (lf 68727732002875) (lf 891806189405896746) (lf 68727732002875) (lf 68727732002875)) (lf 8043735258429244735504))) (node (node (node (lf 5704491029) (lf 8043618171436002656284) (lf 5704491029) (lf 5704491029)) (node (lf 16980091053) (lf 1157562552718147598) (lf 16980091053) (lf 16980091053)) (node (lf 1827037) (lf 4563615764) (lf 1827037) (lf 1827037)) (lf 3375385)) (node (node (lf 1315079681447624741) (lf 9371927861033094037534) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 48933166964805) (lf 129753177489434) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772246187) (lf 1062977062656868372) (lf 15772246187) (lf 15772246187)) (lf 3391821)) (node (node (lf 130303739125925) (lf 7822320307239519846454) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432081) (lf 1157536168196784198) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 9224137738959569895460) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3391869)) (node (node (lf 1098981675520925860) (lf 9298140915524447191126) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626341195851) (lf 9224119709167897591816) (lf 67626341195851) (lf 67626341195851)) (node (lf 2072701) (lf 9002920928561263624234) (lf 2072701) (lf 2072701)) (lf 6715326495137909162008))))) (node (node (node (node (node (lf 303113) (lf 7822131139562495524888) (lf 303113) (lf 303113)) (node (lf 34638307581975) (lf 9150666044325327929434) (lf 34638307581975) (lf 34638307581975)) (node (lf 67626072694811) (lf 9002776794681489833992) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366109) (lf 1098971775352061994) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 47832447049751) (lf 8043681221830785957916) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 90168610816020) (lf 8523341883) (lf 8523341883)) (node (lf 1810649) (lf 129749620047892) (lf 1810649) (lf 1810649)) (lf 3195163)) (node (node (lf 1368103) (lf 7379517376979811090472) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 141303753916442) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 1126029657402867732) (lf 62129722466349) (lf 62129722466349)) (lf 3457359)) (node (node (lf 15906250925) (lf 7896161326730020814902) (lf 15906250925) (lf 15906250925)) (node (lf 185823505596499) (lf 1157554859894734918) (lf 185823505596499) (lf 185823505596499)) (node (lf 138555110105300) (lf 1062939679261229092) (lf 138555110105300) (lf 138555110105300)) (lf 3539325))) (node (node (node (lf 109961364504713) (lf 8043708241229526974488) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639513) (lf 725157614459142152) (lf 8120639513) (lf 8120639513)) (node (lf 6241820749) (lf 78067070566414) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 129749620506692) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 972878685320454280) (lf 6715371534432717832222) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 141302814277652) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 91264028819476) (lf 15638257831) (lf 15638257831)) (lf 3309863)) (node (node (lf 57728185999399) (lf 9371909852132142661672) (lf 57728185999399) (lf 57728185999399)) (node (lf 1486246157188956235) (lf 765703206922960934) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1135039063399416012) (lf 93463991631894) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3375457)) (node (node (lf 11879702695) (lf 8043699252721969889338) (lf 11879702695) (lf 11879702695)) (node (lf 14765719765) (lf 141303082745938) (lf 14765719765) (lf 14765719765)) (node (lf 136905775440055) (lf 1062939679261343780) (lf 136905775440055) (lf 136905775440055)) (lf 6862891436130552741904))) (node (node (node (lf 43433863553039) (lf 7822131141761518780444) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624193450027) (lf 1157552656710696968) (lf 67624193450027) (lf 67624193450027)) (node (lf 6376087639) (lf 891790796243107854) (lf 6376087639) (lf 6376087639)) (node (lf 2105585) (lf 1126029657402867794) (lf 2105585) (lf 2105585))) (node (node (lf 17044242358287) (lf 6863008537417445982238) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 141300532297750) (lf 1564833) (lf 1564833)) (node (lf 132506789404873) (lf 1125993373518610452) (lf 132506789404873) (lf 132506789404873)) (lf 3359023)) (node (node (lf 8560118009301034107016) (lf 8855364991469339918380) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906480331) (lf 141298653233194) (lf 15906480331) (lf 15906480331)) (node (lf 17114652847) (lf 1125990074983677978) (lf 17114652847) (lf 17114652847)) (lf 3244397)) (node (node (lf 3288670225) (lf 7822338331533634011208) (lf 3288670225) (lf 3288670225)) (node (lf 135804250415303) (lf 639585919380340744) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554793) (lf 1044926379994939430) (lf 136905775554793) (lf 136905775554793)) (lf 7895990169053459496976))) (node (node (node (lf 10035389090458612408334) (lf 6862999529118679597084) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8389107765) (lf 891801246435426318) (lf 8389107765) (lf 8389107765)) (node (lf 14966972575) (lf 108856348950548) (lf 14966972575) (lf 14966972575)) (lf 3375377)) (node (node (lf 1318945) (lf 8043699237328807100446) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 141298653020186) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255266859) (lf 111056177938452) (lf 8255266859) (lf 8255266859)) (lf 3293509)) (node (node (lf 59926672416811) (lf 9372026949020989390894) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893165199) (lf 141300532297796) (lf 13893165199) (lf 13893165199)) (node (lf 16175177905) (lf 7305658340891777351716) (lf 16175177905) (lf 16175177905)) (lf 3424633)) (node (node (lf 33538661720085) (lf 9372062994310682837068) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384969) (lf 891787497707880456) (lf 14564384969) (lf 14564384969)) (node (lf 67627146502203) (lf 1098971775351947306) (lf 67627146502203) (lf 67627146502203)) (lf 9372062961325334003728)))) (node (node (node (node (lf 565285) (lf 9150296712871999160344) (lf 565285) (lf 565285)) (node (lf 12819292327) (lf 9372081016405773746266) (lf 12819292327) (lf 12819292327)) (node (lf 138003676356811) (lf 909801896486141960) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658288700) (lf 108857154650180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252047979033116695) (lf 8043708243428550230044) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228243487) (lf 93461307203604) (lf 4228243487) (lf 4228243487)) (node (lf 1777873) (lf 747687700647411732) (lf 1777873) (lf 1777873)) (lf 3375389)) (node (node (lf 161631833538599) (lf 9150404808059149271080) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595147913) (lf 90170758561828) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429734148749316948012) (lf 4563615766) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3277139)) (node (node (lf 15906349229) (lf 9150548930943806783542) (lf 15906349229) (lf 15906349229)) (node (lf 48933972369429) (lf 1157562556476244038) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 7453376408669798318116) (lf 2023543) (lf 2023543)) (lf 3441023))) (node (node (node (lf 11611119761) (lf 9372026936926361485336) (lf 11611119761) (lf 11611119761)) (node (lf 16711622839) (lf 141296371154952) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 909805195020632078) (lf 6241755165) (lf 6241755165)) (node (lf 140204578889919) (lf 1062977062656868420) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 50031738740763) (lf 8043537107742221467678) (lf 50031738740763) (lf 50031738740763)) (node (lf 516145) (lf 135250735710228) (lf 516145) (lf 516145)) (node (lf 16577781959) (lf 1044926379994693652) (lf 16577781959) (lf 16577781959)) (lf 3522857)) (node (node (lf 97318121824421) (lf 9372026945722454507560) (lf 97318121824421) (lf 97318121824421)) (node (lf 128656686547147) (lf 891803996489564198) (lf 128656686547147) (lf 128656686547147)) (node (lf 17114734827) (lf 127550328700950) (lf 17114734827) (lf 17114734827)) (lf 3490145)) (node (node (lf 11745452199) (lf 8043744288718243676218) (lf 11745452199) (lf 11745452199)) (node (lf 134155184308437) (lf 141304022384722) (lf 134155184308437) (lf 134155184308437)) (node (lf 1144050661371723990) (lf 9076843009546522525732) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 6862900443329807499280))) (node (node (node (lf 1216014783430770703) (lf 9150296715071022415900) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11585104751533025091610) (lf 1125988426656464904) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8523604055) (lf 1062927584633323534) (lf 8523604055) (lf 8523604055)) (lf 3285391)) (node (node (lf 52228882915343) (lf 9371765731446508404766) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 141302814277654) (lf 2105533) (lf 2105533)) (node (lf 132506789159081) (lf 127550328700948) (lf 132506789159081) (lf 132506789159081)) (lf 3359031)) (node (node (lf 1342104577880981547) (lf 9372026947921477763116) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 52232104534087) (lf 1157536166317735978) (lf 52232104534087) (lf 52232104534087)) (node (lf 1144046262452797614) (lf 1062940778772611098) (lf 1144046262452797614) (lf 1144046262452797614)) (lf 3457393)) (node (node (lf 11879702697) (lf 9298077857433082495048) (lf 11879702697) (lf 11879702697)) (node (lf 135254427492550) (lf 74771354255368) (lf 135254427492550) (lf 135254427492550)) (node (lf 9445854497302006923448) (lf 1125991174495567910) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 8043618164838932889616))) (node (node (node (lf 7674638256168252850312) (lf 8043600157037493141532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107381) (lf 141296774299662) (lf 12685107381) (lf 12685107381)) (node (lf 778321) (lf 129749620015124) (lf 778321) (lf 778321)) (lf 3490065)) (node (node (lf 270353) (lf 9298086841542593069086) (lf 270353) (lf 270353)) (node (lf 179226167328839) (lf 108862456250394) (lf 179226167328839) (lf 179226167328839)) (node (lf 15906726091) (lf 1107996566926999572) (lf 15906726091) (lf 15906726091)) (lf 3293511)) (node (node (lf 11068532865974057410602) (lf 7527172400960118521908) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5436448785) (lf 17247649860) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 7305676355290286866468) (lf 68727597867093) (lf 68727597867093)) (lf 3539321)) (node (node (lf 11363716799950966136852) (lf 9371909873022863589454) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711885001) (lf 738665110243147784) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140459) (lf 891806190211219498) (lf 140204713140459) (lf 140204713140459)) (lf 6862891440528599253016)))) (node (node (node (node (lf 4899086345) (lf 7600842268271616311320) (lf 4899086345) (lf 4899086345)) (node (lf 1515577) (lf 88519813898248) (lf 1515577) (lf 1515577)) (node (lf 1126021967399051466) (lf 1107960283043233800) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 139105067245789) (lf 1107994367903711300) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84626873552489231146975240) (lf 9150566931048665137180) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819325103) (lf 10805084180) (lf 12819325103) (lf 12819325103)) (node (lf 1712289) (lf 909817289648668692) (lf 1712289) (lf 1712289)) (lf 3490077)) (node (node (lf 100067236446375) (lf 8855274917277769089064) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044953874766045320) (lf 1157536165915082788) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 132507057873101) (lf 891802890870751254) (lf 132507057873101) (lf 132507057873101)) (lf 3424597)) (node (node (lf 26941189349391) (lf 9298140897932261146678) (lf 26941189349391) (lf 26941189349391)) (node (lf 46734814781461) (lf 1062960573539254346) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 9224263839749136498724) (lf 69826975031351) (lf 69826975031351)) (lf 6346364587667236257808))) (node (node (node (lf 11544002704) (lf 6346391615862070296604) (lf 11544002704) (lf 11544002704)) (node (lf 12416524441) (lf 765700456466169864) (lf 12416524441) (lf 12416524441)) (node (lf 16980353243) (lf 1107963581577723918) (lf 16980353243) (lf 16980353243)) (node (lf 2105473) (lf 1108019656671526980) (lf 2105473) (lf 2105473))) (node (node (lf 1270064576834289691) (lf 7895990176750040891422) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1056829) (lf 17247191062) (lf 1056829) (lf 1056829)) (node (lf 66528037642313) (lf 93463052107796) (lf 66528037642313) (lf 66528037642313)) (lf 3260715)) (node (node (lf 128104447402121) (lf 9371765739143089799212) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162635) (lf 141298384912422) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175128751) (lf 137447141310486) (lf 16175128751) (lf 16175128751)) (lf 3195235)) (node (node (lf 11745419407) (lf 9150566947541339553850) (lf 11745419407) (lf 11745419407)) (node (lf 48934106488855) (lf 1157562558757945448) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 9224471005331995918372) (lf 2039929) (lf 2039929)) (lf 8855148803294062952464))) (node (node (node (lf 927837191354318991) (lf 8043537106642709839900) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16845889723) (lf 88520215707662) (lf 16845889723) (lf 16845889723)) (node (lf 8523603999) (lf 891790797048430606) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 86441664369572614550798358) (lf 7822257243650597011486) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105521) (lf 141303753916438) (lf 2105521) (lf 2105521)) (node (lf 1080992019110232232) (lf 137447141310484) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3350935)) (node (node (lf 102816082665643) (lf 7896026214343152943150) (lf 102816082665643) (lf 102816082665643)) (node (lf 12322848423588720590862) (lf 1157554858015686698) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1144042963649282222) (lf 111055641018394) (lf 1144042963649282222) (lf 1144042963649282222)) (lf 3178869)) (node (node (lf 11879653521) (lf 9371909869724328706120) (lf 11879653521) (lf 11879653521)) (node (lf 5973401625) (lf 1062924286098046984) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979483) (lf 9224281855247157641254) (lf 69827377979483) (lf 69827377979483)) (lf 9298077826646756917264))) (node (node (node (lf 3556974613) (lf 7600896313666168111132) (lf 3556974613) (lf 3556974613)) (node (lf 12685058205) (lf 1107974028549603342) (lf 12685058205) (lf 12685058205)) (node (lf 1056861) (lf 90162369609748) (lf 1056861) (lf 1056861)) (lf 3277079)) (node (node (lf 1319057) (lf 8855419026968287068190) (lf 1319057) (lf 1319057)) (node (lf 126458200129735) (lf 10805198874) (lf 126458200129735) (lf 126458200129735)) (node (lf 1925291) (lf 134148203888660) (lf 1925291) (lf 1925291)) (lf 3260747)) (node (node (lf 130304007577771) (lf 7896044233139708969014) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948559) (lf 141303619682372) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768852) (lf 8707628904894762926116) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3244411)) (node (node (lf 16443154597) (lf 9372081013107238862932) (lf 16443154597) (lf 16443154597)) (node (lf 67626206978075) (lf 747672309497905160) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052860663316666) (lf 9076689890457726533674) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 6346391613663047041048)))) (node (node (node (node (lf 40134926082057) (lf 7600896311467144855576) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639449) (lf 91270270689318) (lf 3825639449) (lf 3825639449)) (node (lf 6241869909) (lf 8707773004689676255240) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513899808129212) (lf 1062960569982206020) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101165808427144) (lf 9372080982320913285148) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819292319) (lf 111061479538708) (lf 12819292319) (lf 12819292319)) (node (lf 1917158) (lf 1098968476816801812) (lf 1917158) (lf 1917158)) (lf 3162407)) (node (node (lf 1384489) (lf 7527172394363048755240) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 1157552658589745188) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091597) (lf 1125990074983677974) (lf 139104396091597) (lf 139104396091597)) (lf 3211609)) (node (node (lf 11142112670088899674126) (lf 9372080996614564446262) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 102762089264516544363790356) (lf 1126010968322555978) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1684415537855774774) (lf 9002920925262728740900) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 8043465042451602014224))) (node (node (node (lf 112161730035856) (lf 6862900449926877265948) (lf 112161730035856) (lf 112161730035856)) (node (lf 1531963) (lf 1157533965012746248) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 738668408778031118) (lf 14832803997) (lf 14832803997)) (node (lf 1056881) (lf 1098987168514850886) (lf 1056881) (lf 1056881))) (node (node (lf 10478164998020239958042) (lf 6862999530218191224862) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 93469293232150) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1621361844068098120) (lf 1044928579017981972) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3440941)) (node (node (lf 128105521160329) (lf 7527172396562072010796) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802504266) (lf 1157560355305472038) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 17114685647) (lf 90164517175322) (lf 17114685647) (lf 17114685647)) (lf 3342691)) (node (node (lf 3288719377) (lf 9298276008120105762874) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003799) (lf 1157562559026380908) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306077785) (lf 9224137740059081523238) (lf 66528306077785) (lf 66528306077785)) (lf 7895981161854204739600))) (node (node (node (lf 44531361898505) (lf 6715398554930970476572) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124077) (lf 1157516373229092878) (lf 4094124077) (lf 4094124077)) (node (lf 14967070879) (lf 90162369576980) (lf 14967070879) (lf 14967070879)) (lf 3383707)) (node (node (lf 122056529404046) (lf 9150422816960100646942) (lf 122056529404046) (lf 122056529404046)) (node (lf 5704851525) (lf 91262015512602) (lf 5704851525) (lf 5704851525)) (node (lf 8255283307) (lf 1062958370958917652) (lf 8255283307) (lf 8255283307)) (lf 3473729)) (node (node (lf 128654538801323) (lf 9371783754641110941742) (lf 128654538801323) (lf 128654538801323)) (node (lf 113813078204559) (lf 1157562554597195818) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132188794928) (lf 135247849619482) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3277175)) (node (node (lf 1532085) (lf 9150566957436944203852) (lf 1532085) (lf 1532085)) (node (lf 5973286937) (lf 74771354271752) (lf 5973286937) (lf 5973286937)) (node (lf 68727731871803) (lf 909820588183814186) (lf 68727731871803) (lf 68727731871803)) (lf 8043744265628499492880))) (node (node (node (lf 5704687637) (lf 8855274910680699322396) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 10804707348) (lf 1564735) (lf 1564735)) (node (lf 1827033) (lf 108856348983316) (lf 1827033) (lf 1827033)) (lf 3408153)) (node (node (lf 99517413531813) (lf 9298239963929923944478) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 141303082745882) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1108013059601661972) (lf 1941613) (lf 1941613)) (lf 3457357)) (node (node (lf 130304812884139) (lf 8855337975369133785142) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174948553) (lf 108862456348742) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 891802890871013412) (lf 139104933028053) (lf 139104933028053)) (lf 3416479)) (node (node (lf 1499191) (lf 9371927891819419615318) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 765686708007419912) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732084845) (lf 9076707904856236048426) (lf 68727732084845) (lf 68727732084845)) (lf 6862900447727854010392))))) (node (node (node (node (node (lf 565257) (lf 7895918115857467949080) (lf 565257) (lf 565257)) (node (lf 65425170161703) (lf 9298239996915272777818) (lf 65425170161703) (lf 65425170161703)) (node (lf 67626072629275) (lf 9076563770976462258184) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366077) (lf 1107978974741020714) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1252030385236410391) (lf 8043699236229295472668) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228309039) (lf 91262015512596) (lf 4228309039) (lf 4228309039)) (node (lf 1810641) (lf 134148203429908) (lf 1810641) (lf 1810641)) (lf 3244315)) (node (node (lf 1324087980348211239) (lf 7896026211044618059816) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57730333745221) (lf 137449758998554) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792233005) (lf 1126034055449444372) (lf 68726792233005) (lf 68726792233005)) (lf 3162451)) (node (node (lf 12684992677) (lf 9371900852629469298742) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 1107994370789785670) (lf 1744981) (lf 1744981)) (node (lf 138555110105268) (lf 1098968476817063972) (lf 138555110105268) (lf 138555110105268)) (lf 3359103))) (node (node (node (lf 109962438246537) (lf 7896161310237346398232) (lf 109962438246537) (lf 109962438246537)) (node (lf 12416639157) (lf 1157503178686709768) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 738668406630416398) (lf 8389369941) (lf 8389369941)) (node (lf 14093889002893577273406) (lf 134148203888708) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 32437673631771) (lf 6862945487022662680606) (lf 32437673631771) (lf 32437673631771)) (node (lf 9371806279240076607646) (lf 129753177489428) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2023655) (lf 891803990382395412) (lf 2023655) (lf 2023655)) (lf 3326247)) (node (node (lf 57727112241161) (lf 9298140890235679752232) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486246157188972619) (lf 1157518573862993958) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1135039063399415980) (lf 108856349327382) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3408225)) (node (node (lf 11879702671) (lf 9298077849736501100602) (lf 11879702671) (lf 11879702671)) (node (lf 134155184308437) (lf 141303619682386) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775308983) (lf 1098968476817178660) (lf 136905775308983) (lf 136905775308983)) (lf 7526974222785304559632))) (node (node (node (lf 43433863667727) (lf 7895918118056491204636) (lf 43433863667727) (lf 43433863667727)) (node (lf 67624193450011) (lf 1157554855733985288) (lf 67624193450011) (lf 67624193450011)) (node (lf 6376087631) (lf 909805195021025294) (lf 6376087631) (lf 6376087631)) (lf 3187075)) (node (node (lf 34636696870935) (lf 7896026205547059920926) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105535) (lf 141300800765974) (lf 2105535) (lf 2105535)) (node (lf 128108608430249) (lf 108856349327380) (lf 128108608430249) (lf 128108608430249)) (lf 3457327)) (node (node (lf 1400875) (lf 9298086849239174463532) (lf 1400875) (lf 1400875)) (node (lf 1062970472298815690) (lf 891806195512819754) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15503843503) (lf 91264028819482) (lf 15503843503) (lf 15503843503)) (lf 3285391)) (node (node (lf 7583703081) (lf 8043699260418551283784) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568621101254) (lf 74768535683080) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905775456441) (lf 1062940778772856870) (lf 136905775456441) (lf 136905775456441)) (lf 7896026197850478526480))) (node (node (node (lf 82209907429036952849072136) (lf 8043591149838238384156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094009373) (lf 1157533965415399438) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 111055640641556) (lf 17114587295) (lf 17114587295)) (lf 3408145)) (node (node (lf 270367) (lf 9371864810638310735902) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 10805084186) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7181262891) (lf 1044946171204288532) (lf 7181262891) (lf 7181262891)) (lf 3162439)) (node (node (lf 59926403964965) (lf 9372062977818008420398) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 141300800766020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16174948529) (lf 7453232293481722200100) (lf 16174948529) (lf 16174948529)) (lf 3449251)) (node (node (lf 64324987297813) (lf 9372081008709192351820) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711885015) (lf 1044909887320178696) (lf 16711885015) (lf 16711885015)) (node (lf 13946306041455445885018) (lf 1107978974740906026) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 9372080975723843518480)))) (node (node (node (node (lf 1122313) (lf 9297870665461944008728) (lf 1122313) (lf 1122313)) (node (lf 16577454263) (lf 9298276037806919712880) (lf 16577454263) (lf 16577454263)) (node (lf 1126021967399051466) (lf 74772294172680) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 114852675792889672121417788) (lf 1044943972181000260) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253401) (lf 8043735265026314502172) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 93469293232148) (lf 8523341871) (lf 8523341871)) (node (lf 2105561) (lf 765702099425329172) (lf 2105561) (lf 2105561)) (lf 3391773)) (node (node (lf 100617059377319) (lf 9371765736944066543656) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874766045382) (lf 141298250580004) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 110016824881924623630434348) (lf 747687700647411734) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3293523)) (node (node (lf 8707709976289488486564) (lf 9298122883533751631926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327672045651) (lf 141300800831562) (lf 64327672045651) (lf 64327672045651)) (node (lf 69827109511255) (lf 891802891676336164) (lf 69827109511255) (lf 69827109511255)) (lf 3473791))) (node (node (node (lf 13758603409) (lf 9372062965723380514840) (lf 13758603409) (lf 13758603409)) (node (lf 12416622761) (lf 88519813054472) (lf 12416622761) (lf 12416622761)) (node (lf 8389369885) (lf 78070828662798) (lf 8389369885) (lf 8389369885)) (node (lf 17114816703) (lf 1108013059601662020) (lf 17114816703) (lf 17114816703))) (node (node (lf 1270046982769180699) (lf 6862963501421172195358) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1056831) (lf 141303753916436) (lf 1056831) (lf 1056831)) (node (lf 16577781927) (lf 1062940778772611092) (lf 16577781927) (lf 16577781927)) (lf 3162411)) (node (node (lf 101716168335525) (lf 9298275998224501112872) (lf 101716168335525) (lf 101716168335525)) (node (lf 128657491853515) (lf 1157533967026012198) (lf 128657491853515) (lf 128657491853515)) (node (lf 16175161519) (lf 129749620391958) (lf 16175161519) (lf 16175161519)) (lf 3514795)) (node (node (lf 105015105904783) (lf 9298122885732774887482) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 1157554862176436328) (lf 1761367) (lf 1761367)) (node (lf 1144050661371723958) (lf 9003074047650059616292) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 7600770206279531741200))) (node (node (node (lf 95668115996815) (lf 9297870667660967264284) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107371) (lf 1157562552315494408) (lf 12685107371) (lf 12685107371)) (node (lf 6376054815) (lf 1098956382189158414) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 52231030431771) (lf 7379535385880762466334) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 129753177489430) (lf 1515681) (lf 1515681)) (node (lf 136904835670185) (lf 129749620391956) (lf 136904835670185) (lf 136904835670185)) (lf 3359035)) (node (node (lf 1342130966160048171) (lf 9298276000423524368428) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 43435743043599) (lf 141298653347882) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080992568866095278) (lf 1098969576328445978) (lf 1080992568866095278) (lf 1080992568866095278)) (lf 3482023)) (node (node (lf 16174686383) (lf 9371864833728054919240) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568621101254) (lf 891787497707831304) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854496202495295672) (lf 891803991187963942) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 9297996761853464100880))) (node (node (node (lf 1946361877) (lf 9371765730346996776988) (lf 1946361877) (lf 1946361877)) (node (lf 12685107373) (lf 1044923633766301710) (lf 12685107373) (lf 12685107373)) (node (lf 1056863) (lf 134148203397140) (lf 1056863) (lf 1056863)) (lf 3522833)) (node (node (lf 1319071) (lf 7896161313535881281566) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 108860308766746) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 1126010965704917012) (lf 15906726059) (lf 15906726059)) (lf 3342663)) (node (node (lf 11068532865973856059428) (lf 9371864822732938641460) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7583965257) (lf 141302814277700) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 7453250307880231714852) (lf 68727597867061) (lf 68727597867061)) (lf 3187075)) (node (node (lf 93091568025198314593222676) (lf 9150548947436481200212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564270233) (lf 7305649318299359805448) (lf 14564270233) (lf 14564270233)) (node (lf 139105067032763) (lf 8560181056392919564330) (lf 139105067032763) (lf 139105067032763)) (lf 7600761203478323494936)))) (node (node (node (node (lf 2751668233) (lf 8043564126041450856472) (lf 2751668233) (lf 2751668233)) (node (lf 3825655861) (lf 88520216551438) (lf 3825655861) (lf 3825655861)) (node (lf 137453719216330) (lf 1125974681821151240) (lf 137453719216330) (lf 137453719216330)) (node (lf 139105067245757) (lf 1126008766681628740) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107210772) (lf 9298140883638609985564) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 8657600532) (lf 12819325087) (lf 12819325087)) (node (lf 9445732885817342951584) (lf 90165456699412) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359007)) (node (node (lf 126455515512999) (lf 9150422822457658785832) (lf 126455515512999) (lf 126455515512999)) (node (lf 1663051) (lf 90165456699425) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 909817289648668694) (lf 132507057873069) (lf 132507057873069)) (lf 3359063)) (node (node (lf 34637770743847) (lf 9150666024534118629430) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327135158293) (lf 1157554860163170378) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537923154006) (lf 909817290185850916) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 6420151563962208682000))) (node (node (node (lf 13691486352) (lf 6420178592157042720796) (lf 13691486352) (lf 13691486352)) (node (lf 16711622825) (lf 88519813398536) (lf 16711622825) (lf 16711622825)) (node (lf 14832853149) (lf 78069889187854) (lf 14832853149) (lf 14832853149)) (node (lf 1056895) (lf 1126034055449444420) (lf 1056895) (lf 1056895))) (node (node (lf 1286173) (lf 8043564129339985739806) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 90170758299670) (lf 466993) (lf 466993)) (node (lf 66528037642281) (lf 891806189405683732) (lf 66528037642281) (lf 66528037642281)) (lf 3309867)) (node (node (lf 97318121808009) (lf 7379535393577343860780) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710789) (lf 1157552658723962918) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114734799) (lf 111056177938454) (lf 17114734799) (lf 17114734799)) (lf 3228003)) (node (node (lf 12819226767) (lf 9298140900131284402234) (lf 12819226767) (lf 12819226767)) (node (lf 65427317907539) (lf 1157559260491448428) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 9224480012531250675748) (lf 66528440393833) (lf 66528440393833)) (lf 9297870661063897497616))) (node (node (node (lf 113261375897743) (lf 6862963500321660567580) (lf 113261375897743) (lf 113261375897743)) (node (lf 16845856939) (lf 141296773840910) (lf 16845856939) (lf 16845856939)) (node (lf 14967070935) (lf 909805195557945358) (lf 14967070935) (lf 14967070935)) (lf 3482023)) (node (node (lf 86441664369572614550798350) (lf 7896044219945569435678) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 137449758998550) (lf 2105505) (lf 2105505)) (node (lf 1117020816129196200) (lf 909835981346619412) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3375425)) (node (node (lf 129205167055019) (lf 9150404811357684154414) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448523) (lf 1157559256062263338) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 5503483930) (lf 1974385) (lf 1974385)) (lf 3277173)) (node (node (lf 16174686377) (lf 9298239987019668127816) (lf 16174686377) (lf 16174686377)) (node (lf 8120901717) (lf 1098953083653881864) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 1098969576328806438) (lf 69827377979451) (lf 69827377979451)) (lf 9371864802941729341456))) (node (node (node (lf 46732801155093) (lf 7822257242551085383708) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091061) (lf 1157560353694859278) (lf 16980091061) (lf 16980091061)) (node (lf 1056857) (lf 91262015455252) (lf 1056857) (lf 1056857)) (lf 3293463)) (node (node (lf 1351717) (lf 9150566932148176764958) (lf 1351717) (lf 1351717)) (node (lf 126458200178887) (lf 17247649818) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846250187) (lf 135247849734164) (lf 16846250187) (lf 16846250187)) (lf 3293515)) (node (node (lf 103915460059301) (lf 8043618185729653817398) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432137) (lf 141303753916484) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 9002776810074652622884) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3277179)) (node (node (lf 134702591025317) (lf 8855419057754612645974) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232909905995) (lf 7453232278088559411208) (lf 52232909905995) (lf 52232909905995)) (node (lf 1135045110511911098) (lf 909820588720734250) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 6420178589958019465240)))) (node (node (node (node (lf 110512261177481) (lf 8043618169236979400728) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639541) (lf 141303082745889) (lf 8120639541) (lf 8120639541)) (node (lf 6241869901) (lf 9224281838754483224584) (lf 6241869901) (lf 6241869901)) (node (lf 9445872510601273245884) (lf 1098989367538040900) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 118757994471560) (lf 6346436652957855711262) (lf 118757994471560) (lf 118757994471560)) (node (lf 17114325175) (lf 141300800765972) (lf 17114325175) (lf 17114325175)) (node (lf 1908967) (lf 1107975676205760532) (lf 1908967) (lf 1908967)) (lf 3211559)) (node (node (lf 22542605918217) (lf 7896107275837910876200) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519692063703115) (lf 1157560355171254308) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 139104396091565) (lf 91264028819478) (lf 139104396091565) (lf 139104396091565)) (lf 3359067)) (node (node (lf 11142112670088899641358) (lf 7527172404258653405242) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 102762974726246480931749908) (lf 1157562556744679498) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204444672231) (lf 9076707901557701165092) (lf 140204444672231) (lf 140204444672231)) (lf 5829873768000938803216))) (node (node (node (lf 1171471) (lf 7379409283991684235292) (lf 1171471) (lf 1171471)) (node (lf 33539064422427) (lf 909815644542287880) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980353229) (lf 7305649321597894688782) (lf 16980353229) (lf 16980353229)) (node (lf 2105599) (lf 9076843028238220197958) (lf 2105599) (lf 2105599))) (node (node (lf 10478164998020239958036) (lf 7600869293167915466782) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564861) (lf 141298653020182) (lf 1564861) (lf 1564861)) (node (lf 1621361844068098088) (lf 1062942977795899412) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457325)) (node (node (lf 6789194545579406164104) (lf 8043699245025388494892) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12249124504285802504260) (lf 1157562554328760358) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 17114685615) (lf 891802890870751258) (lf 17114685615) (lf 17114685615)) (lf 3211625)) (node (node (lf 7583703087) (lf 9372062984415078187066) (lf 7583703087) (lf 7583703087)) (node (lf 65426780905495) (lf 1157560360539963508) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950812216) (lf 891803990382641190) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043555114444149587984))) (node (node (node (lf 44533509398537) (lf 6862972507520915324956) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094124061) (lf 765700456868823054) (lf 4094124061) (lf 4094124061)) (node (lf 17114587351) (lf 91262015422484) (lf 17114587351) (lf 17114587351)) (lf 3211535)) (node (node (lf 122058542678175) (lf 9297996769550045495326) (lf 122058542678175) (lf 122058542678175)) (node (lf 5704884293) (lf 91270269943834) (lf 5704884293) (lf 5704884293)) (node (lf 7315742795) (lf 1098987168514752532) (lf 7315742795) (lf 7315742795)) (lf 3506497)) (node (node (lf 128655344107691) (lf 8855401021365870575662) (lf 128655344107691) (lf 128655344107691)) (node (lf 14966972619) (lf 108856349327393) (lf 14966972619) (lf 14966972619)) (node (lf 13577380161131920359472) (lf 137447141310490) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3309943)) (node (node (lf 1532087) (lf 9298140910026889052236) (lf 1532087) (lf 1532087)) (node (lf 8120901657) (lf 74772293795848) (lf 8120901657) (lf 8120901657)) (node (lf 69827243630683) (lf 93463991844906) (lf 69827243630683) (lf 69827243630683)) (lf 9298140877041540218896))) (node (node (node (lf 30238650343447) (lf 9150422815860589019164) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 8657223700) (lf 4228341815) (lf 4228341815)) (node (lf 1827025) (lf 111055640674324) (lf 1827025) (lf 1827025)) (lf 3424537)) (node (node (lf 11544101029) (lf 9372026940224896368670) (lf 11544101029) (lf 11544101029)) (node (lf 40136939708425) (lf 134151224066074) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 1126027458379579412) (lf 68727060930667) (lf 68727060930667)) (lf 3490125)) (node (node (lf 15906218155) (lf 9150485880549023481910) (lf 15906218155) (lf 15906218155)) (node (lf 50033618231379) (lf 141300532396102) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 909817289648930852) (lf 139104933028021) (lf 139104933028021)) (lf 3441021)) (node (node (lf 31339772698647) (lf 9150666042126304673878) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626341195803) (lf 7453250292487068925960) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084797) (lf 9224281857446180896810) (lf 68727732084797) (lf 68727732084797)) (lf 7379409281792660979736))))) (node (node (node (node (node (lf 303125) (lf 8043492068447412797464) (lf 303125) (lf 303125)) (node (lf 65424633159703) (lf 9298276025712291807322) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961290) (lf 9224137723566407106568) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419804) (lf 1125993373518938154) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1252047977422454807) (lf 9371864809538799108124) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309023) (lf 91270269943828) (lf 4228309023) (lf 4228309023)) (node (lf 2105565) (lf 135247849275412) (lf 2105565) (lf 2105565)) (lf 3277083)) (node (node (lf 161631296618535) (lf 8043600163634562908200) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259970569) (lf 141304022384666) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314408012) (lf 1126035154961088532) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3195219)) (node (node (lf 130304812884133) (lf 8043744286519220420662) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933972369477) (lf 1157560357452955718) (lf 48933972369477) (lf 48933972369477)) (node (lf 136355885252788) (lf 1107975676206022692) (lf 136355885252788) (lf 136355885252788)) (lf 3383707))) (node (node (node (lf 109962438312073) (lf 8043744270026546003992) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416639145) (lf 88519813005320) (lf 12416639145) (lf 12416639145)) (node (lf 6241820701) (lf 78069889138702) (lf 6241820701) (lf 6241820701)) (node (lf 14093889002893308837950) (lf 135247849734212) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 50029859676187) (lf 7379454321087469649950) (lf 50029859676187) (lf 50029859676187)) (node (lf 516157) (lf 141303082745876) (lf 516157) (lf 516157)) (node (lf 1892551) (lf 909818389160312852) (lf 1892551) (lf 1892551)) (lf 3424553)) (node (node (lf 57727649128485) (lf 9371927866530652176424) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410416455883) (lf 91270270189606) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080994218401956012) (lf 111055641018390) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3440993)) (node (node (lf 105015105904807) (lf 8043708259921224646714) (lf 105015105904807) (lf 105015105904807)) (node (lf 16376332501) (lf 135250735710290) (lf 16376332501) (lf 16376332501)) (node (lf 140204310192311) (lf 1107975676206137380) (lf 140204310192311) (lf 140204310192311)) (lf 7600761199080276983824))) (node (node (node (lf 1215997190170869775) (lf 8043492070646436053020) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 67623924883483) (lf 1098966828892192776) (lf 67623924883483) (lf 67623924883483)) (node (lf 8523604059) (lf 78070829056014) (lf 8523604059) (lf 8523604059)) (lf 3219847)) (node (node (lf 52228882915351) (lf 8043600158137004769310) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 17247649814) (lf 1548473) (lf 1548473)) (node (lf 136905372803273) (lf 111055641018388) (lf 136905372803273) (lf 136905372803273)) (lf 3391797)) (node (node (lf 32438747504683) (lf 9371873825534146887724) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 1157533967294447658) (lf 1695823) (lf 1695823)) (node (lf 17114456239) (lf 891803990382395418) (lf 17114456239) (lf 17114456239)) (lf 3408241)) (node (node (lf 7583703057) (lf 8855355999663247949896) (lf 7583703057) (lf 7583703057)) (node (lf 122060287959238) (lf 738665108095533064) (lf 122060287959238) (lf 122060287959238)) (node (lf 136905641238713) (lf 1098969576328691750) (lf 136905641238713) (lf 136905641238713)) (lf 9371765723749927010320))) (node (node (node (lf 10035389090458612408328) (lf 6863008536317934354460) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8389107757) (lf 909815644944941070) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 5503107092) (lf 778333) (lf 778333)) (lf 3440913)) (node (node (lf 270365) (lf 8043708244528061857822) (lf 270365) (lf 270365)) (node (lf 179225630408775) (lf 17247535130) (lf 179225630408775) (lf 179225630408775)) (node (lf 1941739) (lf 1062960569982205972) (lf 1941739) (lf 1941739)) (lf 3211591)) (node (node (lf 59927477723179) (lf 9371765743541136310324) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436465229) (lf 5503483937) (lf 5436465229) (lf 5436465229)) (node (lf 9445818463007429755056) (lf 747687703600218148) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3473785)) (node (node (lf 11363464596172608667668) (lf 8043744299713359953998) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14564368585) (lf 6125057697579801018376) (lf 14564368585) (lf 14564368585)) (node (lf 13946297033705294348346) (lf 1125993373518823466) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 5829873772398985314328)))) (node (node (node (node (lf 1677860873) (lf 9371657641756916432920) (lf 1677860873) (lf 1677860873)) (node (lf 16577388711) (lf 9372063014101892137072) (lf 16577388711) (lf 16577388711)) (node (lf 122060556427466) (lf 1062924286098440200) (lf 122060556427466) (lf 122060556427466)) (node (lf 114852675792886373586534460) (lf 1062958370958917700) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 13745439023113) (lf 8043744272225569259548) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 141298653020180) (lf 8523341855) (lf 8523341855)) (node (lf 1777825) (lf 90164517175316) (lf 1777825) (lf 1777825)) (lf 3440925)) (node (node (lf 127005338443943) (lf 7379535391378320605224) (lf 127005338443943) (lf 127005338443943)) (node (lf 972891882211819656) (lf 1157533966891794468) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13429788191944845393964) (lf 765702099425329174) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3342675)) (node (node (lf 1433647) (lf 8855419040162426601526) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 1044946175029739594) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827109511223) (lf 8707755005684329529380) (lf 69827109511223) (lf 69827109511223)) (lf 3506559))) (node (node (node (lf 13758734481) (lf 9372080980121890029592) (lf 13758734481) (lf 13758734481)) (node (lf 12416622745) (lf 747686057956655112) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 1044913185855012878) (lf 14832853205) (lf 14832853205)) (node (lf 17114783935) (lf 1126027458379579460) (lf 17114783935) (lf 17114783935))) (node (node (lf 1270064574955225115) (lf 8043555122140730982430) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 499769) (lf 137449758998548) (lf 499769) (lf 499769)) (node (lf 15503777959) (lf 1098969576328445972) (lf 15503777959) (lf 15503777959)) (lf 3195179)) (node (node (lf 92919941079177) (lf 9372062974519473537064) (lf 92919941079177) (lf 92919941079177)) (node (lf 128657491869899) (lf 909818394999078950) (lf 128657491869899) (lf 128657491869899)) (node (lf 17114734823) (lf 134148203773974) (lf 17114734823) (lf 17114734823)) (lf 3539297)) (node (node (lf 12819226795) (lf 9371909862027747311674) (lf 12819226795) (lf 12819226795)) (node (lf 65426915254355) (lf 1157559260223012968) (lf 65426915254355) (lf 65426915254355)) (node (lf 1117028512710705334) (lf 9076861023945032040484) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 7895918111459421437968))) (node (node (node (lf 113260302041231) (lf 9371657643955939688476) (lf 113260302041231) (lf 113260302041231)) (node (lf 16845873339) (lf 88520215658510) (lf 16845873339) (lf 16845873339)) (node (lf 8523604047) (lf 1107963581578117134) (lf 8523604047) (lf 8523604047)) (lf 3350935)) (node (node (lf 34636696838159) (lf 7527109338470707314718) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105529) (lf 141303082745878) (lf 2105529) (lf 2105529)) (node (lf 1117024664621465800) (lf 134148203773972) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3440955)) (node (node (lf 1342130966965354539) (lf 9372080991117006307372) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 52232104534031) (lf 1157552658992398378) (lf 52232104534031) (lf 52232104534031)) (node (lf 1144046262452601006) (lf 93463052107802) (lf 1144046262452601006) (lf 1144046262452601006)) (lf 3506545)) (node (node (lf 11879686313) (lf 8855401035659521736776) (lf 11879686313) (lf 11879686313)) (node (lf 135254830145734) (lf 909801896485748744) (lf 135254830145734) (lf 135254830145734)) (node (lf 2056315) (lf 8707755006783841157158) (lf 2056315) (lf 2056315)) (lf 9371783738148436525072))) (node (node (node (lf 29139004497941) (lf 7379535384781250838556) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 1157552657113350158) (lf 16980091067) (lf 16980091067)) (node (lf 761945) (lf 135247849242644) (lf 761945) (lf 761945)) (lf 3162391)) (node (node (lf 1319069) (lf 8043735266125826129950) (lf 1319069) (lf 1319069)) (node (lf 127007486189767) (lf 111061479538714) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056427) (lf 127550328815636) (lf 2056427) (lf 2056427)) (lf 3195211)) (node (node (lf 11068532865974057410596) (lf 9298140896832749518900) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 5436416017) (lf 129753177489476) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 765702102109732900) (lf 66528305913909) (lf 66528305913909)) (lf 3195259)) (node (node (lf 12416622757) (lf 9298140914424935563348) (lf 12416622757) (lf 12416622757)) (node (lf 16711884953) (lf 7453223270889304653832) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663447770) (lf 8707755008982864412714) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 8043483061248158040088)))) (node (node (node (node (lf 22541666230281) (lf 8043591147639215128600) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655833) (lf 10805583892) (lf 3825655833) (lf 3825655833)) (node (lf 137453853434058) (lf 891787498513547272) (lf 137453853434058) (lf 137453853434058)) (node (lf 139105067180253) (lf 111056177938500) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 84628054252200188107210760) (lf 9371927859933582409756) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325179) (lf 17247535124) (lf 17114325179) (lf 17114325179)) (node (lf 2900074) (lf 1044925280483049492) (lf 2900074) (lf 2900074)) (lf 3490079)) (node (node (lf 126456052383911) (lf 9297996775047603634216) (lf 126456052383911) (lf 126456052383911)) (node (lf 50033081294923) (lf 90170758676516) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127639757) (lf 90165456699414) (lf 139104127639757) (lf 139104127639757)) (lf 3424599)) (node (node (lf 25841409253391) (lf 9372026953419035902006) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610133) (lf 1157559258209747018) (lf 64327403610133) (lf 64327403610133)) (node (lf 1684415537923153974) (lf 8560199067492894195748) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7600743184681767469072))) (node (node (node (lf 13691617424) (lf 6641539521041959993372) (lf 13691617424) (lf 13691617424)) (node (lf 16711622809) (lf 141296371531784) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 891790796242763790) (lf 14832804045) (lf 14832804045)) (node (lf 1056893) (lf 1126035154961088580) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025429) (lf 8855220868584682405918) (lf 33537051025429) (lf 33537051025429)) (node (lf 1056825) (lf 141298250317846) (lf 1056825) (lf 1056825)) (node (lf 62129453998121) (lf 909820588183601172) (lf 62129453998121) (lf 62129453998121)) (lf 3326251)) (node (node (lf 101716168319113) (lf 7527109346167288709164) (lf 101716168319113) (lf 101716168319113)) (node (lf 59929625469003) (lf 1157554857747251238) (lf 59929625469003) (lf 59929625469003)) (node (lf 17114734767) (lf 134148203888662) (lf 17114734767) (lf 17114734767)) (lf 3260771)) (node (node (lf 7010555477762724118670) (lf 9371927876426256826426) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426781003847) (lf 1157560360003092588) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295513) (lf 765703200681836582) (lf 66528440295513) (lf 66528440295513)) (lf 7895963147455695224848))) (node (node (node (lf 1187857) (lf 8043555121041219354652) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261226) (lf 1157515273717448718) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14967070927) (lf 1044913185855520782) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 86441664369572614550765582) (lf 8043618172535514284062) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 141304022384662) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1117024664621220008) (lf 108857154650132) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3408193)) (node (node (lf 102266259734699) (lf 8043618181331607306286) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912858300559) (lf 1157560355573907498) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 127550328700954) (lf 62129722695761) (lf 62129722695761)) (lf 3211639)) (node (node (lf 12550856885) (lf 9372026963314640552008) (lf 12550856885) (lf 12550856885)) (node (lf 5973385241) (lf 1125974681820758024) (lf 5973385241) (lf 5973385241)) (node (lf 68727732002907) (lf 9224434977634488516646) (lf 68727732002907) (lf 68727732002907)) (lf 7896134284241535614992))) (node (node (node (lf 3557007381) (lf 7896044218846057807900) (lf 3557007381) (lf 3557007381)) (node (lf 12684992669) (lf 1125988427059118094) (lf 12684992669) (lf 12684992669)) (node (lf 106390194915959185433296928) (lf 93461307146260) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3326231)) (node (node (lf 3020234789) (lf 9298140884738121613342) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 141302814277658) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 137447141425172) (lf 16846250155) (lf 16846250155)) (lf 3342667)) (node (node (lf 11611234469) (lf 9297996782744185028662) (lf 11611234469) (lf 11611234469)) (node (lf 16174948557) (lf 141304022384708) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 9076563786369625047076) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3375485)) (node (node (lf 134702859460773) (lf 9150566962934502342742) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232909905947) (lf 747672310437429256) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144052309766652090) (lf 8560199070791429079082) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 6641539518842936737816)))) (node (node (node (node (lf 110512261243017) (lf 9371864807339775852568) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541145) (lf 134151224172660) (lf 3825541145) (lf 3825541145)) (node (lf 8389369947) (lf 1044909887320637448) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 1126010965704917060) (lf 2089087) (lf 2089087))) (node (node (lf 118759605141657) (lf 6420223629252828135454) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819226783) (lf 10805198868) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 1125990074983677972) (lf 16577798375) (lf 16577798375)) (lf 3227943)) (node (node (lf 57727112241189) (lf 9371864816135868874792) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486237360290627659) (lf 1125990077601628196) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132507057627309) (lf 93463052107798) (lf 132507057627309) (lf 132507057627309)) (lf 3391835)) (node (node (lf 97318524510375) (lf 8043681238323460374586) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726248130400518164) (lf 141302814277714) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672215) (lf 9224281854147646013476) (lf 140204444672215) (lf 140204444672215)) (lf 6346382602065745772560))) (node (node (node (lf 25840603766799) (lf 7526983236581629083676) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624059232283) (lf 88519813513224) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832738461) (lf 747675608032788494) (lf 14832738461) (lf 14832738461)) (node (lf 2105597) (lf 1062960569982271562) (lf 2105597) (lf 2105597))) (node (node (lf 120958896832669) (lf 8043591150937750011934) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564857) (lf 10805084182) (lf 1564857) (lf 1564857)) (node (lf 1621357445551554600) (lf 1098971775351734292) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506477)) (node (node (lf 8560118009301034123428) (lf 9150503889449974857772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432139) (lf 93463052107809) (lf 14027432139) (lf 14027432139)) (node (lf 15772278959) (lf 909817289648668698) (lf 15772278959) (lf 15772278959)) (lf 3309929)) (node (node (lf 3288702993) (lf 9372080998813587701818) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151174) (lf 1157562559697469558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 909818389160558630) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9297933711458680799248))) (node (node (node (lf 10035244966473436872712) (lf 7600842270470639566876) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 8389107771) (lf 1157518572252381198) (lf 8389107771) (lf 8389107771)) (node (lf 14967038111) (lf 93461307113492) (lf 14967038111) (lf 14967038111)) (lf 3244303)) (node (node (lf 999903581619609742) (lf 9371783745845017919518) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1459212463857270853) (lf 141298384551962) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 7315742763) (lf 1107994367903711252) (lf 7315742763) (lf 7315742763)) (lf 3522881)) (node (node (lf 128655344124075) (lf 9150548926545760272430) (lf 128655344124075) (lf 128655344124075)) (node (lf 122609439694991) (lf 108862456250436) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279994892218925104) (lf 1044943972181000218) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3375481)) (node (node (lf 12483739828) (lf 9372026965513663807564) (lf 12483739828) (lf 12483739828)) (node (lf 103972048106303450790821912) (lf 765686706262458376) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 69827243630651) (lf 1044928579018194986) (lf 69827243630651) (lf 69827243630651)) (lf 9371927853336512643088))) (node (node (node (lf 47830836387863) (lf 9297996768450533867548) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 10804740116) (lf 4228341807) (lf 4228341807)) (node (lf 2105567) (lf 5503139860) (lf 2105567) (lf 2105567)) (lf 3490073)) (node (node (lf 12080971941) (lf 9298275992726942973982) (lf 12080971941) (lf 12080971941)) (node (lf 57729796874311) (lf 141303619682330) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930637) (lf 1099008059235991572) (lf 68727060930637) (lf 68727060930637)) (lf 3359055)) (node (node (lf 11879686309) (lf 9371846809433940754486) (lf 11879686309) (lf 11879686309)) (node (lf 185823237144659) (lf 1157552660871446598) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 90165456961572) (lf 136905641074869) (lf 136905641074869)) (lf 3473789)) (node (node (lf 65424767508519) (lf 9372026971011221946454) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072694859) (lf 765686708946944008) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019293) (lf 1044928579018309674) (lf 68727732019293) (lf 68727732019293)) (lf 7526983234382605828120))))))
set_option maxRecDepth 524288 in
private def p24825 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21422183b91dca101c159871d0f0e11ca1a8c03306a205dc23684f91af60d64197446d9b3e0efe279825502bd0d466ec84a706360d641df431b9bfa080e277849a820b08f405a80c3001e004402d80eb00ae0014001876f0842080c1598105020e1a7c35086490c96197c339804b010e111418d83511cdd041600880c31dea1dbc008800f0186041410381fb047a02d402b8005000611b4737834d080a041c350864b0ce6021c1d68033137e05dc0be8d8f1b5e36c42558510937f26fc2538de70a2237924dfcd6b031237ba236c01108da1d043228ef68e2b09546c4446d840609a411e80c308d9144631485b088db000c00080eb00b2004400781051dd202d402b8ee0877f0cbc27a8de684071dbc2108003000203ac02c823d0022003c06181051dd2080c0fe80b500b6015c0028ef108e602f432d868d0d221c5432886550dae1bec768863b077e041c34d869f0c8a19243a0865f00963b8c18d85111cdd0efe00880c31dea18ec23a846d0022003c0618105040e016c02b800500063b8c77b86450e82143473783bf137e021a1dfc34d08020efa77bc69b020d3b8e18b83388edf03ac02c823d0022003c061810500ae3b8c3b78ef580963b9e32f86490d3e041a771c203016a00040028003020e1a74323868301660974239865b0d9a092426d84e11cdf00cc01a8ee702ee05f46c1476f8022030c3b7825d1dc51dbe11e801101863b8c00080eb00b20044007810508e6196c3c286cd03fa080c7788249020a080c1038ef50bca39bc3b74ef58c6a113c3134ee39dc602ca779c6350c4d11ce34586d508e53bc631b842d057602f436b8eef8ef61a32776c63b0aba3bae15d874b0e9a1b6a774c26502d21ae435e86510caa1b5c348847388e63b42773cde103120d0c6b64ed38c6e18ec2844a0b81661a1c32586f306491c7e04286730c961a84084466f8ef61d1a1d8c001040e3b4436a86d70cb6194436687150f0a1a3405e846708de1084213842b085a189c1d882e70cde0924059868314161a12337c4db0e3e0efc337471f87021794380c7090dff1d643b943b18dca1b9c32286470e821a0c0598ed304910d4626d8ee506a21bfc380865b0ca21c8c38f84770762101a772c3b90766101c23b871d0f0e1c8a770cee100693b8e73786829dc30cc42874ed582ee00ca505c6470c9219c43848a0b010d19be28780870e821db43374ed389b6143a768c1fd04060aea11ec011032e3b4476a823d1da53b7e3c387149daf1e1c37f4ed581863b540548ed69dbb129424d4ed78022003c0cb8105040607f402c80eb0002001476b80bd0d1a194436b8a9505753b6e3b687409db307cc0ef4ed78022065c0008005084e041c34e86470e0e0e046644e71832e39c40a64ed59da200440cb8ed39ce2052a768c0b502c2015c0194ecf9d1e041a766c733092d282e1c083be937f19cc32586a1020d245636386c90ca2194c36b868f057611ce23980bc820b041404289138d42178e3a286728bbf121c23f84108bb3100c75645d78c7e18f42eb85d90bbe178c505490f8c86190448a890f0966244a2ebc63f0c7a3b344db85d7137d3b362ee85d113692dd608186430c7e18f4243847f05a60b1427785ef0be209545ba85490a9606dc1b0840e9d931c843754e5d8e6a192472e4ec7832e05425bac4ef0c7e18f42f7848708fe2dd42074ec58b2212e41744eb78c8618fc192831f09ba0cc42918b529d5f0d1c73e4b759d8a127425384a509de18fc31e85f104aa17bc1f8848d08fe0f147638ec916ea0edc1c187070c8e1a74373810b020e0ba41038acb0c8619047574b7587e23b2411d8b5717623adc5ba82e91d970ee45694eb78dce1bac323864d0d5e1a8c0a5810702c23ada35bc64f0d6d3b26321863d031e153c1a383611d5a2d5c0cb8a749d8f13bc31f863d0be2095411d8643169a3b1c0c781970a9e0d845354ec7969a190c31f8ec709be3a445d14ec79cb62d32762c4ef0c7e18f42f88255094e2d1c11d85ef07e2190c7628e5b09ca137c5bc8e9117053b1625386430c7a063c0cb854f14ca0d1c1b08b7909ca39f2761c4e51d830c9473d81509cd339a41734ebf8c9e1a9275ec6a505d63aee32786ec9d731dc432e4eb78236047c07e8b1c9d470d347514eb58c86190426784d105ee046c1738eb3820e1bac39086a296eb0bec5ba49958c86190425b84b913293ac675382ea9d5f12dc25c89fc9d5b0edc755c2eb1d530e0c753c6e71d4b1dc43834ea389ba39f2750c7590de13a7e1d289849d3b0e4474b4e938c8618fc7494e9b875a0e0a74cc7210e191cde39b84969d2f125c1c087378e6e3a563a2870a9d2705e42924e918686148a747c4970d3a1dc43994e8d823e0422740ce810a453a2e03a8aa89d131cdc24b46998eda1a62743c4dd1ce5393672686f09d0b0584741ce51029d3a061988e7292cb164c4b24e7f8c8218fc0f985849cfb39b41924e7b8d6a39e639086f49cef2c4c08f8b909ceb0cd41914e739cda0c8a738c6af1cdf191c34e81069cdb395c3784e6b85d639a672f86ee9ccf01a40284e65840e0422731c49705d639863998e5f8ee21b9a72ec6b1029d396e24b8e4f02a139663ac86b09caf192472ac735092d394e1e385aa9ca3125c727c6b11c9b1d6439a4e4b8ee21a72724c6430c7a06ac2a54e478a4a2cda722c4ad0b59) (q (ReplayFast.packedGroup 6 0x21415e80c3001e0034002800101d6016c02c80a1013603643f380ef0fee02fc20c8435087610fc220880710061ffc40682b30c6e15c439585db0c161df43bf86530caa1c4c37d839d08020ce21cdc3d106fa11dc1cd87250e231dec388472b84f61fec0568291052e1a0c3fc880f0c8e085431a86710576021c36e83d108961b2632b872b08ed0ace211808504f6036400680eb00b6003c06180a101360acc12c87fb015a0a4414b86830ff2203c3238671010e0f4422585930cb711dc391865b0f0a3bca042c0c3001e0034001800500b6016400880a1013603643f380ef0fe2021413980bf087e110436487ff101a1fcc35dc2670d751d0621185030d0d1bf623d83648d9309cc0e780fb1dd102160068003000a0004075805b00b2004400780c30142026c06c87f10fce1fdc04286c904ee040464746c981de02fc16b843f0882073c3ff880d0fe6098c35dc4290a0a1a1e0b7833d0d7e1a1639686fc8c971b54119c7870f09021600080030c6618f431f8641101e203440582630ada08740f686c70ca21b5c15d8283051202b4042868304531dc433840d9801a003c050809b007a03b406c80db053e0af423c8463017e08a2109cda90802367a0f3c259042a0aec10981e6845f1dec36342298fd2010c3f642138d8e1dec36b40a18186003c008805901d600f400080030c96173c0508213057e0b1c40d82290fe208b411387f70ff209845908a8904ae05140f386c9122a194c14286bb0fea05a40a987f284530b1c15f8213045e08cc1148ea5114a228c450825704c205140f386c9122a194c14286bb113e05a40a9889c863f07c4080421981661c24082c7590d090286006800f0142030c0098003000a0004075805b0022192c04d87fd0fe2041402c874104f60af41608b230d0e04f40a18a8303f212c426685690416202c3fc82191dca0c7c401858110191a1e02b80eb0186028404d87f10ffa0b1416082bd016a03ec01d87f3114e09944018427017a1a3434886510caa1d1c35e816902de091c3fd829703e6203c34386350962132c2ae880896470034001800101d6016400780110fe2004c3fe82c505820af413d85cf0fee09845918143099a202c10e831f122a07b440685690ade186421c88029647003c3fb826104f602d402c80eb00ae000400280031daa32cc12387fb05221fe410a8b229dcb0f54213839f0e221c4c32886530ec21a3c2e082af01791d06006800f0142004405a80570002001400187411dca323a774cb0d16160b5a772c7f1016a3b540f88ee48e83003c00887f100ae00040028003191e3b5408081cf030a1d02772c5cf04ae1d043fd812b048e32823a0c5cf0e82095c12387fa8d0f13ec1ba86870ace2024280880c9dc7069c0af4ee184a6082c0ef4e7b899a1732590c2611cf5229e1ba83e7114e328a58fcb1f16420b5a768c0bd03da1a3c754c7650d910276119809c87db13dc24d40a1807a03b406c83ed01520282752c25d042608bc11982291142228c73dc27d164724540f348238946126a04dc0f101350286161803d01b60a7c23d845b08c6028440a80431045229e0988312903703b406c481189d2126a1f6c2c3007a036c14a829f08f6118c050881b0086204204ec8a707da0272544c8a504661fea505c34d05cd1bce5438a8905ad1a1e21e861c8cbb2c8c59282d68c97041405a80570002000c325803302ee327c64581ab077d192e08280b500ae197401980350c9600040028003191d192e19881610186003c00080050312282c3b783230dde1bcc37a86470c96193433886870d6a021405981fb0476077c07d8e7b029a063c0898ca29cf73a1c65e4a0b800200145054e6f870637be7528670951f1a1c3a286b2951b0004649465d820a02d402b8001000a02a432e8043006600d40b083311416100438f8cb89417331c6698ca3137f13d4372476f89ca137465e4741951a2a3c16b471f89ca0c8438ece7b029d19760548105016a015c000803302c219742008ca919ee1c5627786e58952126a32ec3f1018600040028cb3198e334c0a584f50d5e0cbc32383470cba012a050c0f1014119ce26f8d988cbf0014663464f869a382a322c0ed052a0362313cea50d391436750870888e70ee475482e888db129c24d440789f2126a1a8c4f309350c7e1348ef0863713cc76e423d831e0efa0fec4f11db9066627c832e820b004400780c30cbe08f405a801300b2016c0758057020a0664021831b06a20c7c00084e114160c9412e86ef0de6191c32586710eea021c04281fd08e63bc432d85e50f0a18d42258626863f003c05a80eb00ae101c18f83310069101e00086ef0de6191c32586710d0e1c721a8c40100ae000400180330c9e00040028cb28637063c05a8001000a000c73784070636136c019803502c20cc41a882e7196605dc6c38d7b1afa12ac1d8c4f109350d4600086e50dce1ba432286470c961d0434186730166021412e81fd07623bc431d850c863702d400280030e3e0b9c1a88033006a0c6c0bb846d06521c540af431b9bb2129c18d8329064e379c6f286290aa51c7e00086e70dd2191c32586830ce61c76059808504ba092423986cd8f0e1b3232fc2070e3d101e05a8001000a000c203840300663774327c17719291446278832e880f10841f880b500020014001835105ce1bb43278677010e) (ReplayFast.packedGroup 6 0x1ae400f896d01f62504280826702dd007e31e80a3003e207c00e87d50c82278c31f89e50ada033a051c63d0c82278c31f89e5090e0b5416580a30ada25b407d80bf0071028e07a86410c7a278c31f89e5091a0b5416786c7110e00e4216826901f625b410e86d700de028a36bc0e71da11b1e16a8487059602fa067c63d090e0b5416580cf00de02fc44341e98ca21b1c0f440cf8c8218f44f183dd043a18fc4f282630c86277c1b881c701d603d4319847f05aa0b140f686c70ca2199433d86d700c6025415d803d019e038447247f389e639223f8c49d09a11f1e3218641094604c426847318e62125a3bcc4971c9a0c823b1c68d0ef619ea3a5c6550e95028e051881e8d5728ec51b82fb148515660c48524838b03d40fc40d18cb21aaa015c02b0ab2123424383aa806304e407e402b8c7a190c4cb8641133203444bf84b306da18fc4cd8633090e0b541658569005624cc0e0850104ce157c3a386510ef2183c216880a805700c4320863f0c86034426785850946135c2b4863d059e10ec006802b0aa22062015c63d0c86265c320899901a225fc25983d906da18cc11185c10ec6194c0e280e90cce21b401587c7038e019a0e2c63d0c86265c320899901a225fc25983d90c7e266c31987f7038a13fc3e3802f1301154624682d5059e027a018c63d0c86265c31f899b0aa219044cc80d112fe12cc5d684ff13021404499856907b2123416a82cf005e00c43e3886d038a088c04f88188ab318fc31e899b0c8226644c2856b0c86265c068897f0966154416782cb0fe626044018bb50a0224cc01780310f8e21b42ac8221043a1fc448648038c8218fc2c147f389fe0b645b840d18aa218f432089990c86265c31f899b01a2260427f87f3130a15ac2c18bb48fe7123424383a281a315443f980d1100300145b847f381a2003431e8643132e18fc4cd8491091a121c2808801126600bc3e38313006212c44368559130a1fcc40181c48fe70344006863d0c82266424682d5059e0f743f941c58c7e18f44cd8269085a190c4cb8371038e03ac32089990c660b540e245598c7e18f44cd8269085a190c4cb8371038e03ac32089990c660b542b583d5038b17043b087630ca2194c34686670e4e02ec0318477019600f41cd88ca81a31244246855909620c4c31e8643132e19044cc8559096a243400e87c7003e206440781c50c7a190c4cb83710c8226641ee80e9090e0b5416580670cce19a432986550cfa1b6c394809701a2202e05f886c81a318fc31e899b0c6611fc16a82c5085a09a423b82bb01a203744654559891a121c40083a30ab1200631e86411332123416a82cf0446203c3f945598c7a19044cc898507aa18fc4cd856b0c86265c2ac84ff1302140449986330b821d8c3298667005e1f1c0e3802f0f8e1d2607588008ab3154431e86411332190c4cb863f133618cc52281c50ab21d243298763101e202c4c2856b07aa1702405c63d0c8226642a88a45101e190c4cb81c50ab21d2432986a716e2202c1ee8819003e24340058128901f0884111890d003e2062405c551148a18f43218997038a15643a486530ec619044cc8633091a121c2e088038ad20eaa2acc63d0c86265c3198558838b07140e3890d003a1f1a400c37100cd154631e864113321234243855107aa0e8c4c247ff880a2e323fec1c706e2157a3fcc2630c1d1546321863f09ce148c292863d0ff21544018886c8aa3154427d863d0c82266432189970c7e266c319848d05aa0b3c21682690c1e1fdc3bc82b50442088c328890d10321d1c051855f003e0db44bf47f98c7a19044cc863f1336123424385690ad63a7a3fbc269085a170430787610feb1dec3bc47f381462062371c7210dc51fc63f689668fd3131424d45518c86139c31f85510a4a18f432189970c82266425a890d059e0b2c3f487ed81f607e2340c6590d011fa631e8641133218fc4cd89670ada2e94246848707422dcc4c2874187262aa22a8c63d0c86265c3208999096625fc25a890d0962139c31f8491091a149418686410c7e0b4c167849b0b0a12bc07d813e8a9f154424c854e8e57047c49546f189ba1ac4378814d0a0a0c8a389c6430c82276c27f8a028da3190c31f84e70a451a9625285488d0f18fc31e84ef0be11a0e25382f48ce3190431e84a50b55192e72c87088ae31a9475d82e88acf058405644418992173221dc1cf01f604f2211c42304be096c42c442390aa099c43f441980b21b621cec375061d021623f863d01090e6e162847f01bd0dee23b862304661c8a139c273067303bc05f42c1808601043fa42bf800231e2159c64306f6159a0f3c6430acd036e400803f1025036636b82ba815b125c727814c80230044000800518f1028632582ba813b1a4c12586570da1026e07680da810b0d94278854a80b7196439740598ca61d8a009c77b0d710046009800f0022016402d80eb007a000400280030186028404282bf058e0b3440d809b0fce1fc41168227046a1fdc3fc880b0c72027405686830c8e19c404380bf083210d421d88071006110c1cd409d84fa079a04dc2cd001a0272042c0a10186004c007801100b2016c00080050006003404d80d90fce1fc43fe80ef010a0af416082c5056602fc21d843f0882200c3ff880d191e03ec3f9826708461d04404837b0996159c27d86868567))) (q (ReplayFast.packedGroup 6 0x26c44d9899f0a0612cc5d6481f905e2bea40cc48d09220c345ce8bb317162eec5bb833505f626720a3c48708fe104c0a3881f048e2bc457d8ae7066a206400f481f891a12441868b9d17662e2c5dd8b77066a0bec49d4149859605840c786430c7a153c1a3848708fe104c16282570292207c416482f866a2b9a416cb9d177620ac38f414985960b4c0c6818f0c8618f42a78347029239fc24b87390e421bd4416824715e22bec57f83250bf6178417f482d973a2eec190882b866a2dda414c4df1d05207e2eb8e82815b065c056481b8a460cc43bc4819926e178449e47f18082010c45a47e3880a138473947e1892e398417347d58932124423f8785094e0d923c2c6430c7a0b4c162854f0a9212a40db46798c6a19e43c387850c491d8e0738071043e0262395c019037e204a378c95512ca257a1bac375086212522aec63b0ab91bae31f82310afa172236bc2690c191b1e27385528d3f039c13280bc85ff18fc31e86c711360bfc31f863d091a121c1d589f30dae01c434f46d78c7e18f417f848d090e1b5a2b8c57102111b660d4815e8443088409446d795520eac54b89f307222a82368c071084e099a335c72d0cd51ae60e3837100c51a7e16a848d059e027c4174693954600245b6468d95462db41c98b9e893f127c24d467f82ca2c6a33ec42d0fe2183c3c0866d8e5a1a4a32cc6410c7a1644040892f0fc6005c51546578c8218f436b46478c8e225c44080ab109d191e32388df014e26da329c18f0a9d1946321863f0a491936775855e8c93006c320863d137a12d448c46478152029447c411d848e053a016c0a9160d006e31f863d0c8628443208a0f0aa220ac07483dd044600b44b8801b0d8e04720cac0e9085a01bc3f8401b8c8618f42a8882b024223f403f89ff0036123423f8419079100b631e864300361544415841903b200b40ca802a8833190431e84ad041e16b217fc6410c7e1962133c0e90fa9065631e86410c86283c246847f15a60f24368416d8576025c36c81698eca19f2090c47f05aa0b1406e411d913210b403787f10ec60252067c6d90575006e31e86430aa220ac00d863f14221904507848705aa0b2c01689710ada033c554806f017e2262067c551003618f4321882b019e00b6321863d08fe0b5416281d90056037403e88fc8037006c016805f894e0d42016cab9157a00b4528863d0c860d8c253854909ce13c45628acf0922121c5608345066a007a016c6430c7a0b4c162803d032e06dc4b1401b9572190c31e82d3058a017c528801b036e206455e401b8c7a19043218a0f0aa220ac11183dd01d218fc5088633091a121c00d800d012e19fc32b8769005a12c42e085690ad60e944f8402d8c7a19043218a0f0aa220ac11183dd01d2006c00680970cfa194c393867b0ca21ae4346847f058a0b5402f80e111fa29445618ab905a60b3c565802d027e1cac55b402d828a18f43208643141e154441583dd01d218fc508863301ea05dc4a5826702d205b40df81210cda1f84495801f003a00b44eb889905fe10b405d80cb08ed006e31e864308fe0b1416a805f01c223f45288ac31572154424882d300d6006c08e87e1031e010424e8eb480bf2ae4561855100be063c20c81b10329106601e863d0c82190c50785511056088c1ee80e9001a01a404b87e10042008c33e811b05ee194c08386670d46018432683690dd60b9a0cacabd031e2ae456186430c7a18fc5088641003612742688eb502360d1c08385490d3a1a7c26c84e709e213bc3238649159e2b1456b86af0de2176c0a8405f957218f43208643141e1544415822307ba03a431f8a110c66258c02f801b023a12c455e8195032212742a584e709de2b3c56b85fb0c02170420c82ba80bf00f431e86410c86283c2a8882b04460f74074800d00d2025c3f0867d0376194c333805e823b04740bb810103b6055a08eca2b1572190c31e82d3059e04f455b811d125520660cb8962810b190c31e8491010a153a409c0e90132019c407c67d0eca199a00dc491091a0b4c16781410622006a365c7870d95202e3b488038e5a19fa3fcc6430c7a12a40d9854a8fe309a405e46ab8ada1fe226bc4d70d562d8c1818b6c8cd311dc33e87650e4d195632a86688d2b1e1c34a47d581321d8c05e47578ee21d5a3b0c12f01fd135e355830709ad19be5c18ba3076e2eda336c6430c7e18f4336866f14211b5e416859110511b462c889fe8cdf140c4a7466d8c8618f433644d785fa2dfa00dc6430c82135c31e8a0f105624ac4eb84b90036290a336c4ff0a0a252a00fc63f003e190432cc48d090e0e8c2c1401f803e18f431f89e50c82278c2468487059e0b2c0fc8551074a25b440f89d90ada3a2a099c6430c82128c09984d081471964336401f803e028c07e42e585ca07a67308496814739fc0bb81610c8218f44f1864313be007c48f84b50da218fc4f280a303d22d3c5d684df0bf62ecc101863f0c7a12642f883d9892e08ec72e41e98c82190c00f87f08147190431e89e30c86277c00f891f096a1fc45d7401f81ea18f432089e30c7e279432189df0c66007c4e683d906da12cc051894101f625b42b68263043a17040f48760819f190431f858481470704280826702de157c33786b8803f03d431e863f13ca190c4ef80a3001a00743ea80eb038e0dc403386650ca2) (q (ReplayFast.packedGroup 6 0xe6c581832d080600bc478803f0fb50096090803d004a12643c28347091a11fc1e2863f0c7a0b3c1628211005a17bc1f88b75165a3ab4599402d8e16048401e84990f0a0d1c16a84870596054c2ef80bf0cae261c3738869005a25ca0a9c2d3058a048401e81b70b221c2c24e86410476054c73f8551032e163c5a7886d16a915462468487074a190416982cf05960b1459a8b3316722094379415385a60b14090803d036e164424c8785068e1f5424e86430c8218fc167813f02a614942a88931131226344c589050a0212d45d645518242164c2a882eb1cbe1aba2a8c5510b1e2c945848b3709c605940a7458f832e081c55e41538932190c31f82d305963a440c6402b82ee0572012c6590a8a12744848025091a11fc1e282cf058a084438584991d26054c0ae81df01f600aa0a9c6430c7e121c23f8153082206642c78931131226344c385010ffe2eea2c7c47f090e104431e85510b1e1ffc4fd4659893200940bb815a8caf15442c988fd040e2b1c2ec8ab28b272cb41038ac2804b11fc24c8487059e0b14012818f0a8a164c0ae825508220664108847f05a60b3c24e813f091a0f1438581210cae2cd45658b91040e2dfc1a6881e8caf190444d88a3105e163e23f8487082219042a8858f0ffe27da2c9c2d3059e0b14012849d027e1514246847f078a054c34382110057177c0cc859300562ecc5d58b07173a100448345938aa21ffc37386b10b26242c5bf4551967a081c56b40258932057c0ee847f090e0efc24c815f0822056c320863f091a076c2a88585074a1274246847f078a048401e84990c8618f424882d3059e04fc2a78365065a00bc18680250e6a195c440868d12f1195e320863d121a274c32c8656921b163c2c989d0824312a425381208fff24343ff8af4921b100c1ff8af0920f190c3208991131e12d4483490b8c8218f400d8a09096a249a2ebc48708fe104a015c5d7029218fc01585d70baa264a0a3c6430c7e006c50285d5136104860a38121121318f424c863f04aa17c2436c5b5131504860a3886d094a0482481c3f1070523b65268003163d232e0a985248e7718fc31e89e913d6174c4f3473585ee008c26b46e78c7e18f439d8149135e174c4d64121859e0b1410881210bbe123423f83c50932190c320863f0c7a12740d8854f02b6057c026834706c2076c2c287350dce2e2c5968b7d15862de41ff82070776261a373c48d0c8211fc1e2864309220b4c167814b11da0bac0bb80690dce04fc188877109ae1bbc4e8891d139e12d446548fd9666176456f48ed977e2eac5838b9d11cb100475648cb95ee2e44453c4e1080a0c92436c4a514ca229c53a8a6b076e296c53c86430c8218f4243847f093a29bc52a8411080627ec4fa89f70b1e21b239dc63f0c7a1cec4d548a7891a11fc1e648a18bd21dce72b87728deb100c443465d82961bd45c3414b8d6222820a3c147029612a416982c5059e0b2c5ba865c82971294254814a9147190c32089fd0b1e2622412c3950b6a27b239ac48d090e0e9416a82cf013e11fc1e28b8717522ab45698bbd072a0ee4476898300fa2092385c6b10deb2df41dd8ac28d630edc1de8ac68297051c451863d093218fc2f783f10be208ec32184a716ea2cec59686b106c22ccc2a783b7031e0e0c38587450d6605440a584df02c2391a358c63d093218fc2f88b750bde0fc411d8b3109ca125c27286430c7a1ce439a87210eb21bd4358832502a2194e1a386529147051c5ba8a5a8d3b190c320863f0d3922867658ba8913f17a43808382913b28c400086f28e1b1a8c1dc870c9137190431e801b140212d4491489988060ee41c14859868e17620a3c147093221641b088978bbe0cba443c737070522063218641110226544bd84b512f91c36390870d0705220632186411212242c259890290db12d4259857090b312643c28347094e299453c84a514ea29542ec8a6a909f3a3c084482f920a12d44c546f18baa174c76045918c8218f437885910b1e16344a945918c7a1904378802b0b222582416c3470649207e75e810a8e7727e42ea89fa8e671cec24b469d941a24a425c89d48baf18fc01589750ba625da0a4c5e10bb60bfa0a3c48708fe0b2c16282570826051c0a48b5b16962b8c2eb84050932190c31f82d3059e0b2c162849d095212942538b4f0cba2d5c5a3869d1d022d4a34ec6410c7e125c39987390ee21c84373869d0dea042c08383231d8a0cc43898a068293121c23f841305960b1412b8149173a2bc42eb82471cb50526243847f0826052427284a50952396c1238adf1606125c39987710d3a042c1038ab28293139424c86430c7e052440cc5670a4905265dd84a7160e139424e8e6d029210045d5414989ca0524198832282932e2c5d98491091a0c345bb833505f627120a3c48708fe104c16582c504ae063c0a38b5b16962b8c2eb84050932190c31e854f068e39b475b4147831e0b2c16282570932190c31f863d0922123416982cf093a12a4253854f068e051c291852503120cc4186813f10322e745788b91166239dc123890e828f129c24e82cb058a095c248848702920d140a3481989ca1de20a3c48708fe104c31f8491091a0c340a38819105a207c5c88b79172a2d9417d89350a0a268240fc5d7103e3a0a416c63f003e26942e989a2903f190c320881f080a) (ReplayFast.packedGroup 6 0x36f44a9c0091949242648486f6929f1984614474d8e9a0c9225ec5b50979252e0c78150928325040028001191d25065f58009178d24f611585c881f303e449980f9126f35fc49ac009192924ce0058931800e332225ec4a9022a046408d81fb097924be0028bf092570eb4174492982761722493cedb0e6103e638a80f89247002c48c491f9ab20e5463c491d872a0dfa3b1c4010ec524660038cc4922b154435a490f8b661342486c2070115242635b814c920f088c02d4905842a35840048c8a91fb065c462c207021503e645180f891671a5c15d48a3893a080a36fc0e10dbd226e0cb810a8e070d4c38187248eb307a41744699866a1de210ac00b000e328a093c12717ce00146b041278016000c5f940f989f606f42e782151d9a125c72a87311cbe392c3948e991cb21a6407c87590e5a1cf409388691a75225e69d8881801231ca3acc3b70e7a165a07cc11f02ca3a3407c814f03f6078411d81de824f34f45768ae9023e059474680f9029a049c0a742158eb2002c10a47598eb23602436c197029921a617d82e8905f0c0c174482d81e600ca2bbc5b50aed16de2db8496904b0d34735832083ef1d8409781f7022a045c14c82d6903f0ba43fecea706fd1fde7068d5f066a1004739461589de17dc2fa862d0c2a0b5a0fac1f5025a03fa3f9c3470ef10de61bc806a8fb712a40d1812b02291f5619a839105bd1dee1db83bb1a251a362548119022a07ec2cd861f0aa6152c1b9868c8ee30e441ca8c8e8edb36141c98c9a8d1b07540f345979af6002464844bd8b2e12f430f868c8ecb1cb419283ad068e0bd23b1c3250a1a1cb23acc0070eb11d6e0d981148eb3002c6654755831e05323a6c34705e108560048c96837b06f410a47459d9a1b3e3ab8598837b06f424b8e990d9e1d341bf84971d321cb472a872f070a1d140f985890bf21cec287475387220dfa3a6c72d066a3512367c4971cf20edc39e8d4708021b3a3a2cd4d072a31d23a1c6c90f1d1cf6277846c86fb0df43e2473b82c20402367c323066a36f20dec4971d3206f469c872d077634322dbce9906fd0a1639b872c8497143419141bd837a085624b8e99042a1cb46a5421589de0edc2368dce837b173c0b2873d1d9a125c72a87311cbe1ca43ab8e791d3239643978699029a053c76982850e761cb46a48adb0b6e049c07c83831a8e0bac1748317096e142a093c285042a0964367824b0b6a1b3436a8127037a12f22dbc23b031e173c3a285b70b73187c2ca45b78e5a16d42dc86cf0b7203e400381b907060fd42db46cf84b2092c3678ea9000e07aa39dc3b707761d0c1d6873a8e7b059476684971caa1d5c74c8e59029e08ec39e875a8e8b13bc25386b10aa60fc4416473d876e1cf43a1c00719491cf61dd83ad092e39e439dc4a70e7516de2db84b504be142239dc2f51a120d1c39d472d88020e0a395c34d05d51c862ad86e18e961c9236fc59b0706187c1f885f68b6f3b4c25a85b70dbe142a33ec36f0e55039e073867c8daf18dc3fb46d181ce3bc2160c3d70da1036e16080da8da70f5c3b146ab8c6e1b5a312c6390d55110632084408c47190473d45c18c7217022dfc6390b7d02ee07380ba817b039c05e46218c6a188a304c6350c4903ae31a862080c303ac03045bd8c7216f22afc6370c11019e075806680c703ac03140e98c76157a04cc0e9013102560748094812703a4049409781d2025a305c6370c15183e31b860e8c0f18dc303460d8c6e18322adc63b0ab51b0637086c08d2f1cb434b46778da619da344c7210d1119d639086748e071d3438146fb8e9a1bea362c74d0d891af63a686bc8e2f1d9438b46f98ef61be239cc7450ea91cbe3ac874287bf1dc41ef47298ee21cf2393c76d0ea5125e39c849688ef1cbc23b47258e5211da391c72708ed1c6e39284768dbb1c8c23b43df8e360f7a15dc6dd05751b6e36d82ba81cb190c012863d0a91034e07280d281ab039406a406581d6019206bc0e501ad1ae607586b887cf18ec3fe4085804a02121cec3e7073910ee116843a80d703cc03540dd81da03723e2c4e50645027e078809e8c3b18fc30e45cd8c8217322e5c6410b95172632085c881bf03b406f46318c7a18c230dc63f0c35186631f8618886b10d4139478785aa2d1a3c2c4a90fe51a9e3b286a68eeb17e42fa46df866e0ccc542805b857611dc02d86de8eb7166c1c1861f07e21ac239dc40106491b5636a82ba8e6b0aec37086de8e17047c42746c380d200da358c4ef0bed1a362aa854a8d0f129c1b182f48cc301a402645df876e177a32cc3351d0d195e3c386c28bbf0ffc75545938772398a2c8c0250c8218f4246847f1ca5163e276817d02b915463908660878b0ef4175439b88060e0a16ac02506a1054e46280410f89052e2da8598824339fc5cb40e18e8a1d6a05fcb0900162ca2017c7450ee9009625384a9004900b608d8ece804b1294246847f078a00945c3802d02422cec5ab819705a60b1401e81b7093212743c28bb1068e052c321864112ba257c17584b51d6500b60128b87029600945c3848d08fe0f140168909177e048424c802f0a8a02fc1a68897173102fe243847f08221cea017cad3024200f423f82d5058a038445980c3160500b64848bbf1752123423f83c5024200f424c86430c7a0b542488487031e056c2a783650822)))) (q (q (ReplayFast.packedGroup 6 0xb6616c891a8037048416a8b4b0ab22e5426f836d068e16ac5cc86410c7e0b4c1658ecd1d121ca439c80e509de2e7400d8b970bf616d42ba84c103c2046c07f818d162605944a6401b82422de42d58b990ab22e5416a8b4b09be3b3472f872906da0d1c321863d0a9e006c07284ef173a125c3718e551cb2190431f8583070a12ec17f84ff05be2d9225dc18f17322de440d82d5169615645ca84df0c8218fc248848702a205342ea89088037006c25d881b8b1a0ba22d5cb790242206c01286410c7a24ac2d5481b85aa2d2c2ac8b9509be07a23f9ca9d00122d921b6c12106d90b962c682e486db0b545a58559172a137c3f08b7882430484277863f0c7a121c23f881a82430db417b81210e9a20ac2ac8bbb173a13743f9802505e120ae2ac81c117751de60e087788f0b05dc07e474d804a080a319c28f0c1112de2ac82d3059e0b2c1628bbb163e05945ad43f98b1618821b6c4b102422602182c733092e1adc73c8652838320ac5ce41218382048400d85d30b9e121c23f82cb058a104c0a382d504ad070609085cf0c8618fc243847f081a1ffc502412182420bdc25b82d50ab21e145a98a1d09c20db40128633092e39e448b8429103207042ad874f124a2e0c5b883050d920fe43a649258ab2249248bc4e1092e39e439986b7124d1e1625985010bf613fc3c285590c82124424382d3059639fc0c68345127d1e1640c8b54896f048425985590c8218fc2488487096e1e1448b89098a062422493c4e10c8618f419087c5068e05244a5854e922f12cc48b8120924b0bec5b84909868a27823c2c6410c7e12c44a689090f09245e2e785590c8218fc243847f174610341ff8a068f0b15643c2881916a5242627084b11212242e493850e92130cd431f8641129a1e145a1881989c21ccc72a86b71d42264c329478585a60b3c0bb87848ca7190c31e814d0ca60c92389c7270e610b6607d818c824312cc2ac86410c7e12442438b9509b62d941a2871313c20b647448739001615cc0908b128e2715645ca85cf09fe007c2e985d70e251a7608f81068ca3290c0008aa2896f0bdc320863f0d3a12dc259892c8ab325f431f863d090e11fc2ac84e9103515662ac881912f6063c321863f09ce24241a386510a460584198817d16b6232e27288ca92130094321863d12f115664be8819173a25f45b284e90ab226b240dc40f0bdd206640d84e312f6063c321863f09ce2062465c9090641192648b86490292242a40dc81b09da25ec321863f1196163c40d47858f0a04fa48bc6430c8218fc49281490ba626e44dd84b5122d249631f8147136e12d449285d5122126de320863f140e17544d949af85960b1412b481b804a190c31e84e70a920d1c4be8b4b09c2190c31f881a935b002c58945598c8618fc2ac49a589ce126a4c4c9890ab51ff63fe82ea93430bec3f045958b6a16524cec0c30095266e1c885b6933313b40be815a932f1fd438d499587fe0e0a4c9c149029d26465868003146d1d064c88741174926461c883991541263e0058940931b3b3439484c0931739a419049898e961e324c2c12f022926065c58b7705f62eca4bfc4eb06860caa4bec4eb0c8618fc748497b804a190c31e84e70a9525e62738548845708ac2e5497785ee134a4b9cbf30002328a4b2c3b705d51fde04680268fb72b2c56482d68e771fd406c4567832e159a0fbc73b029d07d613881c905ad06f609780fc81f3129c178403d81f206f401e8566837b13bc34684ef037a03e43ed8971025e1cf44b281f50d32001460b81f7069a06cc3fb41f5892e25947648e0b03ee07d41a681b3188d25c66e0896d801232a23edc03d0fb5259e57a8af305ad15e61c8857892c316d42ba4567805a159a0dec1bd007a25821bbc37703cd258601687db81f2159e2b380fc837b228c0de4703872232ba0dec4fb0e2a06f201ec8a300791a3624e849a897b04e407f437d81c21a82183c4a312c10b8e070859a807b1cf40c780f906fa125c76484ef060e1c0c01e819705c60d1c1d7897112da0ba21d7cc47001230b2171c699078a34a201ec70303ee00f41d741f79d9a1d5c39484971d9213ec254868d022a046c09782e303eb1a64606830305cd00f63818ecd0eae1ca424b8ec9007a0d34042869905ce2da46e084bd060612a43ed81f503ee3032381ce2112ce1a641a68c56860f3b34394818f1c72382c34c83470e0612a408a854d023604bc2aa8c17060e12fa4b8c2fb0606399c606496d868e0ef469480051cce2f724b3ce2112ca1a641a38e6685c70d1c171854d0aaa12fa4b2ce21000a307a3fbcc47000a2f0a1d7cdc118821a641a38005075d1c0e6e6819718a6399c0028c16876b0d3419043af9cce2fda1bec4fb0e2a06f40cb818f092e3b2474c896506fa1cb41d782e905d60d1c1da82fb0606399c5f043b59aae399c17e8be4875f354434c83471cce00145f1437d9caa3a841db83af076a1fdc1be840106460c9419b833506662d745b0870286fb125c3718e551d42354434c837d060e0d1c7338be286fb0cd41be82de92cb125c74c8ec91caa3a8427d8715037a065c4b283b705d21cb461c82fb1869259661b8c43080239d2486c3bb1219258e1db82e886e70dcc178496182620452050c0a10c1112f66e08e21097a38924afc22d028125762008e55092e3a8474c876492ab) (q (ReplayFast.packedGroup 6 0xf8c1ba465d864a143628683828ca312bc08a865102bd194e08a865182b60a4411386408b4713cc2d1464988c611942a9464389f20572320c1cf04da0b5a31fcab5145218f607980f1025e00820a9c0f301da06a4026404587723aaa00ac0f30fae03b43d780450f86188c03e8153059a0b0c108810d002a1eda311c0f301da03c441087990082201213ac5250a4e09d421ec43d0c311856764873e8baf12bc17845a38356057a2c8c45f013515be04582eb0ab319dc3764295852a116c06e427780d21b0c01a82770671141649e85a31021140e11a862289af10b43fa8eef0026183405d824702d5087610e856d0b79117622e829d0b4e18c21f7c4df0299027e1f7809e8987079c30d84c3040512fe13a84b7893613bc30d449583562662248c49d0ac215320fac5610a4d006e00d81f4891b006c30a437580360dd2243c01b09290b5e00d82d688ff05cc0ad4419824202ea206c77311ed0096053887e8037006c01283b086f725644ad85d312ad006e3a6801a863b0d1c328430f872a3a5a182c453051e0dea16ac2330c110b2e44288e3014a268a00dc01b05962ac2169c4dd00790b3e41988af015222b2165c01b00122dda162c041007e232a0a4c0690045051e1dd85b68243195434840e587fe04ca00dc6410c86009407284cf00360c2c090899101ca04843208643004a133c00d830b131d048673f80e50f8e048424884870ab2006c1a28643004a1904267830b09a2173c3f9863f091a11fc0a38b730bf610341d08b6b07fe27745028a0713de140c2b78949087625ba0a3c7f3024239fc19a80050922121c2ac801b01ca0d1432180250c82133c18585cf0fe618fc23f8a490bf6103452083ff13b90486072801b0ab2190c0128641099e0c2c4008a4481cb03943f984e10ab2051c5a987ff0241051e07287f309c2051c5a683ff00361fcc0128133066a2d0a099ce551d423a2474a81330639051e3f984e10ffe1fcc090c0250c8618f42798eaf0a91039634987f301ca05141f88149080a048427085cf1caa3b3472c8ea10e52053c4d78649023612fc0a38503124d051e2ac8afa81cb173c243847f08261fcc2708e730fe613842ac80e517461fcc00d8025027b395424b8ea11d320c94099c3471d360bd2072c4e101ca0c1411d814681cb3954042c6ff1cb2053c28285e68037006c04287f305aa2d3c2728e51003602143f982d5169e139473687f300360b540428b4f02662ecc0728926817f091c0a84085810a02fc09e4085810a040c16a86430c7a124423f82d3058a0d940db854e827b04cc00d82d50fe604f45a7866f10322eca09ec2d505960b4c2ac818d010a040c01286430c82124424382cf09a204f41a286c282672dd404240bf804a190c3208491091a13442678139061d02163208643004a106426882d3059e0b2c16280bf0832124423f808506ca0b4c16782cb058a04cc3e387f909de23b416a849108fe02141b287f909de26bc2eb848d08fe0f1c2c8865d0dcd1066042801b166a006c3f982d5169e13945bf834705a60b3c16582c501ca0c843778e5f08322ec41e287da81cb15645d687790fe5021600d80e5166a12dc329855900362eb416a8b4f0fe612442468487068a0c345b68335119627040c784d71cce0212329c01b16fe1fcc321863d069a153c0d98a6e8ca3063c46544b78036058416a8b4f0cde06f432840e581ca1904321802509a20b1416782cb05a602fe05f81391139039632180250c82133c17b84d105aa1fcc31e81330f8e153c07284ef031e06cc08684d90b5a12dc3c381c114bd12de16a85590fe61b8c25b86530faa05945c18a71069a1bc457d47d58fe62c3c3ea85df16311b8e16a82cb05a615640c687f30dc61f84512834d14751b8e2ac86430c7e18f44658943128e251427f86e28fc31fcc00187d5961e0d3452b4571877a081c2b847b79152248402087b68ef30cd45b646538ab2194a3b9c9b5014a22523a0c5fb0ee6179a378c405048e3b0a371c6f1177519fe20083808ce30164391466f8ab219fc5d64653976e059458e45ab8182063c02a44bb8776221a025c0c302a22454025436d91aa230c04087fa85bf174c46f42d9831a00ca0e0c34d0fc1007e1a6898a8037006c2d582df024212c42ac8641092212342438345061a12ec1d681c116e60cd400f89c90b1a19c45de41c18922121c2ac8345091a12c418682d505b20cd41b68b4309ba18fc31e8e55060a39641f8814f047605242f981c0897704842d58491090e15641a282df0ca6006a1b6c6430c7e12ea16cc5590c86190431f82d30596271c4e589c906da15b425a893b05b225aa329c48d092212c418684870742194c5b983350e82270a329c4dd1d9a125c72f86e305d22df43ea8b628b57006c09085ab0ab2164433745ab85aa15645a984e50eb22e0a16fc55905be2dc40048aa685bf006c16a81210962156432186410c7e1244246848705a60b2c16f85ab068a2d0c1868335138e272449d84b5031a246c07d85848b5712c4248848d061a0b7c00d82d5024215642488487068a2d0c19a836c85bf048425885590c8618fc248848d090e0b7c1a2830d06da12ee281850513a90db6321863f138e14044e542ff876e16da0a3c503028d0b7e31f801b09ba190c31e8e5510323964750814d029e194c0c7823b07e2153c2f983470ef1) (ReplayFast.packedGroup 6 0x2232104c05d01de03cc3d482091496006400b8883099a214a104c0f301e208242668020841303cc0788022810700a400b8a4a80c317e424082c300c218c4040c4ef0be9018607680ef108e19c402e85a110d601f43148ad480bb120407782c30b9e018431884a5041216842cf805d055a091c3388081014a223c435808306d9020607688c711e202041b6c35115750ab607680f109120b242e7861b01e6038c077849305a2235c3e589b510f220744d589750c6e10b4134808307a6113410b8287159a17ec56885c303ce26c40e3837100b501762e78481058618c42c584890592186c07680e301e20fcc20183fd055a0dec012863700ba029c2ff836d11aa0f4c39187170781017631b80ed01e6038c077883b0f46219c43b807d042e0a1c1e983c1159a1c6476f86010d021b5436e805d012d0ab607680ef07a1082603084890592173c30d80ed01de082415683d1815602a42ed884c855b173c24082c30c62162c07980ef10b60ab41e885ff014e1e8c1b8836910f614d443943d186f60f7411184890592173c30d80250c6e0ff41f980f301c603bc24982d107a21b24258876903ce16f42fe805b0fd6029c3d181c710f51fae07980ed0f56071c46c42ad89120b242e7861b004a0dec24082c30c62162c3f582ac90b703b407788db014e21f2012c0ed01de00923f5c0f301de17fc053828b0f4621741b8853710f517fe07980ed0f560dc41b488d90a6a23421bdc0ed01de03c43f580a70ff50ab615582a9055a0ff41f980ed01c603bc24982d107ba0f4436484b10ed21d3c0f385bd0bf6156c46c80a710f508262e7848105860184318858b09120b2430d80f301da038c24982d101e208240f3885b0bfe235c3e589b5103a26cc4d8863704d2088c1ee81c706e20dec051873501921ae22ffc0f301da038c11f82450ce2029447a88f70f6217fc479485b81e6038c07780f110f2225444987a90fde224411f82450bff18dc11183dd038e0dc439a837b8ed61d442de85fb0ab508262e7848105860184318858b09120b2430d80ed01de12c41bd823f048a17fc10486cb9126029447a42098ce2162c07980e301de18e411183dd0b7e1d7c3b3876b0d961d2c39a892107a224940528451089a031c3d4888b111e08240dd85470b4e216a492c0f301da1ec43e381bb11e614dc45a492181e603b449080a50f621f1c1b488f30a6a239a490c0f301de1ea43e38369112214d444545ff848e122416485cf0c3603b4077891b112a17fc5a884f3093d246e052842d11ed19c607680ef01e2201c05287ee87a318e411183dd0ce216fa1bdc0f301da038c07780f111ae1f2c4da8879103a26cc31b842d04460f742df87670ed21d2c3e389b10a6a269c22883690d91018624482c90b9e186c07980ed01c603bc24982d101e2191c31a890911da235c3e589b510f22074229842d07a2071c0e181bb136224441bd81e70992132c29c89b3133e269c1ee801906de0104392865500c10f46077887909120b242e7861b136a10b413480ed11ae114c14780f1103a03cc3e5863501c6124c16883d105761cd43c8876b1de6162c48d89b103ce12c449089b3098e267c1b783db00b52486077887909120b242e7861b136a10b42e880ed11ae114c078881d01e61f2c31a80e30b1a0f744d586c90b820dbc1b485fb133e0b944d382ed1701246e07187350ea203c440e80f30f96123c16683710f8e016c25883dd0b9626ca1e8c0ed11ae114c14780f1103a03cc3e58635091e0b34071821f042e088c10d891112ea26cc4b4891713620dc448d85cb1056162c2d289a91de626ac1e88742923712c4266855d133e1d3c1ed86c8922f124c16884c903cd245603286550db522ce03e82171166035a484c0ed01de17842ea840c91db03b407785d3004b009446e48af876e247216cc2d1059203bc07982d88edb1dc43b648ad849a05723acc2fb0eb122a6005833c87ab0f542b585bc913b228c318483389f20caa415c2310afe1732407c4f3101d0dd6341837501f1208627485f684330e6c2018218903713a430885f4903307cc2c4480f8362057a402c39307011c061c087010bcd200607980ef00691a9631486a48fff07cc07f47f981e603b402747f381e603b41ad804e8fc303cc07680ef006a0c9c02747db8bf6242a38ec7c509ca1c723ebc169019d0356229828f01a908b6134860a844b08b411281168fab062408047c7838e0dc42ae43cf84460f7404b880f00c90f2e1e7847b07951f0e01f828b01ad1ede11381cb021a05022a6c2230b7911762018380830f061c0c082d682ff05fc0c282d686e70bd42a6854f09de1172159c2b306e6079a3adc4a90eb5175e2788361065511961dc837e87c7128c08b401b822e0a64112801a8547175c17a83e30791037e151846501bd1e1e0bb87788e9b13e414c829102bd115627c874d020203f40ae826b0f0d07362a48553039a079a1bac45506e91ebe4cb860a8ef305740ad80fd02021d3413587788f3313cc0ad478789f2190c0ad87798526072c16b474d820208b407e473f826e03fa394c1770f0a08b408046f1825e1b8a373c4a903660462371c0fd04e203fa36cc5ad0b620f942e646938c3e17da30ac4af023113062da8615098119761ff865c8ca713340a141a9835213cc25486530db119be1db876284db057c136815a86eb))) (q (ReplayFast.packedGroup 6 0x3ec21d8143031a128c1f6442781e2207407987cb01da235c077828f0192031414582870c8e0f3c4ab897501d6003400b87b7122103360668371038e016c15d80b90cd6200c35c80c3012903360e380cc860b071c1118269060a033606680cb057619ac35c430584d210b41b881c707ba088c02d84770192028c35c410f8b7a0184078881d01de21e407987cb01da235c02e848f059a038c164848909fe043c10f8217043624444ba8969122e113c4d8864706e2114c213861d0b92140c3b9858b133e10b41ed8304884f03c440e80ef10f203b446b80e30ad215fc2be89a90ee6109c1eb87ae8b7b018407688d700ba03bc31d86350c6e28844d886470ee617ac297849a821f018430084ff021e03c440e80ef10f203cc3e580ed11ae017424782cd01c60aec06c866b100616fc3fa899f0bfa244400b86d3135216f42e684c70e9226c22fec0610c0213fc08780f30f96017448b85fd06e226c2300c0ed11ae03bc14782870c8e113c4ba44ff81de018443c80ed11ae0b24244826104d225a427f87728bfb03c440e80ef10f203cc3e580ed11ae123c07182bb01b2200c3fa85bf133e140c2de89a9084e0f5c038805b018e02522dfc66b03d916f62b4857b0ee610b4305410f81e61f2c0e181c71222245c4d8406180ba03cc07680e301de19c403080a504ba1ec4087846908ea11bc1eb83d307b60f7447788f111c223d40ce852d0c8e11342cf87350386071c45583a111e5167e24780ed043e086c45588bf0afe140a226c48f059a03b43c887830c42162c2e485690af61132296c48f09020b34161859f0289067607680ef04fa0a0c463844f0c8d043e0768061014a03cc3d8825d0ce2017416680e301de0b2408788ab002e070c10f819d0c8e14b4479863b06e216f413e88c7089e23d425a881300ce01bc33388bf00b21a9c2e082210ad207122dec21f0386005c15d85a18cd6019a296c0f301da1ec407185350a6e239c02988b506d21fc413f8a1512290676338821f01e603b405287b10386005c12e80e30c6a0a0c39a82bb0f2219ac033846b0c11043e0768061014a03cc3d8867100ba038c07782c90912067408782a9042e088c10d88c711ea22fc48b88f306e2113c32384fd0b161694478844b0c421e3c364891b09ff15f430e44fd81da029407987b104ba123c16686eb0b9624f448d88f7096215a4305877f0e961f1a227c48f09020b3416185a1028b22742e5410f80c20294076805d01de043c13f8283048222d4323853711e6051447b85470a7a113c24082c30bea18c2227c62917722d6427e84ff033239cc5cd41458592122430d85eb0781043e03080a5033a03cc07687b100ba038c07782c90912043c0dd81c7116a23cc29683a10a7214dc47088e70c8e17dc1b7844f0c36182448d8742821f0184052819d01e603b43d8825d0ce2017424780e30e6a0aec3c1866b03da238408788bf028a23d428185690afa246c226c60b11ed051603080a501da043c45f867101e61ec4071819d04ba033c0b482bb0cd607b447083a111e61b5436687350f060b2424481450c3a160412488ee821f038c03080a5033a097406781690ce201bc0878098849301c40078098828b018412e80a500ba03b407782c905a2246c47b86ab0c1615b428088bf059e03ec0c6814504910e8624982d10996079a0f6c01906de019a0cec0ed0c7618e4479891711e9043e03080ed014a19c4079800f0f61018633882cd01e603b407180ef0592122416888470f520a0403088950c3a15a4087857d0af621944468259043601d41eb8a17033a214c48b8891038e033c0b48ea9013207b4006801901ea194c441419d802e070c3eb8098821f122416480ef00c2225430d861d0ad203b4423828101e61ea4338849305a2224c11183dd06da079c44881c706e20e842f5819d04b6096442b88650936043c4298017096a17043b383d58caa019a087c2cd05920b4407d818d027e043c0af419d81de03cc3d48371038e0f7411186390ad203b442380e30e6a1b5415d876b0ea21a5432b866b0b82153425984b51106156c1ea819d089a00fc02088610a8e222a226c0ef03360f0443043d581de03cc3d480ed108e123c2498451089a032c445888f00ca0bb41e8c00d0621067626f819d0e650f062a1849a833b03bc07987a9038e03b44238ebf033a21842a3888b00821ae20cec7c3007e39940ce43a181de018444a848905921ac430d436d89120b24451861a81d7120416185eb093e2272030c0ed01de211c140867104be0184449822307ba03ac104c5f9010103ae31b80ef01e61ea4076884700ba1204071849305a20b0c5dc80eb0c62191c22982090962079c44881c70141082607680ef108e114c31b80f30f52038c1048891038e0dc439a805b0ed6180c2e0420981da03bc42384530c6e03cc3d480e30c121e2c3c7879100b21cd42e081bb0c062184364853906d2222a075c63701de03cc3d4805d01da038c2c58209096216fc3af876b04661cd40dd81c710c2224429b80eb0c8d08262c5863701de03cc3d4848f01c6124c24482d103ce22440e387350ed616f41ea856907422232030c25f0c6e17e407680ef108e0a0407987a90ce2017424782cd01c6124c16880610be6191c10481e70b961734448858b0ad2071c07587890f221fd439a860b0436109443282ad8afe) (q (ReplayFast.packedGroup 6 0x1e7407588490c76071c1b8814500b2191c35882830c36182442687890f1a08cc20f825f0fea1d2c36e860b0aba0f742b484b10b9a212a02cc14501de018404180ab01e603b4054879d01d621241b8863b01c60b2424481c5021e01643e3874f0d92107c426861b0bd6126a02cc061010602ac05481c5028a03bc07980ed0f3a03ac4248371038e18ec07887e700ba123c16680e30592122416884b1045a162c314861b1772213420f825f0a021c6c39186c9059e1fd402c860b0ad217344258223096a087415d8831106e09f407d8839041e04fa116c10f09020b0c101863084430f54392410f81de03cc076879d06e2071c07887e7091e0b3424e84a7095212942a185410b9620d402988411096010c5398a6314da296425984b50ae2043a0e2c0ef01da03c43f383d307ba2114296884a828b03bc0308083015202ac07684451082111c32384890a82051412f8259109a12fc41b41458106018405580a901da03bc2238647088a21042a3883504fe03c43f38443108a14b4425822301e61e74075884906e2071c31d848f01c6124c77682bb096212cc335883d05da0c44006806681d7018404180a9015603b407780eb088e11143238535108103ae0308083015602a40a280eb01da03bc24982d103ce0db4426825f083e18dc079879d01e21f9c02e848f059a038c36487810d52182c2b481c5107a0064110884b122e17240148a4b0c5217ca110c56901da03bc24784890ad60eac42141c58ad203b4077849305a2079c1b6884d096203cc3ce80f10fce0b34164822d0742212c418856d002e070c11081c5106d051607680f101de1f9c1ed83dd107a08b442540eb810603b403080ab015203bc24982d103ce0db4426825f0c6e03cc3ce80f10fce0174071846b06d20dbc420883d0a6a14e41168647106a212c14181bb04460282041c06100ba03cc07680e301de0b24249848905a20dec041883b0f5603ac0a2885b044616f4235837106d20dbc46c88d1119a14d429c84c30c8e22c4012828d037609a405045bd80c20dec0a2885b07ba03ac07680ef010620ec21080f30f56017407185bd0c8e111c36484770f1e028c3028609055607b430188cd002e0e84452460580c20dec0a2885b07ba038c07680ef010620ec21080eb0b7a191c22386048b7b03ac030837b028a216c1ee80ed01de020c41d842101c616f423b80a301e61eac31988d10ca614dc45881bb0086018a329c0ed010603ac030837b028a216c1ee80ef1076108407185bd0c0b11dc07986050f5518ce075806106f6051442d83dd01da03bc041883b0842038c2de847701e61eac29a86058fd6003c301c0a300cd16f603080ed01061114213c8d1051314ec131c5410935092607682ed06b223342598b8e828b03ac076808300c203bc1248263028a110c22388d50a5a191a075c0ed01060174077849305a218ec31a86371442236432388dd01d6079a131c0ed010603bc41d806106f6123c16683d707a60f6c46988d5119a14b4323822d0fd6109c2e585cd105616942bd88bb11860094131806f04360a243684427845a1fac07688d9049203cc3d584b1099a229400b80670cd61d3c2ae422d89260b44116424981da03cc3d5849305a20dc41b788d9119a08b626381e6828b018407680ef010620ec21080f30f560dec071849305a21b2438d84770f023bbc0518681028a23640f38917098e229446681c303d9051603080ed01de020c41d842101e61eac1bd805d059212240e381450ad2187401286ab0a020b3c1168195117508b607680f30f560b341648067002e07e407d88a4828b03b407987ab01de20ec1648489045a237430e857b0afa234c45d821b0491020e07980ef00c2029c3d1808310f60dc40e380ed028a191c31a842708920dec02e848f059a038c16484890c121e343c7874b0aba12c4358861b004a107c36483dd10b617342b487890fea1e3c07180ef083e182c364826307ae218c2bf8874810703b407781450c8e18d421380f300c2029c3d1844906f6017424982d101e2079c258836d0c1200942f9878b0f1e1e4420f8bb900b216f442d8917098e020c42845bd81e603bc3d180e304460f742e086c90c0a0da439a8873037614e442e414581e603bc03080a70f460174076849305a2051443d81e70a6e14d442e8053007e228c53b414581de0184053837b00ba123c24082cd058614f42de885b089e219c03e8ad50c5205122dec0f301de029c3d1885d007e0dc40e3863b08920dec07183dd0b7a11dc051800f00c916f6077848f01e603b416484930912107c43f861b06da17ac24d84a70a82014c53684b3061a21ba29ec53d0781109e07980ef00c2029c3d1837b01da0aac14780c9018a0a2c143864710ba219c29b844f10f6216c1b8810f801e0f3a030c0ed01de018446b84271362043c27fc28f0516191c29b8956821f03bc030887901da235c24982d1084e26c40f3836d0ee609a421680f1103a043c4d983dd044616f407987cb00ba038c27f864708a618243c787910d921cd41b481bb0bfb269c29c895689ff03cc3e580ed11ae038c29b853512ae269c0dd845106d2016a21dc4530c65109e0788061103a043c4d983dd044616f4077887901e61f2c07688d7059a038c164848905a2071c1b883050ee6186c21380cd04c2099405b89691272204c00680171222) (ReplayFast.packedGroup 6 0x2f44d88637016e03c440e8053091e0b3407185cd0c0211042638911133e087c2df82ba874315a407987cb091e0b3416480bb05be06540e181c7122226c422082890ada1fb44b4419581760b7c07987cb01da235c01e80bd1362147c4d1836b032a1954031803f008217f20cac03d01760b7c078881d059a0b24348819512d206240fc40bd885a18dc05b80f30f9603c440e80ed11ae014c01e84fb091e0b3407180ef060a0dc414485cd0c0212c41f3874f0ea21d2c33587350742085c48882630a06113c4cf864707b6114c39240bb816e03c440e803d0a3a14844d889a3085602ec34880bd00e226a4130c489091e0e9205dc0f30f960dc40e3803d09f602ea05bc053007a0abc158826504c202dc134893912d226d428e89b10a0203cc3e5837101e2207401e84fb091e019c409866b07ae0f743a789a9051203a4258882a8a0303cc3e580f1001e2072275c60f06d6265a261c1c706e2193225fc0ef01e61ea443c8053007a06fc0e388570a3a103225bc481058612ce0e28630884f146c476441986e21b841f3431d86d61c6c37c833a85ab03b4029803d103608bc03a80a706f615ec4698071083101d6029822f06f600f440d856909f603b4077831d0c8e0b542bd857d10ea218c03a8419955e101402c8a9a85ab03b4077883b051e112401288ed083e0b54303422f807a206c2b4805309f603b407780a901560c7432385e1088e0a0c117884d04be157c16ac2d50eed08be07680f101de1f9c2bd857d108620dc03a8aae83d703b40778053007a206c18e8647108e0a04338856901c608fc484857b0afa2234432821b00ea036411781ea881b03b40778891014a23ca1eac1c506d90e8600b806686db123c16685cb0ac200f218ec481058618c42ce89a48513014c14489b285bf014c07680ef081905660bc8158851303b407786ca84c7014c07680ef12ea230c05388668413139c2b0849d0a9507162738edc8243139c346410f86c21442069c1c70ab502ee3a5855a813b071c1b8872081030f74483405989d60d0c196405395ca002453f403d81de00f40b0882c807b0514087805901de03cc01e87c90fa207143d28053160900f604082c905a2034c0c6810f00b203cc244803d0c362c1404e80bb0242176c2e987ce82431f342f087e4817712041618631094a124c244849b09e20d1204ec059160a1224164861b021e2be407987cb0fba17542fd87df15fa07cc76c844f0b0900f6358803d09ea0cbc27a8262807b1ac4040805915f22b8426f8aef0c5200f4580405380a60a042e780590842097404e80ba81a7043c02c80ef00a6123c24080f301e21e4c3dc87bd0f3e0a0422481210842097405d868b0d2a034c03f87bb0d6218a41e4412181e60b24244861b160a176c3df410f828a03bc079810f00b203b40408ae100a603cc0908aef058a294c3fc831d0099048602c8ae502420014516412181de016457c808105a20b2410e818d15c2137c02982c3001a18f456e822d14a606dc01f886d0d5a3b6c287850b038e0dc4033812110c2255c12f842d0831048602c8af901022b8426f82d1059208740c6863d15ba08b4529886d0d5a3b6c287800d00a60824090422d81e6123c24980f10fe6052401081390619048656e8ae109be03bc16882c314a606dc01f8ec710ba1ab42108edb0a1e142c13481c706e202ec0908066843b03cc07780328413176c10484f5160908263ba8b04838b03cc16484890b9e176c30d87d2810303bc07980591daa020209fc50d064503ae1ff8e72810304fc56c405d89b61f6a029c05d01d6020402985eb09361504288413f80162b92029c05900ba03ac040805315c205142f5813f02c2057209fc05901022be457784dd0bf2242a029caef027e014c0a2c3311001014e39e8aeb0bd6126c07980ed0952150c2a08add00a6294c1a68197119504fe07980ef021f0584019408181020172075c6b100b9020e04185db0baa23e2041c2df11ad01760768059160a017404180eb11ae22c42e9853d11bd03ae07685db0baa22d429e88f8810703b402c8b0500ba03cc07585db0baa1ec447c80830512239a075c0ed00b22c1402e80f311ae1eac2e98083084e237a030c53b093501760768059160a1224164861b00c2017450c82cd05a20b0c47b88dd0842178412e890101d6043c13f824311722b842a3819912ce0ffc577410f81da03cc3da81c701c60aec33680ba81d703c4076880d042e088c464844f11fd020e0c780f301da0d1c041406180b203b407982c90912018430d8b0501d604fc47b88dd0f6a178448085370a6a043c04188b8827f0b4424980ed09120b24030861b00b22c1407581e709020b0c0a288d70ba604fc46f4145890203b416185db0baa23e409fc6310a56127a075c8d911e6176c47d40618d6203ac02e805901da12240788209021e202447488fb0a820182087c0ed09260b440f3853506da23aa075c05d00b20824358849305a203ac45181e681d70d1c07980ed0f6603ac45b808380a6020a075c48901da23ec07888090a86018625f88c100de29fa02ec0ef01e603b43ce80590592122402e884d0c361ac403085430a8220d402988410107010c529406189120b2425b405d81da03bc423883b00b217e42ed80811609016624782cd01e603b407180ef05921224078805d00c2020c05580a90fce))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc009887900a603b4423828101e61ea40408467012a02e432380bb019a019433180bd04660fe2066c0f101de1fbc079800f0f5102f604a80ef002621e416f825f0c6e03b4423828101e21fbc01e84fb091e0b3407186650cd61fd415d855f044615a42e482888177004c07780ed108e03cc3d48041111600fc43080530172191c04a806310f200f427d85390876262420640b981de03b4009884701e61ea405c888b017600fc2a388608177004c07780b911160b7c0408425111a03b402984290596119c43c825f0c6e018c423828101e21fbc07987a901c622cc435844f0512088c36d82bb0caa1a5c03280d7001a006403f8883111e0bb41ce40b981de004c16f808101da119c43c825f0c6e018c423828101e21fbc07987a901c60104459886b089e029614482230329025616f80ed01de004c43c8053007a120416185cf0baa12cc323408181de004c43c82df04be18dc03180ed108e0a0407887ef01e61ea402980e3012a175432380611116010422888b3010221ac227828880c3173c24082c301da03bc02982df002621e42ea86470c621294030409581de004c43c825f0c6e018c0768847050203c43f78053007a13ec24782cd01c618343bb87810f0608cc39a82170446086c435828910ca113c32384530c421b242c583d7055a1722031c0ef002621e407680f30f52014c01e836b06e20da4165840d1116144c131405b8a6a191a009c053007a13ec07680950ce2029405c80bb00b60aa4122819d05120f7400982df12361aac3be816900c601b404c406380a6025405280ed01e61ec433880b90176016c01e84fb048a004c48d82df0d561e042df88e10efe1d2c13f88b504fa231c006801711561edc25884cb07ce1032009c053012a19c405280b90176016c0ce828907ba03b407782830c8e09fc45a827d118e090407987b104ba00f427d80e30a6e10341b88013059e1484471842b017a1d3c33586850d92018c19d834f0a8e239a05ec0f301da1ec41b880d280270dc40b586bf002619ac3a3806701d2003400b84b10f6e22aa05dc0f301da014c04a80a5007a03bc31d8637081a23dc28d851d007502e607980ed00a6025405287b1038e103401e80ef037e0b3c28a81bb116a14cc24d405b81da014c04a80a504ba19c407180ef0592122402d846908de0f4c1eb83dd07b623c4477828911c214b42cf86470e6a11342e789090af6186202dc0ed00a602540528671007a13ec077805b042e088c10d88c7051222fc2278647016e0b7c48d89090d561e043bb82330172112c47885a506da13f420640b981e603b40298095014a1ec407186c906e21884206858b06d902de01e82c9091215f4041c8210c31016e07980ed00a6025405287b104ba19c401e84fb091e038c07784930db61cd406c82bb0d7a1bec3a58783100616fc47080b70176020c02d891b085602e416580990a36003420683130962130a041c053012a029407680f30f62097401e84fb08ce156c20680bd05be183404185350a6e1fc447340bd81da014c04a80a504ba00f427d80ef0a3a146c16788e3115205ba05dc0e3012a097406c80b70db6195407980ed00a6029403187b0816f03cc0768053012a02943d8825d007a13ec077836b06e20b2c206851b0a3e0b7c26b82ce812b014c01e80f301da038c07780f111ae20743e580b7017a099c144863907ba02ec40d84b70c8e0a3c06689b109ce02544d382638a62126a04ac0e300a603b446b80f30f9603c440e8267051218e41ee80bd016e03bc01e80bb103612dc323828f019a26c4229809509f60da40208195037e24e428e82df085a1b243c0860e832b1b6c32a8062817703c440e826705120f7431c80bd016e03cc3e580ed11ae014c01e80e30592122405d89b1060a071c1b880cd136a0324062828b050e18641e7895704c613a40068017003224444cf87e90f6d02ee07688d700a603bc27f8267051218e405e8095016e03cc01e84fb01c603bc05d8735032a1e0c01d851b05be10b430740bb81e22074133828907ba18e404a80b701e61f2c07688d700a600f427d80e301de06fc0dd893912ae02ec28f853705be268c323842d0c1e0dac229899684cf02f404a80b701e61f2c078881d00a600f427d848f059a038c3008267143e173425884c31362110426389110052005c523426780a6180405e8095016e03cc3e580f1103a03b446b803d09f6038c077881b096e191c31a82671362071c066873508de0f5c3c189a90c1e15ec4da426787aa00f205ec095016e03c440e803d09f60adc111821b051225a405e857d0afe0b7c4d4807101cd02f6078881d04460a2410b8263043e244415a803d091e0b341648489088214144d88619017a0b7a04ac0f1103a00f424782c9091215a428089b50c32025410b822304c614141444095891215a4078881d091e025403883a51351025607987cb074224e40df80b701e2207402980e3012a11d423783dd0d3e0a2433686010575025601e82c9091215a428089b50c3213a407987cb074224e40df80f1103a123c249867d133e02542388813001a005c48887e90625025607987cb01e220741d089390cfa267c0df8569016e03b446b8053091e038c34f82670d1e19b400b81691222025428180c5051218e415d45018a020a242b589a90ad20982280c56901e61f2c1d08939037e) (q (ReplayFast.packedGroup 6 0x229400b809301060dac1b888cf11b2147c1678265058201d2049c0ed00862294030801300a600f42ff837b01da03cc3d58017038603bc41d842107ba18e427d80e30c061d4423b844511a2024c29a88d8812712d41f3404381da03cc3d58053007a03bc02187eb037e06ec16788b10a3e233c1b585370105010e00980ed01de20ec21080f30f560184029837b044618e401e84fb01c6010c323808101060dac1b88369119e2364468851f0a3614e4167802511620994306828d0e75020e029801301da03bc3238081088e20ec210806106f60f7431c803d09f6038c16484890d921e0435580830049020616484890b9e1864476406380320dbc1104043802603b4077883b084203cc3d5806100a60dec1ee8639007a13ec0718063008612c42b0841911b1010e07680f30f56123c07184930102236429a85ff0a6e234436e847711623b5c051860300860d4c0f6800d05c20c44466408189f6038c04e406381da014c009837b00c200f427d846b07f6111422188d111aa018c29a88d901da03cc3d5848f09260924069874f0ea216fc30183d11199018e076846b09f612c403180e90ac22362031c0ed07fa03bc41d842101e61eac1bd84fb059212243a787470b7e1fd446686ab098a0094408861880c3004c029803d09f6123c16680f301da03c403080a701521eac3fd88db00c6020428185cd0882233425888d90fd602da040c01300a6018405380ed0152236c210803d09f603bc2b4881b096e0b543238025088e23b4134860f0eee08cc04082ab0c1102062b4806100a6004c05480a701da236c16a802504d2108401e84fb0c1e1e0403180ed01e21fec07987ab091e0b342df88cd099a0202031c01300a6018405380ed0152236c07887fb01e61eac210803d09f603bc452801700c615a440d84b705aa191c01288ed04d2183c3be81690da6234c2bf88bb00de2aba031c0530026018405480f101da029c3fd80f30f56005c0e188db091e0b342e6806300ce03b407987ab091e03c43fd80170912199c0b486d300eb0eac469406386e20dbc46c84c7119901860098053007a13ec24782cd01e603bc03180750b9a0184052837b0f46024c05c837106de21ec263886e817303cc07787a310a2005c0e180b900c9024e07980ef0f46214400b81c3043e03b441d82cd091e173425884fb01c60b2406180c90ac221ec31d83e709861d3c3a8880301a2024c09480f503c607e443140b981e603bc3d18851002e070c076883b08920b3424785cd0962038c24480f10cd6028c3a780e910f6131c014886f14260f6c23b841b075621d2052c2cd091e004c03a85cd0962014c01e80ed01de02ac41880a50ac22122052c0ed01e203bc029801301561f9c079879d002e070c01e84fb06e202941f3406180a6004c03182cd091e01d42e684b1007a13ec0308503017603cc077837b0f4621ec05c886e81770b34247801300ea17342588053007a13ec07980ed01de03c4055879d0fce212441e80b9838e02de1b883e7003202962d0874e80c703b4077885b0156212a030c013091e0b34077806110fa01d422040618026014c24782cd01da03bc055884b045e1102009c053007a123c16680f301de004c43c87a900c6070c0e38853081a018414484c9010307142e54061807a004c031805301de21e407987a9038e103404081bf10ae14540e188530376218415a80ed108e03c43f782cd05860f74030809700fa01fc435888f021a08442d4849a80c3004c03184bf05be03bc07987a9037e215c01e805310f2071c206851f110a10a41b582b1057203b442384fb01c619ec0b487f50e46183422880611115025606180cb0cd2025a040c0ef01e61ea40e18853037e215c07887ef059a0b4400680191106132c0c4814280c703b40778013108e03c43f780f30f5221e4029803d059a0b440408063018600fc02088611116151c04a82af04b6096442b88650a3202dc14483dd014a025c00680170032214c44180fb0fd2050a052c0ef0026018c076884701e61ea401f88610082222c2a3887900a6191c05280cb050219e204ac0ed01de014c009808100c6211c07987a9007e2184020888b0a8e191c31a80a50196030c43c828101e21fbc24782cd01c602e405d8289012a1b54067823302d2188404b858b07ae17242bd888c81770f74111816c817303bc00980f30f5203c400787ee814b03bc07980130f5203b4423806300a6030c0408879050203c43f7803d01c60b2424485cf047e186425b86470c6a07ac14483dd0446033c0b4800f012d018e040806301de004c43c805301da211c14080f10fde03cc3d4803d01c60b2424480b90b9e08fc30c84b70c8e18d40f580a4817303bc00980f10fde03cc3d4800f0102018c077801310f203b4423828101e61ea401e848f059a038c032866b017202ec14485c9012a1bac40d88651442096415d40bb81de03cc00987a900c603b442380f10fde123c24083cf00fe0f2444740b981de03cc00987a900c6019433182330cd621e40768847050203c43f780530b1602e414483cf00fa01fc063886b111e18842d3864681730204077801310f203b44238281007a038c04a80bb0576096c12c885710ca146405c80b6817703bc029803d01da18d4510864709d202e62ce849a812b03c407780130fde085c10d886b10ca113c05b408180c6) (ReplayFast.packedGroup 6 0x50a120c00b1a4d08fe0058cc6846f0e546084233800e000c5e7422f84aa05720fcc003001607e2110c00919ed085e03481eb08b6013a108c00303f3001c5e541f787220e4c66e41ed87723ac423241eb80d2399c02781e3853e03720e3c00918b5070e1dc8284837f0ee417441bb80c230ea0d4c1ab0231029e0538c3b033b001c613419587c20e8a01bc47909060f1a019c033006e10fc19c4183875a1a0a0b7c03306f200e2013c30b004d05b611885cc82d7138c398416984e209ac32141598bf6179a094c435007102a619f80a8821b17b4137861881d30a4c08c40e788b6026a06cc18b03060b5a06bc1610476190a069c401064503461ac832f06ea0caa067c80b0131033612a858e819710bc21b832c8193047c05ec20702120df40a540bb86aa0cfc19540b985d602de1a38903065d02d61d48483074d02ae1ff84e11d2d02a61a08486814f002c03040a5816a058401c40a389ca159a042c4df0109028626e8698813f129c1b9409d8ca2185204bc00f0919025613480e680a71274029409389de3b72041c4ed02b1020627786a480eb139c248407383521b9a037c4e50641019611b809e80c707cc76c823b03ed01860048c2480b709e421c861a80a71584268404392a221840378814807b105c23c841480770ef417440258866186200bc1c9036d004e0c480fc801f03b40778053004a191c009800f015602a401e803b002e11144208541102212da01dc5cf096d005e07680ef00a6009432380610026003c05480f101561f9c1ee80f30f3a18e401e84fb01c600ec153827f106a010c00b884d0c1a1e0436483710a6e212200bc03d00c218e40298013001e02a405580ed01e203bc3f383dd00760a9c012864704fe20d402180170d82090415580f30f3a13ec071816b00b60b3a021c0ed01de107c20e884d107e145c1e0403b81da03bc02980610026003c05480f101561f9c1ee80f30f3a18e401e84fb00761d4402182cf04b606fc00b8471083e1074426883f0a36156c42440178f0613ec07680e301de11dc30680171099010e07780f301da1e74071804308ee0dac1b8883f0a3e2122021c0ed01de018a01dc06100a6004c00780a901da03c407780ab0fce088c079879d0c7200f40718043059e00ec031c41f083a2134290883e8077014c07780ed0026003c05580e300c218e405480f30f3a03c43f3822300860b3c1ee803d09f600ec426805b8a3a0274424404384b606fc39a403b80c2014c009800f015203b407880ef01561f9c11183dd01e61e7431c803d09f6038c12f860d0e6a1e040e381bf0d922124167836b0a3e20fa012c06100a6004c00780a901da03c407780ab0fce088c1ee80f30f3a18e401e84fb01c617842238283004a213420f825f0c1a1e043c186c90e6a0dac1b881bf107e212428f82ce804b003c1418013088e17840308053015203b407880ef01561f9c11180f30f3a18e401e80e3004a107441f851b0a42212416781c704b60282012c03d00a6004c00780a90156005c14184470bc2018407680f101de1f9c1ee863901c61b7411986210b161634422848f09020f2200bc0ef01e603b43ce836b06e220fc28d8848801f018431c801300a600f427d80f301da038c077837b07ba005c2b4881b0086029c21087ab096e191c223800f00320dbc031805b0d920ac40df87810c1e0b3c28e8024801f004c07680ef00a600f400b881b0086029c25b8647088e03cc3d584210ad201841bd83dd0c7213ec07188cd001e0cc41b5831d0d92101418b83190ed21e04468854d0c0e00ec17280250a32126c1778b88801f004c0298043014e03b446680ef007a005c40d84b70c8e111c210856900c20dec11183dd0c7213ec2478493119e003c02d85130a36009436b84b108da0c3202dc0ed01e61eac07188d90fd60dc4110400f81da03cc00787aa8087014c009837b01e603bc3d1800f01da03bc029803d002e206c25b8647002620ec22480f30f4615a4030837b04460f7431c84fb01c6010c02d887b00ca0ac40df88550a3e147443884eb0049019607780e306f603cc3d180ed1076112402d887b051e020c1b58075084e21c202dc1c706e2020a021c0ef00a600f400b881b00260dec20f841b07e6009443a858110c601cc557401780a6004c00b8043014e03bc20d826110e9005e07980ef0026014c02180a70f46005c43d8371038e1124030837b04460f7431c80e308ee028c007809500c9005e077801300a6010c053844900c20dec1ee8639007a038c052801710a2016c23b86c901461e04049808110a9024e05280ef09f60b34164851d004a18943f68862810303cc07787a3091e124c0df8067001a006443784cb0625016e00980530086029c07780f30f4601841bd82230c7200f4076836b06d221c4439851f10aa14d40df8647051e020403a4017807a014c00980a7014a03cc07787a3089201841bd822307ba18e407680e301260dac1b4887110e6146c01280170ba6016a00bc0a701de03cc3d180e306f61124052809306d621c428d80250a3e108c00b81c309f601d430680c50efa05a404b40a581de107c20e80250a3621c2049c0170386020e04a84770146019203ac0f301de1e8c27d80e308e20dac438851f0a36108c01287350f061832021c06100a6004c1bd8223007a123c07980ed01de12243d5883b0086))) (q (ReplayFast.packedGroup 6 0x336c0b084df1215051e1dd82f1028e0dfc26f870719b61d5c1e0814b19b90996451805a845f32440bb822e848b125c76483b705d20b6c2db413182620f8a11cc0ff020204b40bf4225876e0dfa0f6c4d90195070e7648e99037e0b6c232415989f2091205ac40305c9006e251801a812b136c0ac405b80b600240f680b50012016c04a81c30772089411c8ced04b313940b9422580b6002405a8cb7198613840b941c385e2070c67040b58012016c05a81ed991231dc27182f118f63164065c3b904b216da05ac225001202541dc81ed016a08e406582599d9a397c16d81be8197136424d84a9094a32c40658d068473138c37a40b583da089404a800900b602d466141ed812a0894004829f08ca0bec17e8e9903da125c00584df09c6327c67e8d0317ae04e400941ed812a08940f683470012016c661825912fe32f204ac00900b6317c6388a7d09c6100c1238e97092e395474e838505521a2472c86ff0162053c2f385f91032316c0b28094844b002402d82f119c2318c0e1ccb5048e100c27182f11caa041472c8005016602fc5e680c10186063c4a7405b8636016a0b9c40107923a5a02dc4f30dca016a05ac4030471016e279800905e2016c05a81c319be321c6378d0719d60ee40b941c385e2070c6318c5918e231941db817283870bc410383bb038631f46448c7b07fe089411cc2db08e5070e1dd820705e2070c065822586fe16dc14f870705ee0bf41148e4b06ea022413281088387338466a81738736138439b40b5994a31d462e83710386329a02dc00905e20f2c1e8805b19be321c6378d070772100c1cd804508e63a541a382fb1d1206644198cfb09b610c42088d0108b2158424e854880b70bc402d8c6318b231c41db839b0bb23a541a38e8909b625fc635405b85e2081c1dd805b016a322463d8407093a320417d875912c611cc37485dd05c502d617880b501970e4400582db08e615c4201811b1a0a1ffc64f40b5877633841cd8707048a08a41128c2880b70eec103837f0e0e08a47258757011223140848599011a063c08d85b304da056c0af81dd03b609444c18239016a032c1d18585091e016c0b982d687a30024543800b0f0e322a1e7c3bb01790bc625382f087930b7473943a58016316a1d0cc8314fe05e21a8c4ed07490bc61a882f0826f07cc3ff8101026e05fc129820d1db10bc6253800905e203444d28cbc8433030c10c42f186aa0e844d280d105e10e861d089a501a20024641412980b20d0c0c481290fa90f0e200870f0dee1d921e0c1f30fa90eae25389a487531584269436d8c220db21d3c11b12ed0db62c4858501960db21d2c17d0686149a00ec01d0ac2027a1d0c4e512b90e7630885888447088c04c43819b2a13846d4437b89c613947204379818602ca0bcc4ed02f10dd65eb84e1179d05e60bc877886e713841ff8e9c86e332c42708ca686db0fa41d140d1801603421b5c2471d8d0d5625383b086333a6418c434f9db614220dcccc115561e1a0cdc3bb121a2314103839b0b36031406180c7021218240dc878d0d8a066a04cc0990d021e42068c4a701a10c860048c58861716c429d82f4822f18f408b41338012329a068c3b101a103960c78ece81a3034409982b500120cd426e873d01ca3222099c30b01a2080c099832109b6137c1a78dfc86430d54004836b07220c84676436b99da33a412381f31d0a04021aac00906d632da1a7c34f06a90dae54d835486b305dc080430b86160c54004835886170024639800901a2324c099c4dd02650896061890c82670cd4099402782720c2c112802686d3170c080833f8b0e016c2c243078b0e161430983a2844b019426a41178de2261409781bd022e03fc0e48299044a0b5a00dc307026203fc00d80fc81a30cfc26d800906d20344253834081a32abc068436989ba136c0a18ced094e0fb21acca8101a2324a19fc009126a31fc19f8a9f01a10cfe67183351ce610141ac8cf7067e0b4c67a4359953e32e41aac4f30f0d0d4e3c3834f82ee087204fc3630366027c37340d189e203421a0c4f509350cfe0498cf6867717e440c4323825e1ffa190c4030bf6091c380431d8e4e15da18cc3ad07350c5e0048c8c8627002465c4311873232e2184ce8f11350c160b0875485e30024673414389ba0c1200ec36303661d6c00e814300a100761b181b30eb6014400e82f082671004099430589be32da179c3c306120bca122c3610489092e26e824a84ef120c245834504ed0bbe0038c6685db0e541c0424b866a092a172c3b9110d0b7e0038ce485ab001c63042cf800e331a165c34700a9039e1dc872c81bf039c32280df0bed0ae61a68762856f0bec0df424b8802092c1c8867e856b002463e42b189b633b2157c00919250a0e0618282855b118c06e42ab8c5217da0e3c00b038d0aa61c9839118d90a9e1c88464853f06fc7538464852b136c3a0428b87260a2a147c393072233fa146c1d103cd0a2e1c88cbe851334ec0038c78842f085c197428780163252142cccf000e3612141c3bd01150a060058009193509f6002800917a109e64988d7e84d3001c666426789be138c6d8426582361fda131c4db092d09860038d68848b0914197414383a6050a12fc9131219096e034802084b3100c26d8e9684931bb438780b8848b203c0d8829500a9050e08a8119044e) (q (ReplayFast.packedGroup 6 0x665b488010032005610e82f100290066047801901de03b442380f1100e123c2448a93074601c44774019803228d407880f30042023c24780ef09122a4c1d1803f0f361ea403887d8807f006451a821d00fa298404780f301de0b4416180f1007e001c5858ed50c7a03ec0db804280fb023c0078029091e120407680f10fe62d7c1e383b9104e23c403e81dd130d023e04787e114c1023e10e816110020d0c5b7808f16820b6426f830d01e603c431e8021164e034608d8e70811f03cc077807f9daa0c22033c4e10cb9013e0d58798808301044004049870a1ff2020c0d1043900a655f800914f5008e0d883be803f1ba4070814a8033000454940179dce012200ac01501260bca00ac01505d2005a00ac017002a12bc00c4015802e0b8c07a801f05c6005c2478481079a124c1b2863d01de008c0148015147a288c51f8a27069a188c44480710ff900560148001002a293a014c3b9077a2e9a011ca3914c62e1454c8b7b011e0eec31140158022005200fc63f000229ea00cc20305e5005e00b80f301da0134027853f0a8a126a00bc01714ce007c597819705c6058400c83ef03122e4a00cc01714ce007c59781970d5e392c083811b05f203cc0788020802f051417183110586005c240849306ca007c00c8489081e13940b0800f0476053c35a8e7914a6034c534401981e603bc0788019069a2cac0cb80290f42008c3ca4029832e0d3407680ef01e2036c0208835004701b454c401982c2008c03f81450e3e232c03782c504ba09fc0cb81930dde2cac72f80ed01e2036c1738a1b01e603b407180f105ee00641b78a2f00ce00a433580fb0576086c45e407f81da03bc42f803f1081008e07980ef01e21f043cb87a7032e0b3416482d1058601b4379401f8622120424983650586005c17180f301da03bc0788b49168a29741a6801f0f5a1e5c0c4803516a20cc426e882500fe2aea00fc0ed01e2036c07980ef01e2062401a8b510662137400f82f70032008c51943118e7a0bca17cc2f914790c36549800114690b8e171830885e71204244841305e50c26585800715250be60008a9a81a303440bb82e285e3124c244817d06890636255849a81a306340c482f1091e03cc24980f100b6008c0108ba10272034418642f3801e0b24161825685e300140048a2685bb0b24161832909ea095c007418d85e20b24168818d06860b72178c49309120c541a2818905c50ba607980ed03660132171c05b00162c5a16ec00b16210b6e0e78140856f04b40f780fe856707cc2c3426581fe1904080416d9c8a09941f2816c855b05dc0ab42a9826a03f214fca8b00122cfa147c4e70ac609d20d7c61109d2206c2f88459085e103a0d0c1af03410a16142828f0802100c70f428f9c52101470b42859aba35541ff8d528427084c6a18d4107fe34fa109c213080a100c6ca428189f20944771426d89f2056a132c20f095a16c212cce6f011509161228dc11b8e0e546514245848a1c0c654424587320e4c6ea41e78aa6153c24e81e6847b05d418f422f825608ba028c04d055a0142117c17101f9088e1c88310843f030c02341f789be0c2200ec4a7003907b627986e4804f128401341e385020a1208ec4e3023906a625582f282a712a40d440bf89c602fa05dc4f1017501ce0a9807283ab12bc08b41c3801232820dcc0690d0e0d8c0278e6708be078a08ac1ab095204520d0c1a105ad066e0ea82b28247366c2728d7481330fc4288405b80b6026419040cf8ac2133a02dc009019e00240cd805b09ea06e404c812306a6317c26f8245037f024c63741b9801206e4067c0cf0132096463241b98012048c04c812918d5033e04c814700b6033c091419b81320bc40048c62828f002462f4123801202641d240cf89ee0d4a065c4f506d9031e72f8e4b05ce0e9c08340c58722207a04cc2f10132002c0048c7318f6031463e80cb09ca13741d08c76818b0024178809918f6016c27a8223190e070c35180c518ee099464082fb08e60fc41978361184623f406340c580120bc404c8c7b0446321c0e186a300b60314063c9bf18e9031611e88c4813303140f68098818b002402d809909ea1364178817319a90266063838707220e4c0a3805b0b9e002c111819b019e001416d81c308e61d742008c9319d6339404c8ca7179e0c8c6744099837e1ba42f1847307ee0ee41038571121a166c0448123018a026430440cf8336088c063838707220e4c0a383b90962208c0e1800505b61d7423981bf08021ba46758ca70bc6081c2b885990112087c06785c08337088c00580c700b60d04254805b072600140a380cb03861a8c3ae82db08e60fc40df86e90bc63a541a0832f0a8215142fb85ef077e076c129819b09be06e43088c99154a2f4c080873f02fd06e602c828e833706e40cd8ca0818f1b94005814700b6173c23287071cbe08a43ab82b70012001411181f7053e032c17c84df045e031c6558121195908be67d81211a0107de0028009028e119438387571c9608a402d85cf053e0be40dc81f7018e32820fbc1b9077e063c4628c8b150e1e1a0dcc1b91939031e1dc8207121a166c2cc8089018e03140fb42238126016a0fbc2230c11051e02d8715028e0bc44a941478012002c02d82f1192208bc65a826519b2024c66f8207028e0e1416e81f703e620641e081010bf2) (ReplayFast.packedGroup 6 0x3992108c4a712b903de07b8ece808b0d3402241eb800e08fa079c62909de03cc0bcc5f108661872040c4dd074d00ee01d8081112d04b60498d9081f70d546b5403b810203ec01d8d7e80830d8410b403b8076010407d8081025a3444191810f1b060fc426f82e4825b05646b4410b892e02e674c8ec9076e02e207dc08101c7016c49a4061876e207c1c98c8c808300ec0308081008235ec0f5894080c30204020805b1b1a07ac096403b810200ec61d808100c100ee0718081007635fc04081791ad2042c1db80fb1a2105e6040834104aa0efc688818f07720e64085403b9146038c040805b1b420bec68b803b0126369a071c08101c6020402d83551af5042e0498d8681c70d546c6404189ea0104195832f08160272020c35f008202740bc4081876a02041ad83c90772002c003834104aa0efc0c78399094a3342040c00701020d6c27a800b1996047c071809319a1038e1e18c60810302041ad83c9000e13d400580e3093e3342071c3b9064a081c33b8ebf0116042c10880c1031e1982040c35b07a20f2400383b909ea0f34175800b184e32cc6658197023e038c1a3897f01020caa1e4c00707910f46003835b09ea0f3424f82ea879b0c9475f80070792002c1038c27113632ca1e4c00b18c10f1e0498cfa87870c9475f8e648507081c141435b86aa248a0f5c35b08f607aa07bc0f701590ed600582788753129c6a84049876e01240474399840e231435084991d2a1b7a0cdc5610a4903e61dd8994813f03e404f819b0eb5060e078818313290c0e1a382f70731073618181cc819f061c49480ce874b0e9414443a7866a0ed21d2c00b11010e8e198816103e9060e1a3818287430edc18184c1105d0bf61db82fc873b12a408b42b5856a354a1ccc0cf034216cc2dc435789ba3a22185c00b062d0bae0058cd0849f32e40038d6e82ab0c2c66240218776397c1148e4b05d60d1c010412b80b62f845ed81dd0256305420184a90232126c0c7815517f60e443738bc08257016c0ed8ee1049e08445f5812b01fd01061ab804081f7081c07d4391848e02fc5478378870f000466842f985f2309a1bec40309c6091c1cd889f0e12187c72c8553031e02fa0cdc4cb03350dde1bb8e4309c638021bbc4db09be381a1bac2071cca0df42cd436f8002303a096c00b125d04ae095812d007d0db619a850e8437073c10d40fb8186065c07d4365876e1caa0cfc19f06c7093401f401f840e0ef400f886886a31c1c25c86ce85170a2c01f403b8076081c2ac828285fb0bf40624345876e1bd2194c34d0bbd0c961db824883eb139c0fa43238686175a04cc347013101061af80408643002464e42f5800e33da04dc5910136118c17a431f800e3202188c4e309ca387a0e8c34703a10c361f8810e8617001c6bd43098d6e0f0a17cc00117810bce0038cd085e3303c16cc001199909c60038d8084d7001c6694231800e32ca115c5850b120fa4115422d8626377206ec29b01b903be1c880ee835f06bc0474081894a0202075c4e101d505b6107816c81b7102c06d40cf893a033a10ec227043903e61b180f8821b10cc08640378b6216b401b82d908be0f9402041d18366015206ac0d50875072631486d8836f0e4c17f4017832e005a047c6110b0606dc1ce826b04e208c40e8803f0c5a13a404785f0836f04841ce86110b0608c4135808f0c2213a4291839d0b0606dc11885cb08f6120c2fa8343081d06de1ce86110b0609ac138823109d2072401f862b0be206dc11642e9988a016c62a41c984d60724116408f84a6023a135c4e9093613a4308826b05d217c2135c39d04d618442c184e90a4a08c41298563007d0ba627486110a5e149209bc11d048e04da173c16100610146034805085c70b746368d2f072634da16ec2dd18ce0e6469442dd872a0e4463041458c6a196a09fc145027e380a16cc47d09160f1a01cc7d5031209cc01c41a1893a068216bc7130aed0b461fa844b07050b3626e85570666141a164c207109d03c627080f0858b13841a680f085870b0c5fe84df18350b0e27284dd1801070617d84e5038109f602d827c857709f4606800119910a866258c4f05a631120d1c2a1056e068c01f81f101790aae24586fc852312ac185428b89da11fa140c3eb0b9108b6252822c84ff26641a8853912fd07362da898c810318a42778081039a15941bb42658c9e311a11cc227007d08b631484ef0a9505e627a817884470a84318421d852201c210dc235007d06de1358293007d03a60748070834315844bc404b809605d41178281056e00fa0c9c1e912c5061e24e83a882a317a40a8861f031e1b1a06ac78f0d2e03520bfc4e51d3905e6204832c828b088c6ee8395196504fe1458de2826f1ad434480b081f7042c489808a81e713bc15540f187fe39f2077c34d0ff903b61a6806681c73af408340db81761024020400f801e068206cc00f04c9034e0078136817b003c11c401b801e006a054c00f02f1027600780a8811f003c06c407f801e05fa03ec00f030d01c600786408097003c22a4043801e0272020c00f090d00fe00782d6805313841ff813e804324342d588c4803313941924015877a02f2007c0411002005407980ef00fe2d0400c83f1001e08ec400802906860b745b782d9065e137c1a38ae51526000451a863d045a2c9c53081970095)))) (q (q (ReplayFast.packedGroup 6 0x22c02d8c3a81171c54045809b825a0ee402d8d8903fa03b46be408b86361c54107812d00b635ec6c48d6906aa18546be818f06ea0e92008c067002206ea043c4e5036d0046190806703ba00441d2805b043a35f2021c1e9032635f417d8d9680231c540ee84a900ce0e9400880430462344c4ae8d14808706ac2798043033d004603381dd074a1c5401e821309520eec06183830e0e1c2475c8229020a022c0438379015e07ec100823b04ba168c0ce809b0c2a23c40c7899d008e0d1c00882a3058211e40ca88ee83bb26fc0ee81ed09e212a403383d100b60edc69d82cf1b1107761aa80670b2d067e6898d1b065234520cecd3d1ad608646c9409f8526067c12b4067801624cc0ce81dd013e1c5400381eb18c20d3400383b900ce334a10cc24704310bbe0738eac83bb24cc0fe809f137e0772167c85906f90776278832103da07740854115892e0454744409f800e027c66242198776086204fc93303da0d5439e82cf06da125c00381eb013e334a164c2c909c20be2164cc1d09c62ff215cc9a11b5509a66c385d9076e0d1c1be424f9ad213940f48d86816b02d41278d6c84cf0d446cf84db1b3109661338d7909b635ca127c0b509ba35ca118c3650792138c6cf421d869a23920eec0db00b225fc1f883470462138c7148ead1c6d036e06d84e309be38c206dcde109b6379a04ec4f501b60cb4197835d0139062e1e68df509be38fa0a9c39f1bb6137c70d41159d9203841db89650606258a012c1f50a46062c012404f835604540a9804f043a057a0e8ce3b00b638420d9cc5300b6310a0a8c00317ad04362028150803b1c5400e40b589ca19ca00ec073003a02d402a81b30dce0774105820f049e0f2c05a83a5021a091c0e88007000601445e841d1807a363468b82131b4e0ef44d5410d816a0bd46d440b5803a01cc02d815500b601540d984a90dce0e94107849b09b2139c08680b504b1043602a805b1afa36241ff8055007a0e9437381fb03ba083c1e5810d1a1e3464123877b135504361dc8067021a03040e840b580b609a405a8d1e84d3016c123816504d10296123811d014a02c20b2c1651051037622e864b023901560d984a90dce0d8427880550c9203720a8c2ef02a1096670a8e1f1c6e0db433783471cce0b2205bc3b91d12164c74a80b6821b0ee412c4085810a1c2206bc4ed0219017614a80d700b9096e6c2877105fd06de1dc82b881f705ac2fd834e80c306dc0308d8b1ac600ec6c984db09c6363c13f80fa80c3018412d43a1824a0e82030c90500c206da086c10d0b1d018601d839109b6138c030827f09b6368c02d8d8280c335bc6b88d691ae60bec0e280611aed0a2e007828a87a332340048d68836f165c12d8905126e07f4190819307a20bec0db8c9687a300ec6c48183868a34ea086c34300b205f408685288133125c74c83b90b2602641c1409f9d32060a00ec01d013d04f6255813c879b139426e8e008447002c1bf41a180ea088c0d043c986ca35b21e3c00119410ed65fe8001196d0e8e6058001198d050e0a18ce686170c2c11841c7838e0e8a190c2f300160c821d1c2d51a2108c61188d68870f0e1c609439f89ba13946f042bf857e2f82172c27d05ca2fea1ccc27d12e50e4e0fc894085930b246c443919b120dfe0048c9e86eb10141c842f385e6361a16dc0ff05b604021b6c4e509c2379a1b2c4e509c235e21a8c4dd09c236c218fc5fb06d90be62728c0685df0d1c45342e5800232ca0d3c27d05f1067e0d3819e813f12bc04f40c781ea031a0a8c4e302a10b260018c148113022401d80c704b7365411fc05b1af9022639e825f0112031c096c05b1a21022612f8089074a031c0968093011904b620083b9040e08fc396835108e5023602d8d868113031c6488d1300022fb41d2812d08021dec10383a70706046c3838229121a0224061808d04b630f212fc937018f0b9412f88a3018e00ec0038ce319de0b24011824e8593047c27282c907250b96177825f874a097c1b2837505ca228c063840100420dfc08f83bf031e1c34083425f86ca228c1cc825f063d0e661ba836505ca031c0038093004210041dc83a319810dfe00383c686eb0d941cc839e84bf001c1bf40d587760dd406a825e86ff016c2e7837f0126321a1ccc0070e7a0e621d3c3bb1cca189c396439980b6173c1bf8398873f228c003873d19b1052617b814885cb0e9c02d803b0b9e001c63282e506ff047c10383bb1cca0dd412f80c90d4610ec33a8e990f1202241bf83830e220f5c20d839e874f228c01d82de8747139444340e788020e92010c0210e0e039a1b2c05b05a90d7e69682d31a6106fe1db83b91a6103de0cb80f6818f06fc1d2406f869a158424e819709ca031c35786ef029a0e8c037435b876e03ba0f4c1e906c90b960498cea837f228c01d835b06be002c00381bf185a30bc08f8c61012608fc61941bf800e0d340df8c6701860b941c9c09319e906fe1a680070802011475681be86bf0d7c003873d18510d7e003835f0e7a335a1afc00706be047c1c980c304be1cf41ccc09319bd0e4e39e8c6286bf00ec451835b000e31a4061835f077624346f7872c86bf228c049873d1c790d6e0038c2b000e33946718c650126047c0618ceb04bf097c7324325877a0322175c00718550b961de82070add08fe07382178c4e) (q (ReplayFast.packedGroup 6 0x138c094800919e633c463f8567048e00bc6164031805a04a41bb8e251c52388c2b38d55188e091c017c30d052900b6017805b005a0c4c017c02d053e37746f38cb301ce376c1ff802f03e60f043ff81011bc20cfc68f811b1a9e06141d3821b1bca09ec1068ed9047602ac3f1849711420e3c1c583331d320b440a2402f9bba04fc0558dda805b00b40178031006e016c6714037805a00bc004803183e6385c6638e1f02020a1415a816100ed00be0168031005e016c0178cf7078200dc19a8cf0806f07cc0808c7f02c2033a017c4e503e6332466983ff020231e40b08247023a03743598385005e00f2018c00909ca00b40f9810300620f043ff8101067e046c1428161046a00dc0228d5d1a660e9c71b836905b606e40338c50808b139403b8d0b018a04f46ad403783e604041e0833f00ca1ffc0c2821b046a058408d8103008a38546ae8d33010e02c462881b506d200dc16d4045800201dc6a88d0b17c201142398149186900f619d85e6806338a401681f30782040401e8d55050a058419f813700ca01b2016c03100b600b2018c03100be00b2018c02d00b60164016803119a60ffc27280f51caa03ac0788e590dfe0d9c63c8247028e02fa018c03109ca08446ac4059805a016403d809519aa33a407c8e891d2a0a9c6324095801201ee016805900bf387466380e7050a0c3a02cc0590012017c66e80cd19c1017e081805f1a0a0ffc32c8cff00261f540c481f103de02bc0ab8141058a01a4618405f89ca0dcc0b98c8880b3017c6628a951522334c667807b07120e341ff84e5092e3a2407580f11d3200bc1b3834b132a1c941db86fb00b20cf203dc0ab19a5017e0188e111c6a000460884e50e6603ac07882c50d6e0cc41a38c4d0d860c147334031872a13941428e96805b0dec0168ce319ee39540828e5918fe1f8c2028331014900b601680091c4a385c714837b1caa1bfc6aa8285048e025471184a7021900b60b1837b0062335c6648cf719e61cc476d802d19de02bc678800500be0b9c5e8402d892e3b2417d89a1000a282c1a38bd1185a399c016804983de1cfa018c03100123892018c00906f638a402482bb027212f4018801303c2058471185fb06ae03ec39c8555093a243c2ba40499c160dec15d80490faa06242b381f1188e01a60348032809338a4710816b0e4e0dec72a86ff0e5e3b345b38e230bf60b3403d8d2900920a1402c41639c2e00246714079861e300a03bc0dd00f204da036c06d00ee205a086c2471cb23a8437f810c82af060414741478322051c08e407d807e01f415441478d76179a0a1c35902ee09b40b481ef001d00566ec8de51a3e378c00a8dde803f00246608cbf18be007c65d412d989231344b08c4e824b00fc03f82a88247051c68f4115824a073207ece29044a38da07cc4e309ca33b2077c355196903b666184e1196d028609c80a081cf0db41888dda81af09441b1404d82e203f40e58156806f1294034807f0c5e013414d803681ab0d546f540d18252036a057c189015e1f52067c247080a1c72066c3ff02fd031610b80f8816334cc71b83a701a902be273856104e902b631680808143061c1408052813712940e440919bb2137c707408d837e0e0a040c1790bed01d603a8461041101be6908df11bda37ac1e78df2805b063c0da81a5007e00b43714067820203fc0b080d080bf136c18f405d8ede050a00ec01d002101661318e790bf6138c04a8e8700321794121833706960512024c301072e0ecc2dd809107bd0096053893700222414012859700be1cf41aa82310092367c6b683a504260dac12386b50d123a64058845d00f2324a024c355074a08c4253830b07220c241b54025926e009402e805900ce01bc1a68321009207a2037c34d05de0c540378255035d012618a84e5016a01246bb406f9b0e02846d7406780ba024c02cc059058a0dfa02cc31500b10176170801100c208fc021c49d0761009600880250086097c6b3404380ce009401d805d0136024c127804309ca048c1ad8d768087010c1a680b5011a07a40508d868087010c040806f1aed026e02e8025015a13ec04d40ad812602340738ea2813701740128093019a02366d78d8306b636b2040c34d03d20ae46c3405d804a00ec6be803b055d0096008802500ba026c6b38da91ade065c2718e5b048e350202ec31b004901666c482c51af90096008808100b2009402e808d04b20edc056899b018902b612c825a80bb096472a872f092e3b24170831500c212c42788d67162a36946d48da71b4635bc2fd81f7015a02bc0ff820502c6059c1a383491dda0cac1988506804b00441708081062a0184278802480b3020406b805d011a016c02c40c589e203b408540599b1201640c1405d9b4a36a46d38da304c63b240578347033220cc1f8833100b902be1e28d168103031413384971cf202bc6c38d9d010236ba057c267092e39e40678e99015e0edc0f487531af9033e6bf8d950102368a062c193025a004417080af076e03bc6be8061018a0bf417b8bef019e11ec15581a081df0edc19480ef1b11010e08a8042832736541c0834d042639f2096cd9d058a36d2057c0af1b3503b66d984db1b5902be6d283291b6501ee2da896100f615ca02ccd8909b6360a012c5610686009402c408b89c20e42033c9050023019c49b80670022) (ReplayFast.packedGroup 6 0x177a01fc05b006d00f626d8344806f12a44b84035894e129424e84a9006a00dc01cc0090026016c1434037893a12a425284a7006a004c13c849d0952129425380350026055424e84a50952129c01a8039002600dc3b680071996333c19282dc8073004c179403780260edc01b8c8f1996333c0648c60806f004c0f1801304e208943838757076e004c003814b040e344201ac245006e371c6e48ca31b7a37046e18035115e358438281e5063900de02d896c806b004c1228dc71b92328c6de8dc11b8616d445783b70e0e1c142db8e5f0eae1c9c417814b0b2a15dc2b98bf303f607842e8873f03be372c08080ff04a601c2017c4e3003d00b6009830a8053004c1e8401f805a007c014802d037207e2016c02906aa00b402d8013005200b46be8013094e25741d2402d802624da014c0210016008400980e28043005c0098025003f03dc00980a6802f007c00980170725007e00f89331232004c14480c70026001c0f581c719a60084123832102ca0714666401f8026040c6bd8d7f1a76007c6be8061007607f4278849d04d2362200fc0131afe34441dc8d3b080200846c3801f038a36246c1824711320214014401f8026022404988a31b55006625d8d24802f13c4020401589ba0ac2009c02d002e00540548012802b07cc06581f30c2216140d7825301fe08d406c4013802e04a400b802f0032004c09c811b07560714037801f0029006600b802f009200b400c8035014100660178017009200b427483ab038a1f54009818903c207c408d807d00d2094c31680df0bee17c41f885f90c2e00640fd82a50072063c0198331020e015c35185511cf21f1415a82e9008e030c69a805b1a4d006608486a30d363a643938019006e15e40048c8519ba30c4674808718d9006608486a31cf200640048ce319ae33bc0e08c2c8033385c1328018806f04b401b80a3198d00d6274849e805f00b4451801700261f540f881890206257c0e98032802f00b401784f5002e0954022804d00b23b643ff874d0471005e00b803f005a00bc27a83551dba228c09187ff023600d402d8de50786376201ace0501aa00f46ff4017805a1cf4016802f09ea00fc0f98edd11461ffc080811b039e010c02e8049013a02ec0c2807f09060a34129862d0672077c04b829907e2153c1a38361064e00d402b801700b606cc7568c4e80bb040c016802f007e010c451805b0ffe07cc16d8227046a3b642c285ed021e017426f82f080bb07cc03381a6808700fc0f9802d005e228c08087ff039e046c15d8049013a02ec0c2807f09060a34129862d0672077c04b82990a9e0d1c1b08327006a015c00b83ae807f010c016803f05c9010e016803f0086017401688a3005e0d5402f84df00ca01ac004836e80bf01b41aa805e80db0d5401684f500120004609810b181101ae6808bd319fe0e8467c40658122001460c4043805a0aec01fc049007e07c4021405d83fa00be016802f09ee0954022805d1db20efc14c804d04721ffa02ec02d005e01661f684f704aa01140408543077d01160ba88ac80630764106807f020100be01788a3005900be01781f3005a13bc01880490ffe040409a807f04a618b476c80970be20a642198044806300c41da802f006201640168203094a1ffc08d805d000231dc66083a718bd01766028bdf074e2f6202cc02f006237fc016873d040637ac2528e050ffe348c08d803d8ae20bec6ee4031807a00b401781f3006201243ff8101026a01fc1298ed904560a6414e8613008b13bc04b840f08fa115c0f3403184fa00c201ec031005a00bc069827c806300bc02c815300620e8c016803d19a20b4c666403182a6016401781f3005a01240338031054100f63ff811b03e600b408182db044e0d7c03186af1c9600047328c12806309dc2e58306805f00b401e803f00ba0164016873d005e00c40228dfb1bf237dc5fe83a11bd101160358044806300c45e4402f831637ac0178bfe80bb00b401e803f00ca0174035c0010585019601e8064807f0124080807f030a00fa032c103020203fc16d8161044e0f640ef4059812600b2022c00100f210045ef403d805a07c40f7803d0087049401fc25309de02b201ec03f0086197c021805d007e0aec0f781f1005a1cf401e8045000a0162022c0451909016624b8e990e5a33141db8cd0808b320463d83a1190d010e000803f857600fc5e78bd317aa2f141258bca807f0aec0f781f1005a1cf401e827d0586125c74c8044807b03cc0eb809a806332fc65a8cc1074232ea017ce031bfe0454702402d805e012401683530f0a08f426c811b024a094407282ac805f00b411e817706b21ca43c2803303a600fc12882ad035a05bc035848504e500b6017802d09e204a4018803d198603bc65e84db016e317a01ec02f005a0d5401e80091bb100f6018802f005a13c400480d1016e347a018c22d005f00b401781f307821ffc0808185067e08d401881fd0086172a017c02d06aa00b4094802f007a019402d805880cb138c26f8d02807b00b4017805b03fa034474485671d2a00f401b83f10806043c61a405f84fa0166662809918c101166088c09115e304a01ece351c2a0e5407e4037900a0bb40468e10805f00b401783c103e6040419f818500620aec3ff823503e612f40fe85ca8063120c1f4861b103100be018802d0442))) (q (q (ReplayFast.packedGroup 6 0xc008805b194600242e680150b5d00161dd80050056009400483851cb200cc15981fb0b6600da00fc00307310046008800312e10046008822c803300740f980bc80230aec00e8761037a04bc0b081d9003e044a007c011041e003a001c0030059004e00c840100250086010803b09ea372a010c3b90806004a00fc025031e396401040038006007a01dc003016d00de0018744806b000c16b40338006018a017c003061d00ae00185b68053000c744402580063952011c003029d0086001814c801332bc0048dc6803304cc6df4015875a0016002891c8027000c4434011856e12b410780ff03be03a4080400f826207cc256816d03460462006c1df02220d02005c20b1db1001e00182fe800b1cdc001c007000a000c021800d062a039c38a80038022001c001800f001602a46b04011801a13940078022801b002c003800d00220d54020812100060182008c00d0252002a006c00700020034008800f0016329c07c82b701da00a411780d6801b0044007800d194e03e401a80ec80231c54009800f000e000400840138042004c021800f09b20d4c6b240138016125400c800f001604a46b0400f800e000c009802500160c8c006800f002a004c045400f818e004c64984e5001e3232014c1ab0105004665384e51941003600080068017002c008800d009600d2006c0110052001c00684d906a6049a014c0070006004c005801102b20092008c0070022137c00282d88023001c01480110056004c0018258805736ec26d8db88023002c02a8011000e00140684029806e002a011c3c7000d0086001800680330014003400b8016005c101401580262a34003400f8026008a005c00700020052003c0470056002c00c802109b6374c009803b004a003c00340218032002c00780471ba2004c01d80250056001a00cc02b001e002c02384e109ba375c009803b004a001e0038014801f003c2708029015200ec012802b04d600a4054803c801f003c023800b005202a401d804d0049003e01484d90042056c0c78019058e003c009803b004a002c01980570482004c1d2802505be1a743518551043e0baa010c17d0051006601484d9007e0112007c019005600a426c802f008a003c0bd826f0335003e0078020808b05740af817b001d00be01580190276014c2e3802909b20b1c0be802e804300840af4019808a004c01d8025001608cc0228013007600942708018809b00ac0038370808b011c005802b008a2fd2023c02900871364027400b805213641a9800b04fe00a201ec03b0085002e01e84db0076009400580070056334a01ec03b004a001c0058ccc8043082414b828b0276014c2e28020807700a40ac8029036200ec0158029008e138401e4047805600a460e84db1332306a022c4e117f1005600a8ce709c2340a01ec4dd1332308201dc80f04a206c40284039802e126a015c039005200ec26c802a8077095401440398052008c0148905006b01cc0084023818e008c0124029806a004c01c803b018e02d40908029006a00e4009803b018e009401e8d8b03722fba01ec029006a00e400980c7004a13945f481b91ad500a601a8039018e040c170801300c2031c2728028807300f401c803500260c5c005803d807200d4659801304c100e62718035002600e46c4803909c609aa01cc01309c6088a01ac03d006a0b9426f827d181d00d601a8039073a004201cc03900aa00d201ec039006a00f4020c055002100f60948039806a00e42548117003900e601a8715059100d601a803909ca36fc2728132807300d401c84e3001200dc6584039806a138c6e58037802e0d0201ac1c31b6d00be0cd843d03e9008603a86310411006600380c702a1005e2528035002600e401e80171afe389c0638e290032385c27080208033005c01c8035007a12940098d7f018e38a471380191c46136c010c70b040e34a200cc039002e00d40098d7f018e38a4017827f1bb9005e01c8035094e129400c8037008a005c0638de700420c4406d84a70082126419180b918a234cc35188fc802f129c01a80390032004c01280171ad1011601a8019005e00b201bc0131b0e3794063802f1c6d0066252803500260c8401c8035094e006401b8041802635ec0638e14806f006401e8039006a004c01b80891b1100de1db8019007a00e401a8499018e357401b81590492314433b80070506318201bc0c71aba047c70f83a71a65006601c8035094e010401b81eb00320edc01e8035094e00e40208037023e12641248ebf1cca0b5200cc4a7006a00e40208e090752100c13f8e0f09b6006201bc039006a004c01b8d7c808313847448e95008213840098d7b068a0e92020c995076e248a01ec039006a004c25384a5093a38b47068d81018e38bc0178ddf1aae38841a2803d09c238ac13f8e18807300e401a403f849a09441454037806a004c253849d09520c540304035806e011425284a9007e37241db8041006a12640268e8905fe3a541c2810b1b7e26540238dca809b37241db84e509be138c6df8dc51b96023c1c287fd068e25fa023c08f05a63712020c4a7095201044aa4045894e12a44aa4041807e0102021c00b0049010602084a91b6e050c4824041806e1294254803f1b9236dc6df83b71a8a100439687070e12397c082872b187e06c4407823b04aa02cc6e580c10596) (ReplayFast.packedGroup 3 0xaa002c003003a003c008805b070d000600883bb0006007402d801b004a00a40158e591d2a03841cd83830e5a0fc400281db00120e540008e351c3a075427a803b03a100266698ccf1996331c27a86930b2900160028003003a004402d8761020203fc1d18161004608ec000800d19a500060008236800b000c00e800f0022016c6f28d1f0776001409f802a800b004402d8cb30006007400c81f300161d84000812a80070014008805b0006351468e8dbd0772008400940058022016c0018d1d003e004402d80031b6e351465182151ac2012401380051b9206340d480310012034c01982911b960c6435a40098956)) (q (ReplayFast.packedGroup 2 0x356448f8034800b0004001801d001e004402d8d5a8003000c00e82b7000200640f982bd0416002c770809f002e0462000c003003a003c00d801100b600046308d311a5e34ac1718035000e00bc0f08d250802100c3b084af07460d04699400180060074007801100b600046688e33072a00140ea8e13037e) (ReplayFast.packedGroup 1 0x427980388003000c00e80050ec20004008805b057d0016001801d0002006c008805b1aae000c00e81f303c20014000801100b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24825 : (runProg 6 (evenMask 217) (s24825,get4 s24825 0) p24825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h70 h73 h74 h89 h98 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u6 := (R u70 Z247 70)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24825 := ⟨⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4929,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1370,Z5861,Z1370,Z1370⟩,⟨Z2313,Z6824,Z2313,Z2313⟩,⟨Z3167,(R Z7668 u105 105),Z3167,Z3167⟩⟩,⟨⟨Z522,Z5147,Z522,Z522⟩,⟨(R u32 Z1575 32),(R Z6178 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2476 112),(R (R Z7196 u74 74) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3439⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5312,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1826,(R Z6342 u77 77),Z1826,Z1826⟩,⟨Z2749,(R Z7285 u74 74),Z2749,Z2749⟩,Z3682⟩,⟨⟨Z1134,Z5679,Z1134,Z1134⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6582,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R Z7525 u98 98),Z2991,Z2991⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5030,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),Z5951,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2352 48),Z6877,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3233 u55 55),(R (R Z7748 u98 98) u105 105),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z616 u75 75),Z5195,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1607 96),(R (R Z6208 u74 74) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2604 113),(R Z7215 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3503⟩,⟨⟨Z996,Z5391,Z996,Z996⟩,⟨(R (R Z1894 u5 5) u33 33),Z6400,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2780,(R Z7334 u75 75),Z2780,Z2780⟩,Z3756⟩,⟨⟨(R u119 Z1178 119),Z5715,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R (R Z2183 u98 98) u105 105),(R Z6634 u105 105),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨Z3032,(R Z7546 u105 105),Z3032,Z3032⟩,Z4754⟩⟩,⟨⟨⟨Z309,Z5065,Z309,Z309⟩,⟨Z1480,(R Z6004 u105 105),Z1480,Z1480⟩,⟨(R u112 Z2390 112),(R Z7100 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7802 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z724,Z5243,Z724,Z724⟩,⟨(R u96 Z1645 96),(R (R Z6256 u75 75) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7236 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3534⟩,⟨⟨Z1040,Z5480,Z1040,Z1040⟩,⟨(R u70 Z1959 70),(R Z6454 u98 98),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u119 Z2830 119),(R (R Z7404 u77 77) u105 105),(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3810⟩,⟨⟨(R u32 Z1216 32),Z5753,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2212,(R Z6738 u98 98),Z2212,Z2212⟩,⟨Z3078,(R (R Z7590 u98 98) u105 105),Z3078,Z3078⟩,Z4818⟩⟩,⟨⟨⟨(R Z375 u6 6),Z5110,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u32 Z1531 32),(R Z6130 u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7178 u74 74) u75 75) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3388⟩,⟨⟨(R Z775 u75 75),Z5272,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1765,(R Z6302 u77 77),Z1765,Z1765⟩,⟨(R u49 Z2698 49),(R Z7264 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3620⟩,⟨⟨Z1095,Z5576,Z1095,Z1095⟩,⟨(R u119 Z2019 119),(R Z6535 u98 98),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2867 119),(R Z7491 u98 98),(R u119 Z2867 119),(R u119 Z2867 119)⟩,Z3859⟩,⟨⟨Z1307,Z5814,Z1307,Z1307⟩,⟨(R u112 Z2269 112),(R (R Z6783 u77 77) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,(R Z7647 u98 98),Z3121,Z3121⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4933,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R Z1383 u25 25),Z5867,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2329,(R Z6839 u98 98),Z2329,Z2329⟩,⟨Z3180,(R Z7733 u98 98),Z3180,Z3180⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5166,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),(R Z6184 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2480 112),(R (R Z7201 u74 74) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3447⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5359,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z6352,Z1853,Z1853⟩,⟨(R Z2756 u50 50),(R (R Z7294 u75 75) u77 77),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3701⟩,⟨⟨(R u70 Z1140 70),Z5694,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2139,Z6598,Z2139,Z2139⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7530 u98 98),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3882⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5046,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1445 96),(R Z5966 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2362 48),(R Z7044 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3248 119),(R (R Z7753 u98 98) u105 105),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z628,Z5202,Z628,Z628⟩,⟨(R u32 Z1628 32),(R Z6224 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z7220 u74 74) u105 105),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3514⟩,⟨⟨Z1015,Z5413,Z1015,Z1015⟩,⟨Z1905,(R Z6412 u98 98),Z1905,Z1905⟩,⟨(R Z2785 u114 114),(R (R (R Z7355 u75 75) u98 98) u105 105),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3761⟩,⟨⟨Z1186,Z5733,Z1186,Z1186⟩,⟨(R (R (R Z2187 u74 74) u98 98) u105 105),(R Z6648 u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105)⟩,⟨Z3045,(R Z7551 u105 105),Z3045,Z3045⟩,Z4763⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5069,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1488 u25 25),Z6020,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2405 48),(R Z7131 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3322⟩,⟨⟨Z738,Z5256,Z738,Z738⟩,⟨(R u96 Z1650 96),(R Z6270 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2672,(R (R (R Z7250 u74 74) u98 98) u105 105),Z2672,Z2672⟩,Z3566⟩,⟨⟨Z1057,Z5501,Z1057,Z1057⟩,⟨Z1984,Z6462,Z1984,Z1984⟩,⟨(R u119 Z2834 119),(R Z7417 u77 77),(R u119 Z2834 119),(R u119 Z2834 119)⟩,Z3828⟩,⟨⟨(R u96 Z1229 96),Z5758,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z6752 u74 74),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3101,(R Z7595 u98 98),Z3101,Z3101⟩,Z4850⟩⟩,⟨⟨⟨(R u70 Z380 70),Z5132,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u32 Z1535 32),(R Z6142 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2457 48),(R (R Z7182 u74 74) u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5288,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6313 u77 77),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2712 113),(R Z7269 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3647⟩,⟨⟨(R Z1116 u6 6),Z5603,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u48 Z2039 48),(R (R Z6542 u98 98) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R Z7502 u98 98),Z2946,Z2946⟩,Z3863⟩,⟨⟨(R Z1329 u25 25),Z5826,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2280 112),Z6794,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3131 u57 57),Z7652,(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4907⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z4968,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨(R Z1411 u75 75),Z5871,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z6845 u98 98),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3189,(R Z7738 u98 98),Z3189,Z3189⟩⟩,⟨⟨Z569,Z5183,Z569,Z569⟩,⟨(R u96 Z1599 96),(R (R Z6193 u74 74) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2484 112),(R Z7206 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3455⟩,⟨⟨Z971,Z5368,Z971,Z971⟩,⟨Z1869,Z6370,Z1869,Z1869⟩,⟨(R Z2760 u50 50),(R (R Z7310 u75 75) u98 98),(R Z2760 u50 50),(R Z2760 u50 50)⟩,Z3708⟩,⟨⟨Z1149,Z5699,Z1149,Z1149⟩,⟨Z2144,Z6608,Z2144,Z2144⟩,⟨Z3009,Z7537,Z3009,Z3009⟩,Z3886⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5057,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1452 96),Z5980,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2376 112),(R Z7050 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3260,(R Z7762 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5224,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),(R Z6232 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2628,(R Z7226 u74 74),Z2628,Z2628⟩,Z3521⟩,⟨⟨Z1019,Z5448,Z1019,Z1019⟩,⟨Z1924,Z6420,Z1924,Z1924⟩,⟨(R u119 Z2819 119),(R (R Z7360 u75 75) u98 98),(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3765⟩,⟨⟨(R u119 Z1190 119),Z5743,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2193,Z6668,Z2193,Z2193⟩,⟨(R Z3051 u121 121),Z7560,(R Z3051 u121 121),(R Z3051 u121 121)⟩,Z4779⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5077,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 Z1503 89),(R Z6108 u75 75),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2410 48),(R Z7136 u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3331⟩,⟨⟨Z743,Z5260,Z743,Z743⟩,⟨(R u96 Z1655 96),(R Z6282 u75 75),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2676 u114 114),(R (R Z7255 u74 74) u98 98),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3595⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5516,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z1998 u55 55),Z6474,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2838 119),(R (R Z7444 u77 77) u98 98),(R u119 Z2838 119),(R u119 Z2838 119)⟩,Z3832⟩,⟨⟨(R u96 Z1242 96),Z5776,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2243 48),(R (R Z6757 u74 74) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3107,Z7607,Z3107,Z3107⟩,Z4871⟩⟩,⟨⟨⟨Z472,Z5139,Z472,Z472⟩,⟨(R u96 Z1556 96),Z6152,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2462 48),(R (R Z7187 u74 74) u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3424⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5298,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6320 u77 77),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z7273 u74 74) u105 105),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3665⟩,⟨⟨Z1122,Z5649,Z1122,Z1122⟩,⟨(R u48 Z2050 48),(R Z6552 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,Z7506,Z2965,Z2965⟩,Z3868⟩,⟨⟨(R u89 Z1338 89),Z5849,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2295,(R Z6799 u105 105),Z2295,Z2295⟩,⟨(R Z3153 u121 121),Z7657,(R Z3153 u121 121),(R Z3153 u121 121)⟩,Z4921⟩⟩⟩,⟨⟨⟨⟨Z159,Z5001,Z159,Z159⟩,⟨(R u32 Z1420 32),(R Z5895 u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2348,Z6851,Z2348,Z2348⟩,⟨Z3207,(R Z7742 u98 98),Z3207,Z3207⟩⟩,⟨⟨Z591,Z5189,Z591,Z591⟩,⟨(R u96 Z1603 96),(R Z6198 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2511 113),(R Z7210 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5372,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1879,(R Z6376 u105 105),Z1879,Z1879⟩,⟨Z2769,(R Z7318 u75 75),Z2769,Z2769⟩,Z3724⟩,⟨⟨Z1165,Z5706,Z1165,Z1165⟩,⟨Z2156,Z6624,Z2156,Z2156⟩,⟨(R (R Z3023 u51 51) u57 57),Z7541,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4745⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z5061,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z1463,Z5994,Z1463,Z1463⟩,⟨(R u112 Z2386 112),(R Z7076 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7776 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z678,Z5233,Z678,Z678⟩,⟨(R u32 Z1640 32),(R Z6244 u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2648,(R (R Z7231 u74 74) u105 105),Z2648,Z2648⟩,Z3528⟩,⟨⟨Z1031,Z5459,Z1031,Z1031⟩,⟨(R Z1946 u6 6),Z6440,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R u119 Z2823 119),(R Z7398 u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3773⟩,⟨⟨(R u32 Z1206 32),Z5748,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2204,Z6686,Z2204,Z2204⟩,⟨Z3061,Z7573,Z3061,Z3061⟩,Z4802⟩⟩,⟨⟨⟨Z359,Z5100,Z359,Z359⟩,⟨(R u32 Z1520 32),Z6118,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7173 u74 74) u75 75) u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3339⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5264,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1723,(R Z6294 u77 77),Z1723,Z1723⟩,⟨Z2681,(R Z7259 u74 74),Z2681,Z2681⟩,Z3616⟩,⟨⟨(R Z1090 u81 81),Z5540,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u119 Z2015 119),Z6490,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2862 u55 55),(R (R Z7450 u77 77) u98 98),(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z3854⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),Z5801,(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u48 Z2259 48),(R Z6767 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3114,(R Z7643 u98 98),Z3114,Z3114⟩,Z4884⟩⟩,⟨⟨⟨(R u2 Z477 2),Z5143,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1560 96),Z6168,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7192 u74 74) u77 77) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3432⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5306,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1820,(R Z6330 u77 77),Z1820,Z1820⟩,⟨(R u113 Z2726 113),(R Z7278 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3672⟩,⟨⟨Z1128,Z5665,Z1128,Z1128⟩,⟨(R u112 Z2071 112),Z6572,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7511,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3874⟩,⟨⟨(R Z1359 u74 74),Z5855,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2309,Z6817,Z2309,Z2309⟩,⟨Z3158,Z7664,Z3158,Z3158⟩,Z4925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4930,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1377,Z5863,Z1377,Z1377⟩,⟨Z2314,Z6826,Z2314,Z2314⟩,⟨Z3175,(R Z7670 u105 105),Z3175,Z3175⟩⟩,⟨⟨Z531,Z5152,Z531,Z531⟩,⟨(R u32 Z1576 32),(R Z6179 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2477 112),(R (R Z7197 u74 74) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3443⟩,⟨⟨Z936,Z5353,Z936,Z936⟩,⟨Z1828,(R Z6344 u77 77),Z1828,Z1828⟩,⟨Z2750,(R Z7286 u74 74),Z2750,Z2750⟩,Z3684⟩,⟨⟨(R u70 Z1137 70),Z5687,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6584,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7526 u98 98),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5031,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1432 32),Z5958,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2359 48),(R (R Z7038 u74 74) u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3234,(R (R Z7749 u98 98) u105 105),Z3234,Z3234⟩⟩,⟨⟨(R Z617 u74 74),Z5196,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1608 96),(R Z6212 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2605 113),(R (R Z7217 u74 74) u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3505⟩,⟨⟨Z998,Z5407,Z998,Z998⟩,⟨(R (R Z1896 u5 5) u33 33),Z6402,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2781 u114 114),(R (R Z7336 u75 75) u105 105),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3758⟩,⟨⟨(R u119 Z1181 119),Z5720,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),(R Z6636 u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,⟨Z3034,(R Z7547 u105 105),Z3034,Z3034⟩,Z4757⟩⟩,⟨⟨⟨Z310,Z5066,Z310,Z310⟩,⟨Z1481,Z6008,Z1481,Z1481⟩,⟨(R u48 Z2402 48),(R Z7128 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7826 u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z735,Z5247,Z735,Z735⟩,⟨(R u96 Z1646 96),(R Z6260 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2660,(R Z7237 u74 74),Z2660,Z2660⟩,Z3536⟩,⟨⟨Z1041,Z5484,Z1041,Z1041⟩,⟨(R u70 Z1960 70),(R Z6456 u98 98),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u119 Z2831 119),(R Z7410 u77 77),(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3813⟩,⟨⟨(R u32 Z1218 32),Z5754,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2223,(R Z6741 u105 105),Z2223,Z2223⟩,⟨Z3080,(R Z7591 u98 98),Z3080,Z3080⟩,Z4820⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5116,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1532 32),Z6134,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2436 112),(R (R Z7179 u74 74) u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3392⟩,⟨⟨Z777,Z5280,Z777,Z777⟩,⟨Z1770,(R Z6304 u77 77),Z1770,Z1770⟩,⟨(R u49 Z2699 49),(R (R Z7265 u74 74) u105 105),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3639⟩,⟨⟨Z1099,Z5583,Z1099,Z1099⟩,⟨(R u119 Z2022 119),(R Z6536 u98 98),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2870 119),Z7492,(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3860⟩,⟨⟨Z1324,Z5815,Z1324,Z1324⟩,⟨(R u112 Z2273 112),(R Z6784 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3125,(R Z7649 u98 98),Z3125,Z3125⟩,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4934,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u89 Z1397 89),Z5868,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2335,(R Z6840 u98 98),Z2335,Z2335⟩,⟨Z3181,(R (R Z7734 u98 98) u105 105),Z3181,Z3181⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5167,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R Z6185 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2481 112),(R Z7202 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3451⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5360,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1854,(R Z6362 u98 98),Z1854,Z1854⟩,⟨(R Z2757 u50 50),(R (R (R Z7297 u75 75) u77 77) u98 98),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3703⟩,⟨⟨(R u70 Z1141 70),Z5695,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2140,Z6600,Z2140,Z2140⟩,⟨Z2999,Z7531,Z2999,Z2999⟩,Z3883⟩⟩,⟨⟨⟨(R u70 Z287 70),Z5053,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u96 Z1446 96),(R Z5968 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2363 48),(R Z7045 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3250,(R Z7754 u98 98),Z3250,Z3250⟩⟩,⟨⟨Z634,Z5203,Z634,Z634⟩,⟨(R u32 Z1629 32),(R Z6226 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2615 113),(R Z7221 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3515⟩,⟨⟨Z1016,Z5414,Z1016,Z1016⟩,⟨(R (R Z1920 u69 69) u97 97),Z6414,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u119 Z2815 119),(R (R Z7356 u75 75) u98 98),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3762⟩,⟨⟨(R u119 Z1187 119),Z5738,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6652 u105 105),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3046 u121 121),Z7555,(R Z3046 u121 121),(R Z3046 u121 121)⟩,Z4773⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5070,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1489 u25 25),Z6026,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2407 48),(R Z7132 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3324⟩,⟨⟨Z739,Z5257,Z739,Z739⟩,⟨(R u96 Z1651 96),(R Z6272 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2673,(R (R Z7251 u74 74) u98 98),Z2673,Z2673⟩,Z3572⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5505,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1988,Z6464,Z1988,Z1988⟩,⟨(R u119 Z2835 119),(R Z7418 u77 77),(R u119 Z2835 119),(R u119 Z2835 119)⟩,Z3829⟩,⟨⟨(R u96 Z1232 96),Z5759,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R Z6754 u74 74) u98 98),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3103,(R Z7596 u98 98),Z3103,Z3103⟩,Z4854⟩⟩,⟨⟨⟨Z404,Z5133,Z404,Z404⟩,⟨(R u96 Z1546 96),(R Z6144 u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2458 48),(R (R Z7183 u74 74) u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5290,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6314 u77 77),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2713 113),(R Z7270 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3649⟩,⟨⟨(R Z1119 u6 6),Z5608,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u48 Z2045 48),(R (R Z6544 u98 98) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,Z7503,Z2958,Z2958⟩,Z3864⟩,⟨⟨(R Z1330 u25 25),Z5827,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2285 112),(R Z6796 u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3133,(R Z7653 u105 105),Z3133,Z3133⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4971,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1413,Z5875,Z1413,Z1413⟩,⟨(R Z2345 u77 77),(R Z6846 u98 98),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3190,(R Z7739 u98 98),Z3190,Z3190⟩⟩,⟨⟨Z586,Z5184,Z586,Z586⟩,⟨(R u96 Z1600 96),(R (R Z6194 u74 74) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2485 112),(R Z7207 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3456⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5369,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1870 u98 98),Z6372,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2763,(R Z7311 u75 75),Z2763,Z2763⟩,Z3710⟩,⟨⟨Z1151,Z5700,Z1151,Z1151⟩,⟨Z2145,Z6610,Z2145,Z2145⟩,⟨Z3018,Z7538,Z3018,Z3018⟩,Z4736⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z5058,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R u96 Z1456 96),Z5982,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2377 112),(R Z7051 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3264,(R Z7766 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5229,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1635 32),(R (R Z6236 u75 75) u77 77),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2645,(R (R Z7228 u74 74) u98 98),Z2645,Z2645⟩,Z3522⟩,⟨⟨Z1025,Z5453,Z1025,Z1025⟩,⟨Z1927,(R Z6424 u105 105),Z1927,Z1927⟩,⟨(R u119 Z2820 119),(R (R Z7361 u75 75) u98 98),(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3767⟩,⟨⟨(R u119 Z1193 119),Z5744,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2198,Z6672,Z2198,Z2198⟩,⟨Z3052,Z7565,Z3052,Z3052⟩,Z4780⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5083,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1505 89),(R Z6110 u77 77),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2411 48),(R Z7138 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3333⟩,⟨⟨Z747,Z5261,Z747,Z747⟩,⟨(R u96 Z1656 96),(R Z6288 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2677 u114 114),(R (R Z7256 u74 74) u98 98),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3613⟩,⟨⟨Z1070,Z5526,Z1070,Z1070⟩,⟨(R Z2002 u55 55),Z6476,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2839 119),(R (R Z7445 u77 77) u98 98),(R u119 Z2839 119),(R u119 Z2839 119)⟩,Z3842⟩,⟨⟨(R u96 Z1244 96),Z5778,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2249 48),(R Z6759 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3108,Z7611,Z3108,Z3108⟩,Z4874⟩⟩,⟨⟨⟨(R u2 Z473 2),Z5140,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1557 96),Z6162,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2463 48),(R (R Z7188 u74 74) u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3427⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5303,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6322 u77 77) u105 105),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z7275 u74 74) u105 105),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3666⟩,⟨⟨Z1125,Z5657,Z1125,Z1125⟩,⟨(R u112 Z2064 112),(R Z6560 u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7507,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3869⟩,⟨⟨(R u89 Z1342 89),Z5852,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2305,(R Z6808 u98 98),Z2305,Z2305⟩,⟨(R Z3154 u121 121),Z7658,(R Z3154 u121 121),(R Z3154 u121 121)⟩,Z4922⟩⟩⟩,⟨⟨⟨⟨Z161,Z5004,Z161,Z161⟩,⟨(R u32 Z1425 32),Z5903,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2349 48),Z6858,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3208,(R Z7743 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5192,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1604 96),(R Z6202 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R Z7212 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,Z3498⟩,⟨⟨Z989,Z5373,Z989,Z989⟩,⟨Z1885,Z6380,Z1885,Z1885⟩,⟨Z2774,(R Z7319 u75 75),Z2774,Z2774⟩,Z3726⟩,⟨⟨(R Z1172 u55 55),Z5707,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z2158,Z6626,Z2158,Z2158⟩,⟨(R (R Z3025 u51 51) u57 57),Z7543,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4746⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z5062,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1466,Z5996,Z1466,Z1466⟩,⟨(R u112 Z2387 112),(R Z7085 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7779 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z695 u6 6),Z5236,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1642 32),(R Z6246 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7232 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3530⟩,⟨⟨Z1035,Z5464,Z1035,Z1035⟩,⟨(R Z1948 u6 6),Z6444,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u119 Z2827 119),(R (R Z7401 u77 77) u98 98),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3774⟩,⟨⟨(R u32 Z1209 32),Z5750,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2205,Z6688,Z2205,Z2205⟩,⟨Z3066,Z7577,Z3066,Z3066⟩,Z4807⟩⟩,⟨⟨⟨Z360,Z5103,Z360,Z360⟩,⟨(R u32 Z1521 32),Z6120,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2431 112),(R (R Z7174 u74 74) u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3341⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5265,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u2 Z1727 2),(R Z6297 u77 77),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u49 Z2686 49),(R Z7260 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3617⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5541,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2016,Z6492,Z2016,Z2016⟩,⟨(R Z2864 u55 55),(R (R Z7451 u77 77) u98 98),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3855⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),Z5808,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u48 Z2260 48),(R (R Z6769 u75 75) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3115,(R Z7644 u98 98),Z3115,Z3115⟩,Z4889⟩⟩,⟨⟨⟨(R u2 Z479 2),Z5144,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1572,(R (R Z6170 u74 74) u75 75),Z1572,Z1572⟩,⟨(R u112 Z2473 112),(R (R Z7193 u74 74) u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3433⟩,⟨⟨Z920,Z5308,Z920,Z920⟩,⟨Z1821,(R Z6332 u77 77),Z1821,Z1821⟩,⟨Z2734,(R Z7281 u74 74),Z2734,Z2734⟩,Z3675⟩,⟨⟨Z1130,Z5668,Z1130,Z1130⟩,⟨(R u112 Z2073 112),(R Z6574 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R Z7522 u98 98),Z2984,Z2984⟩,Z3875⟩,⟨⟨Z1360,Z5856,Z1360,Z1360⟩,⟨Z2310,(R Z6819 u98 98),Z2310,Z2310⟩,⟨Z3163,Z7665,Z3163,Z3163⟩,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4931,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1378,Z5864,Z1378,Z1378⟩,⟨Z2315,Z6827,Z2315,Z2315⟩,⟨Z3176,(R Z7671 u105 105),Z3176,Z3176⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5160,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R Z6181 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2478 112),(R (R Z7199 u74 74) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3445⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5357,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1832,(R Z6346 u77 77),Z1832,Z1832⟩,⟨Z2754,(R Z7291 u74 74),Z2754,Z2754⟩,Z3697⟩,⟨⟨(R u70 Z1138 70),Z5692,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2136,Z6594,Z2136,Z2136⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7528 u98 98),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5036,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),Z5960,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2360 48),(R Z7039 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3235 u55 55),(R (R Z7751 u98 98) u105 105),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z621,Z5197,Z621,Z621⟩,⟨Z1624,(R Z6214 u74 74),Z1624,Z1624⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7218 u74 74),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3506⟩,⟨⟨Z999,Z5410,Z999,Z999⟩,⟨(R (R Z1897 u5 5) u33 33),Z6404,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2782 u114 114),(R (R Z7353 u75 75) u98 98),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3759⟩,⟨⟨(R u119 Z1184 119),Z5723,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6644 u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3035,(R Z7549 u105 105),Z3035,Z3035⟩,Z4759⟩⟩,⟨⟨⟨Z320,Z5067,Z320,Z320⟩,⟨Z1482,Z6012,Z1482,Z1482⟩,⟨(R u48 Z2403 48),(R Z7129 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3318⟩,⟨⟨Z736,Z5252,Z736,Z736⟩,⟨(R u96 Z1647 96),(R Z6264 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2664,(R (R Z7248 u74 74) u98 98),Z2664,Z2664⟩,Z3540⟩,⟨⟨Z1042,Z5486,Z1042,Z1042⟩,⟨(R Z1971 u98 98),Z6458,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u119 Z2832 119),(R (R Z7413 u77 77) u98 98),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3823⟩,⟨⟨(R u32 Z1219 32),Z5756,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2236 u105 105),(R (R Z6749 u74 74) u77 77),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3087,(R Z7592 u98 98),Z3087,Z3087⟩,Z4843⟩⟩,⟨⟨⟨Z378,Z5122,Z378,Z378⟩,⟨(R u32 Z1533 32),Z6136,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2437 112),(R (R Z7180 u74 74) u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5284,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6310 u77 77) u98 98),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2700 49),(R Z7266 u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3642⟩,⟨⟨Z1102,Z5585,Z1102,Z1102⟩,⟨Z2025,(R Z6540 u98 98),Z2025,Z2025⟩,⟨(R u119 Z2876 119),Z7493,(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3861⟩,⟨⟨Z1327,Z5816,Z1327,Z1327⟩,⟨(R u112 Z2274 112),(R Z6787 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3126 u57 57),(R Z7650 u98 98),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨Z141,Z4935,Z141,Z141⟩,⟨(R u89 Z1399 89),Z5869,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2342 u105 105),(R (R Z6841 u98 98) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3182,(R Z7735 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z565,Z5173,Z565,Z565⟩,⟨(R u32 Z1581 32),(R Z6186 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2482 112),(R Z7203 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3452⟩,⟨⟨Z967,Z5362,Z967,Z967⟩,⟨(R Z1865 u98 98),(R Z6364 u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2758,(R Z7307 u75 75),Z2758,Z2758⟩,Z3704⟩,⟨⟨Z1143,Z5696,Z1143,Z1143⟩,⟨Z2142,(R Z6604 u105 105),Z2142,Z2142⟩,⟨Z3005,(R Z7532 u105 105),Z3005,Z3005⟩,Z3884⟩⟩,⟨⟨⟨(R u70 Z288 70),Z5055,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u96 Z1450 96),(R Z5970 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2364 48),(R (R Z7046 u74 74) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u119 Z3252 119),(R Z7757 u98 98),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5211,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1631 32),(R Z6228 u74 74),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 Z2616 113),(R Z7222 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3517⟩,⟨⟨Z1017,Z5415,Z1017,Z1017⟩,⟨(R (R Z1922 u69 69) u97 97),Z6416,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u119 Z2817 119),(R (R Z7357 u75 75) u98 98),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3763⟩,⟨⟨Z1188,Z5741,Z1188,Z1188⟩,⟨Z2189,Z6656,Z2189,Z2189⟩,⟨(R Z3047 u121 121),Z7558,(R Z3047 u121 121),(R Z3047 u121 121)⟩,Z4776⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5071,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u89 Z1497 89),Z6028,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2408 48),(R Z7134 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3326⟩,⟨⟨Z740,Z5258,Z740,Z740⟩,⟨(R u96 Z1653 96),(R Z6274 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2674,(R (R Z7252 u74 74) u98 98),Z2674,Z2674⟩,Z3589⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5506,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1990,(R Z6468 u105 105),Z1990,Z1990⟩,⟨(R u119 Z2836 119),(R Z7420 u77 77),(R u119 Z2836 119),(R u119 Z2836 119)⟩,Z3830⟩,⟨⟨(R u96 Z1236 96),Z5760,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2240 u75 75),(R Z6755 u74 74),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3104,(R Z7598 u105 105),Z3104,Z3104⟩,Z4857⟩⟩,⟨⟨⟨(R u2 Z470 2),Z5137,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1547 96),Z6146,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2459 48),(R (R Z7185 u74 74) u75 75),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5292,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,(R Z6315 u77 77),Z1796,Z1796⟩,⟨(R u113 Z2714 113),(R Z7271 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3651⟩,⟨⟨(R Z1120 u6 6),Z5624,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R u48 Z2047 48),(R Z6548 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,Z7504,Z2959,Z2959⟩,Z3866⟩,⟨⟨Z1333,Z5840,Z1333,Z1333⟩,⟨(R u112 Z2286 112),Z6797,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3141,Z7654,Z3141,Z3141⟩,Z4913⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z4974,(R u2 Z155 2),(R u2 Z155 2)⟩,⟨(R u32 Z1414 32),Z5883,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z6847 u98 98),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3191,(R Z7740 u98 98),Z3191,Z3191⟩⟩,⟨⟨Z588,Z5185,Z588,Z588⟩,⟨(R u96 Z1601 96),(R (R Z6195 u74 74) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2487 112),(R (R Z7208 u74 74) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3460⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5370,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1871,(R Z6373 u105 105),Z1871,Z1871⟩,⟨Z2764,(R Z7312 u75 75),Z2764,Z2764⟩,Z3716⟩,⟨⟨Z1159,Z5702,Z1159,Z1159⟩,⟨Z2146,Z6612,Z2146,Z2146⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7539 u105 105),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4737⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z5059,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R u96 Z1457 96),(R Z5990 u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2378 112),(R (R Z7072 u77 77) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7767 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z671,Z5230,Z671,Z671⟩,⟨(R u32 Z1636 32),(R Z6238 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2646,(R Z7229 u74 74),Z2646,Z2646⟩,Z3524⟩,⟨⟨Z1027,Z5454,Z1027,Z1027⟩,⟨Z1930,Z6428,Z1930,Z1930⟩,⟨(R u119 Z2821 119),(R (R Z7370 u75 75) u105 105),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3769⟩,⟨⟨(R u119 Z1194 119),Z5745,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2201,Z6680,Z2201,Z2201⟩,⟨Z3054,Z7566,Z3054,Z3054⟩,Z4782⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5091,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u89 Z1510 89),(R Z6112 u77 77),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2428 112),(R Z7145 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3335⟩,⟨⟨Z748,Z5262,Z748,Z748⟩,⟨(R u96 Z1657 96),(R Z6290 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2678 u114 114),(R Z7257 u74 74),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3614⟩,⟨⟨Z1083,Z5529,Z1083,Z1083⟩,⟨(R u119 Z2006 119),Z6484,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2840,(R (R (R Z7446 u77 77) u98 98) u105 105),Z2840,Z2840⟩,Z3847⟩,⟨⟨(R u96 Z1245 96),Z5784,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2254 48),(R Z6761 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,(R Z7615 u105 105),Z3109,Z3109⟩,Z4875⟩⟩,⟨⟨⟨Z475,Z5141,Z475,Z475⟩,⟨(R u96 Z1558 96),Z6164,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2466 48),(R (R Z7189 u74 74) u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3428⟩,⟨⟨Z883,Z5304,Z883,Z883⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6324 u77 77) u105 105),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2724 113),(R (R Z7276 u74 74) u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3668⟩,⟨⟨Z1126,Z5658,Z1126,Z1126⟩,⟨(R u112 Z2067 112),(R Z6564 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7509,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3870⟩,⟨⟨Z1348,Z5853,Z1348,Z1348⟩,⟨Z2306,Z6810,Z2306,Z2306⟩,⟨(R Z3156 u121 121),(R Z7660 u105 105),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z4923⟩⟩⟩,⟨⟨⟨⟨Z186,Z5007,Z186,Z186⟩,⟨(R u32 Z1426 32),Z5934,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2350 48),Z6862,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3210,(R Z7745 u98 98),Z3210,Z3210⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5193,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1605 96),(R Z6204 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7213 u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3500⟩,⟨⟨Z992,Z5376,Z992,Z992⟩,⟨(R Z1892 u33 33),Z6396,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2775,(R (R Z7322 u75 75) u98 98),Z2775,Z2775⟩,Z3733⟩,⟨⟨(R Z1173 u55 55),Z5708,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2161,Z6628,Z2161,Z2161⟩,⟨Z3030,Z7544,Z3030,Z3030⟩,Z4751⟩⟩,⟨⟨⟨Z300,Z5063,Z300,Z300⟩,⟨Z1474,Z5998,Z1474,Z1474⟩,⟨(R u112 Z2388 112),Z7086,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7785,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z697 u6 6),Z5239,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1643 96),(R Z6248 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7233 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3531⟩,⟨⟨Z1036,Z5476,Z1036,Z1036⟩,⟨(R Z1950 u6 6),Z6448,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u119 Z2828 119),(R Z7402 u77 77),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3794⟩,⟨⟨(R u32 Z1210 32),Z5751,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2209,Z6704,Z2209,Z2209⟩,⟨Z3075,(R Z7588 u98 98),Z3075,Z3075⟩,Z4808⟩⟩,⟨⟨⟨Z372,Z5104,Z372,Z372⟩,⟨(R u32 Z1522 32),Z6122,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2433 112),(R (R Z7175 u74 74) u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3384⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5266,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u2 Z1730 2),(R Z6298 u77 77),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u49 Z2687 49),(R Z7262 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3618⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5573,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u119 Z2017 119),(R Z6533 u98 98),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2865 u55 55),(R (R Z7452 u77 77) u98 98),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3856⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),Z5809,(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u48 Z2261 48),(R (R Z6772 u75 75) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3119,(R (R Z7645 u98 98) u105 105),Z3119,Z3119⟩,Z4896⟩⟩,⟨⟨⟨Z518,Z5145,Z518,Z518⟩,⟨(R u32 Z1573 32),(R (R Z6171 u74 74) u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2474 112),(R (R Z7194 u74 74) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3434⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5309,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1822,(R Z6338 u77 77),Z1822,Z1822⟩,⟨Z2736,(R Z7282 u74 74),Z2736,Z2736⟩,Z3677⟩,⟨⟨(R u70 Z1131 70),Z5669,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2084,(R Z6576 u105 105),Z2084,Z2084⟩,⟨Z2985,(R Z7523 u98 98),Z2985,Z2985⟩,Z3876⟩,⟨⟨Z1368,Z5857,Z1368,Z1368⟩,⟨Z2311,Z6821,Z2311,Z2311⟩,⟨Z3165,Z7666,Z3165,Z3165⟩,Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4932,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1380,Z5866,Z1380,Z1380⟩,⟨Z2316,Z6828,Z2316,Z2316⟩,⟨Z3179,(R Z7672 u105 105),Z3179,Z3179⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5164,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R Z6182 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2479 112),(R (R Z7200 u74 74) u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3446⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5358,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1834,(R Z6348 u77 77),Z1834,Z1834⟩,⟨(R Z2755 u50 50),(R Z7292 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3699⟩,⟨⟨Z1139,Z5693,Z1139,Z1139⟩,⟨Z2138,Z6596,Z2138,Z2138⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7529 u98 98),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5042,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R Z5962 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2361 48),(R (R Z7043 u74 74) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3236 u55 55),(R (R Z7752 u98 98) u105 105),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z622,Z5198,Z622,Z622⟩,⟨(R u32 Z1627 32),(R Z6216 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7219 u74 74),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3510⟩,⟨⟨Z1002,Z5411,Z1002,Z1002⟩,⟨Z1899,(R Z6410 u98 98),Z1899,Z1899⟩,⟨(R Z2783 u114 114),(R (R Z7354 u75 75) u98 98),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3760⟩,⟨⟨Z1185,Z5727,Z1185,Z1185⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),(R Z6646 u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,⟨Z3044,(R Z7550 u105 105),Z3044,Z3044⟩,Z4760⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5068,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1486,Z6018,Z1486,Z1486⟩,⟨(R u48 Z2404 48),(R (R Z7130 u98 98) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3320⟩,⟨⟨Z737,Z5253,Z737,Z737⟩,⟨(R u96 Z1648 96),(R (R Z6268 u75 75) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2671,(R (R Z7249 u74 74) u98 98),Z2671,Z2671⟩,Z3564⟩,⟨⟨Z1044,Z5487,Z1044,Z1044⟩,⟨Z1977,Z6460,Z1977,Z1977⟩,⟨(R u119 Z2833 119),(R Z7414 u77 77),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3827⟩,⟨⟨(R u32 Z1221 32),Z5757,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6750 u74 74),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3093,(R Z7594 u98 98),Z3093,Z3093⟩,Z4848⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5127,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1534 32),Z6138,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2456 48),(R (R (R Z7181 u74 74) u75 75) u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5287,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6312 u77 77) u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7267 u74 74),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3644⟩,⟨⟨Z1104,Z5597,Z1104,Z1104⟩,⟨(R u48 Z2032 48),(R (R Z6541 u98 98) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2892,(R Z7494 u105 105),Z2892,Z2892⟩,Z3862⟩,⟨⟨(R Z1328 u25 25),Z5823,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2279 112),Z6793,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3130 u57 57),(R Z7651 u98 98),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4936,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u89 Z1401 89),Z5870,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z6843 u98 98),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3184,(R Z7736 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z567,Z5178,Z567,Z567⟩,⟨(R u32 Z1582 32),(R Z6188 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2483 112),(R (R Z7205 u74 74) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3454⟩,⟨⟨Z969,Z5363,Z969,Z969⟩,⟨(R Z1866 u98 98),Z6368,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2759 u50 50),(R Z7308 u75 75),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3706⟩,⟨⟨Z1148,Z5698,Z1148,Z1148⟩,⟨Z2143,Z6606,Z2143,Z2143⟩,⟨Z3006,Z7534,Z3006,Z3006⟩,Z3885⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5056,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u96 Z1451 96),Z5978,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2375 112),(R Z7047 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u119 Z3255 119),(R Z7758 u98 98),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5217,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1632 32),(R Z6230 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2617 113),(R Z7224 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3519⟩,⟨⟨Z1018,Z5416,Z1018,Z1018⟩,⟨(R (R Z1923 u69 69) u97 97),Z6418,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u119 Z2818 119),(R (R Z7359 u75 75) u98 98),(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3764⟩,⟨⟨(R u119 Z1189 119),Z5742,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2192,Z6664,Z2192,Z2192⟩,⟨(R Z3049 u121 121),Z7559,(R Z3049 u121 121),(R Z3049 u121 121)⟩,Z4778⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5072,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 Z1499 89),(R Z6102 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2409 48),(R Z7135 u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3328⟩,⟨⟨Z741,Z5259,Z741,Z741⟩,⟨(R u96 Z1654 96),(R Z6276 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2675 u114 114),(R (R Z7254 u74 74) u98 98),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3593⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5508,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1992,Z6472,Z1992,Z1992⟩,⟨(R u119 Z2837 119),(R (R Z7424 u77 77) u98 98),(R u119 Z2837 119),(R u119 Z2837 119)⟩,Z3831⟩,⟨⟨(R u96 Z1238 96),Z5775,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6756 u74 74),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3105,Z7600,Z3105,Z3105⟩,Z4858⟩⟩,⟨⟨⟨Z471,Z5138,Z471,Z471⟩,⟨(R u96 Z1549 96),Z6148,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2461 48),(R (R Z7186 u74 74) u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3422⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5293,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,(R Z6318 u77 77),Z1797,Z1797⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7272 u74 74) u105 105),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3663⟩,⟨⟨(R Z1121 u6 6),Z5645,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u48 Z2048 48),(R Z6550 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R Z7505 u105 105),Z2962,Z2962⟩,Z3867⟩,⟨⟨(R u89 Z1335 89),Z5845,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2287 112),Z6798,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3152 u121 121),Z7655,(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4916⟩⟩⟩,⟨⟨⟨⟨Z158,Z4986,Z158,Z158⟩,⟨(R u32 Z1419 32),(R Z5887 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z6849 u105 105),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3192,(R (R Z7741 u98 98) u105 105),Z3192,Z3192⟩⟩,⟨⟨Z590,Z5186,Z590,Z590⟩,⟨(R u96 Z1602 96),(R (R Z6196 u74 74) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7209 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3465⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5371,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1873,(R Z6374 u105 105),Z1873,Z1873⟩,⟨Z2768,(R (R Z7313 u75 75) u105 105),Z2768,Z2768⟩,Z3719⟩,⟨⟨Z1160,Z5704,Z1160,Z1160⟩,⟨Z2152,Z6620,Z2152,Z2152⟩,⟨(R (R Z3021 u51 51) u57 57),Z7540,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4743⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z5060,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R u96 Z1458 96),(R Z5992 u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2385 112),(R Z7073 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7768 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z677,Z5231,Z677,Z677⟩,⟨(R u32 Z1638 32),(R Z6240 u75 75),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2647,(R Z7230 u74 74),Z2647,Z2647⟩,Z3525⟩,⟨⟨Z1029,Z5455,Z1029,Z1029⟩,⟨Z1932,Z6432,Z1932,Z1932⟩,⟨(R u119 Z2822 119),(R (R Z7380 u75 75) u105 105),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3771⟩,⟨⟨Z1195,Z5746,Z1195,Z1195⟩,⟨Z2203,Z6684,Z2203,Z2203⟩,⟨Z3060,(R Z7568 u98 98),Z3060,Z3060⟩,Z4793⟩⟩,⟨⟨⟨Z353,Z5097,Z353,Z353⟩,⟨(R Z1516 u77 77),Z6116,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2429 112),(R Z7152 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3337⟩,⟨⟨Z749,Z5263,Z749,Z749⟩,⟨(R u96 Z1658 96),(R Z6292 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2680 u114 114),(R (R Z7258 u74 74) u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3615⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5537,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2007,Z6488,Z2007,Z2007⟩,⟨Z2852,(R (R Z7447 u77 77) u98 98),Z2852,Z2852⟩,Z3852⟩,⟨⟨(R u89 Z1281 89),Z5785,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2255 48),(R Z6763 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3113,Z7626,Z3113,Z3113⟩,Z4877⟩⟩,⟨⟨⟨(R u2 Z476 2),Z5142,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1559 96),Z6166,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2471 48),(R (R Z7190 u74 74) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3430⟩,⟨⟨(R u2 Z895 2),Z5305,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1818,(R Z6328 u77 77),Z1818,Z1818⟩,⟨(R u113 Z2725 113),(R (R Z7277 u74 74) u105 105),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3670⟩,⟨⟨(R u70 Z1127 70),Z5661,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u112 Z2070 112),(R Z6568 u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7510,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3873⟩,⟨⟨Z1351,Z5854,Z1351,Z1351⟩,⟨Z2308,(R Z6811 u105 105),Z2308,Z2308⟩,⟨(R Z3157 u121 121),Z7661,(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z4924⟩⟩⟩,⟨⟨⟨⟨Z187,Z5028,Z187,Z187⟩,⟨(R u32 Z1430 32),Z5943,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2351 48),(R Z6863 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,(R Z7747 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5194,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1606 96),(R (R Z6206 u74 74) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2603 113),(R Z7214 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3501⟩,⟨⟨Z993,Z5389,Z993,Z993⟩,⟨(R (R Z1893 u5 5) u33 33),Z6398,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2776,(R (R Z7333 u75 75) u98 98),Z2776,Z2776⟩,Z3735⟩,⟨⟨Z1175,Z5712,Z1175,Z1175⟩,⟨Z2162,(R Z6632 u105 105),Z2162,Z2162⟩,⟨Z3031,Z7545,Z3031,Z3031⟩,Z4753⟩⟩,⟨⟨⟨Z308,Z5064,Z308,Z308⟩,⟨Z1476,(R Z6002 u105 105),Z1476,Z1476⟩,⟨(R u112 Z2389 112),(R Z7097 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7798 u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5242,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1644 96),(R (R Z6254 u75 75) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7235 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3533⟩,⟨⟨Z1037,Z5478,Z1037,Z1037⟩,⟨(R u70 Z1954 70),(R Z6453 u98 98),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u119 Z2829 119),(R Z7403 u77 77),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3799⟩,⟨⟨(R u32 Z1215 32),Z5752,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2210,Z6712,Z2210,Z2210⟩,⟨Z3077,(R Z7589 u98 98),Z3077,Z3077⟩,Z4811⟩⟩,⟨⟨⟨(R Z374 u6 6),Z5107,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u32 Z1523 32),Z6124,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2434 112),(R (R Z7176 u74 74) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3385⟩,⟨⟨(R Z774 u77 77),Z5267,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6300 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u49 Z2688 49),(R Z7263 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3619⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5574,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2018,(R Z6534 u98 98),Z2018,Z2018⟩,⟨Z2866,(R Z7455 u77 77),Z2866,Z2866⟩,Z3858⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5813,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2266,(R Z6781 u77 77),Z2266,Z2266⟩,⟨Z3120,(R Z7646 u98 98),Z3120,Z3120⟩,Z4897⟩⟩,⟨⟨⟨Z519,Z5146,Z519,Z519⟩,⟨(R u32 Z1574 32),(R (R Z6174 u74 74) u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2475 112),(R (R (R Z7195 u74 74) u77 77) u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3437⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5310,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1824,(R Z6340 u77 77),Z1824,Z1824⟩,⟨Z2748,(R Z7284 u74 74),Z2748,Z2748⟩,Z3680⟩,⟨⟨(R u70 Z1133 70),Z5671,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6580,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R (R Z7524 u98 98) u105 105),Z2988,Z2988⟩,Z3877⟩,⟨⟨Z1369,Z5859,Z1369,Z1369⟩,⟨Z2312,(R Z6822 u105 105),Z2312,Z2312⟩,⟨Z3166,(R Z7667 u105 105),Z3166,Z3166⟩,Z4928⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24825 ok24825)
